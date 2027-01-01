//! Witness of the Z0 z0.
use crate::{link::Requests, JoinProver, Mode};
use eyre::{ensure, eyre, OptionExt, Result};
use openvm_continuations::circuit::inner::unset;
use openvm_recursion_circuit::system::{CachedTraceCtx, VerifierExternalData, VerifierTraceGen};
use openvm_stark_backend::{
    proof::Proof,
    prover::{AirProvingContext, ProvingContext},
    StarkEngine,
};
use openvm_stark_sdk::config::baby_bear_poseidon2::default_duplex_sponge_recorder;
use p3_field::PrimeCharacteristicRing;
use p3_matrix::dense::RowMajorMatrix;
use std::borrow::BorrowMut;
use vlean_circuit::{Engine as JoinEngine, SC};
use vlean_hash::{tag, Digest, F, ZERO};
use vlean_join::JoinKey;
use vlean_link::SubCircuit;
use vlean_z0::{
    air::{hash_start, BranchRow, CopyRow, EntryRow, KeyRow, StatementRow},
    first_table, Backend, LOG_ENTRIES, VERIFIER_LOG_HEIGHTS, Z0,
};

/// A theorem of the child's tree, and the axioms that it has in the wider tree. Both sets are bits,
/// one for each standard axiom of the circuit. With fewer axioms than in the child the proof does
/// not verify.
#[derive(Clone, Copy, Debug)]
pub struct Theorem {
    pub universes: u64,
    pub name: Digest,
    pub ty: Digest,
    pub incoming: u8,
    pub permitted: u8,
}

/// The child's `after` tree in postorder.
#[derive(Clone, Copy, Debug)]
pub enum Item {
    Theorem(Theorem),
    /// Any subtree, which stays as it is.
    Copy(Digest),
    Branch,
}

fn generator(sub: &SubCircuit) -> &impl VerifierTraceGen<Backend, SC, ()> {
    sub
}

/// Rows of a table with a fixed height.
struct Table {
    data: Vec<F>,
    width: usize,
    used: usize,
}

impl Table {
    fn new(width: usize) -> Self {
        Self {
            data: F::zero_vec(width << LOG_ENTRIES),
            width,
            used: 0,
        }
    }

    fn next<T>(&mut self) -> Result<&mut T>
    where
        [F]: BorrowMut<T>,
    {
        let start = self.used * self.width;
        self.used += 1;
        let row = self.data.get_mut(start..start + self.width);
        let row = row.ok_or_else(|| eyre!("more than {} entries", 1 << LOG_ENTRIES))?;
        Ok(row.borrow_mut())
    }

    fn finish(self) -> AirProvingContext<Backend> {
        AirProvingContext::simple_no_pis(RowMajorMatrix::new(self.data, self.width))
    }
}

/// The root of the child's `after` tree, that of the tree with the permitted axioms, and the
/// tables of branches, theorems and copies.
type Trees = ([Digest; 2], [AirProvingContext<Backend>; 3]);

fn trees(z0: &Z0, items: &[Item], req: &mut Requests) -> Result<Trees> {
    let sets = &z0.axiom_sets;
    let mut branches = Table::new(BranchRow::<u8>::width());
    let mut theorems = Table::new(EntryRow::<u8>::width());
    let mut copies = Table::new(CopyRow::<u8>::width());
    // The axiom sets follow from the bits in unused rows, too.
    for row in theorems.data.chunks_exact_mut(theorems.width) {
        let row: &mut EntryRow<F> = row.borrow_mut();
        row.leaves.iter_mut().for_each(|leaf| leaf[0] = sets[0]);
    }
    let mut stack: Vec<[Digest; 2]> = Vec::new();
    for item in items {
        let pair = match *item {
            Item::Branch => {
                let right = stack.pop().ok_or_eyre("missing right item")?;
                let left = stack.pop().ok_or_eyre("missing left item")?;
                let row: &mut BranchRow<F> = branches.next()?;
                row.on = F::ONE;
                let mut nodes = [ZERO; 2];
                for (i, tree) in row.trees.iter_mut().enumerate() {
                    let middle = req.hash(hash_start(tag::NODE), left[i]);
                    nodes[i] = req.hash(middle, right[i]);
                    *tree = [left[i], right[i], middle, nodes[i]];
                }
                nodes
            }
            Item::Copy(root) => {
                *copies.next()? = CopyRow { on: F::ONE, root };
                [root; 2]
            }
            Item::Theorem(theorem) => {
                let Theorem {
                    universes,
                    name,
                    ty,
                    incoming,
                    permitted,
                } = theorem;
                let header = vlean_hash::header(tag::INFO_THM, &[universes])?;
                let info_start = req.hash(ZERO, header);
                let info = req.hash(info_start, ty);
                let start = req.hash(ZERO, vlean_hash::header(tag::ADDR_THM, &[universes])?);
                let named = req.hash(start, name);
                let address = req.hash(named, ty);
                let first = req.hash(hash_start(tag::CORE), address);
                let second = req.hash(first, info);
                ensure!(
                    [incoming, permitted]
                        .iter()
                        .all(|&bits| usize::from(bits) < sets.len()),
                    "invalid axiom set"
                );
                let leaves = [incoming, permitted].map(|bits| {
                    let set = sets[usize::from(bits)];
                    let core = req.hash(second, set);
                    [set, core, req.hash(hash_start(tag::LEAF), core)]
                });
                *theorems.next()? = EntryRow {
                    on: F::ONE,
                    universes: header[1],
                    name,
                    ty,
                    info: [info_start, info],
                    address: [start, named, address],
                    core: [first, second],
                    bits: [incoming, permitted]
                        .map(|bits| std::array::from_fn(|k| F::from_bool(bits >> k & 1 == 1))),
                    leaves,
                };
                leaves.map(|[_, _, leaf]| leaf)
            }
        };
        stack.push(pair);
    }
    let [roots] = stack[..] else {
        eyre::bail!("the items are not one tree");
    };
    Ok((roots, [branches, theorems, copies].map(Table::finish)))
}

/// The tables for a join proof whose `after` root is the tree over `items`. It has to have the
/// shape that the circuit is made for, see [`normalize`].
pub fn tables(z0: &Z0, child: &Proof<SC>, items: &[Item]) -> Result<ProvingContext<Backend>> {
    let [keys, roots, ..] = &child.public_values[..] else {
        eyre::bail!("child PV layout");
    };
    ensure!(
        keys[..] == z0.child && roots.len() == 16,
        "the child is no recursive join over a recursive join"
    );
    // The backend's trace generator indexes proof data.
    JoinEngine::new(z0.join_vk.inner.params.clone())
        .verify(&z0.join_vk, child)
        .map_err(|e| eyre!("child STARK: {e:?}"))?;

    let mut req = Requests::default();
    let ([joined, after], own) = trees(z0, items, &mut req)?;
    ensure!(roots[8..] == joined, "the items are not the child's tree");

    let heights = VERIFIER_LOG_HEIGHTS.map(|log| 1 << log);
    let mut external = VerifierExternalData {
        poseidon2_compress_inputs: &req.compress,
        poseidon2_permute_inputs: &Vec::new(),
        range_check_inputs: &req.bytes,
        power_check_inputs: &req.powers,
        required_heights: Some(&heights),
        final_transcript_state: None,
    };
    let verifier = generator(&z0.sub)
        .generate_proving_ctxs(
            &z0.join_vk,
            CachedTraceCtx::PcsData(z0.join.clone()),
            std::slice::from_ref(child),
            &mut external,
            &(),
            default_duplex_sponge_recorder(),
        )
        .ok_or_eyre("the child does not fit the circuit's shape")?;
    let key = KeyRow { on: F::ONE };
    let key = AirProvingContext::simple_no_pis(RowMajorMatrix::new(vec![key.on], 1));
    let statement = AirProvingContext::simple(
        RowMajorMatrix::new(joined.to_vec(), StatementRow::<u8>::width()),
        [&roots[..8], &after].concat(),
    );
    let tables: Vec<_> = [key, statement, unset::generate_proving_ctx(&[], false)]
        .into_iter()
        .chain(verifier)
        .chain(own)
        .enumerate()
        .collect();
    debug_assert_eq!(tables.len(), first_table() + 3);
    let tables = ProvingContext::new(tables);
    z0.check_shape(&tables)?;
    Ok(tables)
}

/// Lift a join proof until a proof of the circuit does not depend on how it was made: its child is
/// a lift of a lift.
pub fn normalize(recursive: &JoinKey, proof: Proof<SC>) -> Result<Proof<SC>> {
    let lift = |proof| recursive.prove(&[proof], Mode::Replace(&[]));
    lift(lift(proof)?)
}
