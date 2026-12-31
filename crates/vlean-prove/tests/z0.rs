//! The Z0 circuit under the stock proof system, which hides nothing. The join proof is that of the
//! published RH claim, whose theorem is ten levels deep.
use eyre::{ensure, eyre, OptionExt, Result};
use openvm_stark_backend::{
    codec::{Decode, Encode},
    keygen::{
        types::{MultiStarkProvingKey, MultiStarkVerifyingKey},
        MultiStarkKeygenBuilder,
    },
    proof::Proof,
    prover::{DeviceDataTransporter, ProvingContext, TraceCommitter},
    StarkEngine,
};
use openvm_stark_sdk::config::internal_params_with_100_bits_security;
use p3_field::PrimeCharacteristicRing;
use p3_matrix::dense::RowMajorMatrix;
use serde::{Deserialize, Serialize};
use std::{borrow::BorrowMut, path::Path, sync::OnceLock};
use vlean_circuit::{Engine as Stark, SC};
use vlean_hash::{self as h, Digest, F};
use vlean_join::JoinKey;
use vlean_link::Level;
use vlean_prove::{
    z0::{normalize, tables, Item, Theorem},
    JoinProver, Mode,
};
use vlean_verify::{
    bundle::AxiomSet,
    wire::{Document, Hex, Record},
};
use vlean_z0::{
    air::{EntryRow, StatementRow},
    first_table, Backend, Circuit, Engine, JOIN_AIR, STATEMENT_AIR, Z0,
};

struct Stock;

#[derive(Serialize, Deserialize)]
struct Key {
    vk: MultiStarkVerifyingKey<SC>,
    log_heights: Vec<usize>,
    join: Digest,
}

impl Engine for Stock {
    type ProvingKey = MultiStarkProvingKey<SC>;
    type VerifyingKey = Key;

    fn keygen(circuit: &Circuit) -> Result<(Self::ProvingKey, Key)> {
        let engine = Stark::new(internal_params_with_100_bits_security());
        let mut builder = MultiStarkKeygenBuilder::new(engine.config().clone());
        for air in &circuit.airs {
            builder.add_required_air(air.clone());
        }
        let pk = builder.generate_pk()?;
        for (i, air) in pk.per_air.iter().enumerate() {
            let public = if i == STATEMENT_AIR { 16 } else { 0 };
            let cached = usize::from(i == JOIN_AIR);
            let layout = &air.vk.params;
            ensure!(
                layout.num_public_values == public && layout.width.cached_mains.len() == cached,
                "AIR {i} has another layout"
            );
            ensure!(
                i < first_table() || air.vk.max_constraint_degree <= 3,
                "AIR {i} has the degree {}",
                air.vk.max_constraint_degree
            );
        }
        let key = Key {
            vk: pk.get_vk(),
            log_heights: circuit.log_heights.clone(),
            join: commit(&circuit.cached[0].1, &pk)?,
        };
        Ok((pk, key))
    }

    fn prove(pk: &Self::ProvingKey, tables: ProvingContext<Backend>) -> Result<Vec<u8>> {
        let engine = Stark::new(pk.params.clone());
        let proof = engine
            .prove(&engine.device().transport_pk_to_device(pk), tables)
            .map_err(|e| eyre!("{e:?}"))?;
        Ok(proof.encode_to_vec()?)
    }

    fn verify(key: &Key, public_values: &[Vec<F>], proof: &[u8]) -> Result<()> {
        let proof = Proof::<SC>::decode_from_bytes(proof)?;
        ensure!(proof.public_values == public_values, "public values");
        for (i, table) in proof.trace_vdata.iter().enumerate() {
            let table = table.as_ref().ok_or_eyre("a table is missing")?;
            ensure!(
                key.log_heights.get(i) == Some(&table.log_height),
                "height of AIR {i}"
            );
            let cached = if i == JOIN_AIR { &[key.join][..] } else { &[] };
            ensure!(table.cached_commitments == cached, "fixed table of AIR {i}");
        }
        Stark::new(key.vk.inner.params.clone())
            .verify(&key.vk, &proof)
            .map_err(|e| eyre!("{e:?}"))
    }
}

/// The commitment of the stock proof system to a cached table.
fn commit(table: &RowMajorMatrix<F>, pk: &MultiStarkProvingKey<SC>) -> Result<Digest> {
    let engine = Stark::new(pk.params.clone());
    let (commitment, _) = engine
        .device()
        .commit(&[table])
        .map_err(|e| eyre!("{e:?}"))?;
    Ok(commitment)
}

struct Setup {
    recursive: JoinKey,
    z0: Z0,
    pk: MultiStarkProvingKey<SC>,
    key: Key,
    claim: Claim,
}

/// The published claim: a join proof and the place of its theorem.
struct Claim {
    proof: Proof<SC>,
    theorem: Theorem,
    path: Vec<Level>,
}

fn claim() -> Result<Claim> {
    let path = "../../examples/riemann-hypothesis/riemannHypothesis.vclaim";
    let doc = Document::load(&Path::new(env!("CARGO_MANIFEST_DIR")).join(path))?;
    let opening = doc.openings().next().ok_or_eyre("the claim is empty")?;
    let theorem = Theorem {
        universes: opening.decl[0].1[0],
        name: opening.decl[0].2[0].digest(),
        ty: opening.decl[0].2[1].digest(),
        info: opening.info.digest(),
        exact: AxiomSet::from_addresses(opening.axioms)?.bits(),
        permitted: AxiomSet::ALL.bits(),
    };
    let level = |(side, sibling): &(u8, Hex)| Level {
        sibling: sibling.digest(),
        current_on_right: *side == 1,
    };
    Ok(Claim {
        proof: Proof::decode_from_bytes(doc.proof_bytes()?)?,
        theorem,
        path: opening.path.iter().map(level).collect(),
    })
}

fn setup() -> &'static Setup {
    static SETUP: OnceLock<Setup> = OnceLock::new();
    let make = || -> Result<Setup> {
        let axioms = AxiomSet::ALL.addresses();
        let axioms = [0, 1, 2].map(|i: usize| axioms[i].digest());
        let (first, recursive) = vlean_join::generate_keys()?;
        let z0 = Z0::new(&first, &recursive, axioms)?;
        let (pk, key) = Stock::keygen(&z0.circuit)?;
        ensure!(key.join == z0.join.commitment, "commitment to the join key");
        // A verifier reads its key.
        let key = serde_json::from_slice(&serde_json::to_vec(&key)?)?;
        Ok(Setup {
            recursive,
            z0,
            pk,
            key,
            claim: claim()?,
        })
    };
    SETUP.get_or_init(|| make().unwrap())
}

fn leaf(theorem: &Theorem, bits: u8) -> Digest {
    let hashes = h::theorem(theorem.universes, &theorem.name, &theorem.ty).unwrap();
    let set = setup().z0.axiom_sets[usize::from(bits)];
    h::leaf(&h::core(&hashes.address, &theorem.info, &set))
}

/// A tree with the theorem and `others` more places next to its path, each at another depth. It is
/// proved by the join circuit and normalized.
fn selection(theorem: Theorem, others: usize) -> Result<(Proof<SC>, Vec<Item>, Digest)> {
    let Claim { proof, path, .. } = &setup().claim;
    let mut current = leaf(&theorem, theorem.exact);
    let mut openings = vec![(current, path.clone())];
    let mut beside = Vec::new();
    for (i, level) in path.iter().enumerate() {
        let mut turned = path[i..].to_vec();
        turned[0] = Level {
            sibling: current,
            current_on_right: !level.current_on_right,
        };
        beside.push((level.sibling, turned));
        current = if level.current_on_right {
            h::node(&level.sibling, &current)
        } else {
            h::node(&current, &level.sibling)
        };
    }
    openings.extend(beside.iter().cycle().take(others).cloned());
    let shape = postorder(0, openings.len());
    let opened: Vec<_> = shape
        .iter()
        .map(|token| match *token {
            Some(i) => vlean_prove::Item::Open(openings[i].0, &openings[i].1),
            None => vlean_prove::Item::Branch,
        })
        .collect();
    let recursive = &setup().recursive;
    let joined = recursive.prove(std::slice::from_ref(proof), Mode::Rearrange(&opened))?;
    let items = shape
        .iter()
        .map(|token| match *token {
            Some(0) => Item::Theorem(theorem),
            Some(i) => Item::Copy(openings[i].0),
            None => Item::Branch,
        })
        .collect();
    let mut leaves: Vec<_> = openings.iter().map(|(root, _)| *root).collect();
    leaves[0] = leaf(&theorem, theorem.permitted);
    Ok((normalize(recursive, joined)?, items, h::leaf_tree(&leaves)))
}

fn postorder(from: usize, n: usize) -> Vec<Option<usize>> {
    if n == 1 {
        return vec![Some(from)];
    }
    let left = h::largest_power_of_two_below(n);
    let mut out = postorder(from, left);
    out.extend(postorder(from + left, n - left));
    out.push(None);
    out
}

/// Whether the verifier takes a proof of these tables for their own public values. The stock
/// prover can notice that a witness is wrong.
fn accepted(tables: ProvingContext<Backend>) -> bool {
    let Setup { pk, key, .. } = setup();
    let public: Vec<_> = tables
        .per_trace
        .iter()
        .map(|t| t.1.public_values.clone())
        .collect();
    let prove = std::panic::AssertUnwindSafe(|| Stock::prove(pk, tables));
    match std::panic::catch_unwind(prove) {
        Ok(Ok(proof)) => Stock::verify(key, &public, &proof).is_ok(),
        _ => false,
    }
}

#[test]
fn z0_accepts_openings_of_any_depth_and_number() -> Result<()> {
    let Setup {
        z0, pk, key, claim, ..
    } = setup();
    let mut sizes = Vec::new();
    for others in [0, 4, 63] {
        let (child, items, after) = selection(claim.theorem, others)?;
        let proof = Stock::prove(pk, tables(z0, &child, &items)?)?;
        let public = z0.public_values(h::empty(), after);
        Stock::verify(key, &public, &proof)?;
        for i in [0, 15] {
            let mut other = public;
            other[STATEMENT_AIR][i] += F::ONE;
            assert!(Stock::verify(key, &other, &proof).is_err(), "limb {i}");
        }
        sizes.push(proof.len());
    }
    assert!(sizes.windows(2).all(|pair| pair[0] == pair[1]), "{sizes:?}");
    Ok(())
}

#[test]
fn z0_lifts_a_join_proof_as_it_is() -> Result<()> {
    let Setup {
        z0,
        recursive,
        claim,
        ..
    } = setup();
    let child = normalize(recursive, claim.proof.clone())?;
    let after: Digest = child.public_values[1][8..].try_into()?;
    let tables = tables(z0, &child, &[Item::Copy(after)])?;
    assert_eq!(
        tables.per_trace[STATEMENT_AIR].1.public_values,
        [h::empty(), after].concat()
    );
    assert!(accepted(tables));
    Ok(())
}

#[test]
fn z0_refuses_wrong_witnesses() -> Result<()> {
    let Setup { z0, claim, .. } = setup();
    let (child, items, _) = selection(claim.theorem, 1)?;
    assert!(
        tables(z0, &child, &items[..1]).is_err(),
        "the items are another tree"
    );
    assert!(
        tables(z0, &claim.proof, &[Item::Copy(h::empty())]).is_err(),
        "the join proof is not normalized"
    );

    // All hashes of a permitted set are in the witness, whatever the set is. So a wrong set is
    // refused for itself.
    let edited = |permitted: u8, edit: &dyn Fn(&mut EntryRow<F>)| -> Result<bool> {
        let mut items = items.clone();
        items[0] = Item::Theorem(Theorem {
            permitted,
            ..claim.theorem
        });
        let mut tables = tables(z0, &child, &items)?;
        let width = EntryRow::<u8>::width();
        let table = &mut tables.per_trace[first_table() + 1].1.common_main;
        edit(table.values[..width].borrow_mut());
        Ok(accepted(tables))
    };
    let all = AxiomSet::ALL.bits();
    assert_eq!(claim.theorem.exact, all, "the fixture uses every axiom");
    assert!(edited(all, &|_| ())?);
    assert!(!edited(0, &|_| ())?, "fewer axioms than are used");
    for k in 0..3 {
        assert!(!edited(all ^ 1 << k, &|_| ())?, "without axiom {k}");
    }
    assert!(
        !edited(0, &|row| row.bits[1] = [F::ONE; 3])?,
        "bits of another set than the permitted one"
    );
    assert!(
        !edited(0, &|row| row.bits[0] = [F::ZERO; 3])?,
        "bits of another set than the exact one"
    );
    assert!(!edited(all, &|row| row.info[0] += F::ONE)?, "another info");
    assert!(
        !edited(all, &|row| row.name[0] += F::ONE)?,
        "a preimage of another address"
    );
    assert!(!edited(all, &|row| row.on = F::ZERO)?, "an unused row");

    // Another root for the child.
    let mut tables = tables(z0, &child, &items)?;
    let width = StatementRow::<u8>::width();
    let table = &mut tables.per_trace[STATEMENT_AIR].1.common_main;
    let row: &mut StatementRow<F> = table.values[..width].borrow_mut();
    row.joined[0] += F::ONE;
    assert!(!accepted(tables));
    Ok(())
}
