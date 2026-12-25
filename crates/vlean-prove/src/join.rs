//! Witness and proof of a join over one or two accumulator proofs.
use crate::link::{double_path_trace, item_paths, Requests};
use eyre::{ensure, Result};
use openvm_continuations::circuit::inner::unset;
use openvm_cpu_backend::CpuBackend;
use openvm_recursion_circuit::system::{CachedTraceCtx, VerifierExternalData, VerifierTraceGen};
use openvm_stark_backend::prover::stacked_pcs::StackedLayout;
use openvm_stark_backend::{
    proof::Proof,
    prover::{
        AirProvingContext, CommittedTraceData, DeviceDataTransporter, ProverBackend, ProvingContext,
    },
    StarkEngine,
};
use openvm_stark_sdk::config::baby_bear_poseidon2::default_duplex_sponge_recorder;
use p3_field::{PrimeCharacteristicRing, PrimeField32};
use p3_matrix::dense::RowMajorMatrix;
use std::borrow::BorrowMut;
use vlean_circuit::{Engine, SC};
use vlean_hash::Digest;
use vlean_hash::F;
use vlean_join::{
    air::{ItemRow, KeyRow, StatementRow},
    JoinKey,
};
use vlean_link::{Level, SubCircuit};
type PB = CpuBackend<SC>;

/// Postorder description of the output shape. Branch combines the last two subtrees.
#[derive(Clone, Copy)]
pub enum Item<'a> {
    Empty,
    Open(Digest, &'a [Level]),
    Branch,
}
#[derive(Clone, Copy)]
pub enum Mode<'a> {
    Replace(&'a [Level]),
    Rearrange(&'a [Item<'a>]),
}

struct ItemTree {
    rows: AirProvingContext<PB>,
    paths: AirProvingContext<PB>,
    root: Digest,
    size: usize,
}
impl ItemTree {
    fn build(items: &[Item<'_>], target: Digest, req: &mut Requests) -> Result<Self> {
        ensure!(
            !items.is_empty() && items.len() <= 1 << 19,
            "item table height"
        );
        let width = ItemRow::<u8>::width();
        let mut rows = F::zero_vec(width * items.len().next_power_of_two());
        let mut stack: Vec<(usize, usize, Digest)> = Vec::new();
        let mut openings = Vec::new();
        let mut leaves = 0;
        let mut path_height = 0;
        for (item, chunk) in items.iter().zip(rows.chunks_exact_mut(width)) {
            let row: &mut ItemRow<F> = chunk.borrow_mut();
            row.target = target;
            let (index, size) = match *item {
                Item::Branch => {
                    let (ri, rn, right) = stack
                        .pop()
                        .ok_or_else(|| eyre::eyre!("missing right item"))?;
                    let (li, ln, left) = stack
                        .pop()
                        .ok_or_else(|| eyre::eyre!("missing left item"))?;
                    debug_assert_eq!(li + ln, ri);
                    row.branch = F::ONE;
                    row.lb = req.bytes(ln - 1);
                    row.rb = req.bytes(rn - 1);
                    row.left = left;
                    row.right = right;
                    let initial = vlean_hash::hash_tagged(vlean_hash::tag::NODE, &[], &[])?;
                    row.mid = req.hash(initial, left);
                    row.x = req.hash(row.mid, right);
                    (li, ln + rn)
                }
                leaf => {
                    let index = leaves;
                    leaves += 1;
                    if let Item::Open(x, levels) = leaf {
                        ensure!(levels.len() <= 256, "item opening exceeds 256 levels");
                        path_height += levels.len() + 1;
                        ensure!(path_height <= 1 << 19, "path table height");
                        row.open = F::ONE;
                        row.k = F::from_usize(levels.len());
                        row.x = x;
                        openings.push((index, x, levels));
                    } else {
                        row.empty = F::ONE;
                        row.x = vlean_hash::empty();
                    }
                    (index, 1)
                }
            };
            row.i = F::from_usize(index);
            stack.push((index, size, row.x));
        }
        ensure!(stack.len() == 1, "detached item subtree");
        Ok(Self {
            rows: AirProvingContext::simple_no_pis(RowMajorMatrix::new(rows, width)),
            paths: item_paths(openings, target, req)?,
            root: stack[0].2,
            size: leaves,
        })
    }
}

pub trait JoinProver {
    fn proving_ctx(&self, children: &[Proof<SC>], mode: Mode<'_>) -> Result<ProvingContext<PB>>;
    fn prove(&self, children: &[Proof<SC>], mode: Mode<'_>) -> Result<Proof<SC>>;
    fn prove_ctx(&self, ctx: ProvingContext<PB>) -> Result<Proof<SC>>;
}

impl JoinProver for JoinKey {
    fn proving_ctx(&self, children: &[Proof<SC>], mode: Mode<'_>) -> Result<ProvingContext<PB>> {
        proving_ctx_on(
            self,
            &crate::Host,
            |flag| self.commit_child(flag),
            children,
            mode,
        )
    }
    fn prove(&self, children: &[Proof<SC>], mode: Mode<'_>) -> Result<Proof<SC>> {
        let ctx = self.proving_ctx(children, mode)?;
        self.prove_ctx(ctx)
    }

    fn prove_ctx(&self, ctx: ProvingContext<PB>) -> Result<Proof<SC>> {
        let pk = self.proving_key();
        let engine = crate::ProvingEngine::new(pk.params.clone());
        crate::prove_main(&engine, &engine.device().transport_pk_to_device(pk), ctx)
            .map_err(|e| eyre::eyre!("join STARK: {e:?}"))
    }
}

/// Build the join witness on `device`. `cache` returns the child key of a layer flag committed
/// there. The children are verified first, since the recursive trace generator indexes them
/// unchecked.
pub fn proving_ctx_on<D: crate::RecursionDevice>(
    key: &JoinKey,
    device: &D,
    cache: impl FnOnce(u32) -> Result<CommittedTraceData<D::Backend>>,
    children: &[Proof<SC>],
    mode: Mode<'_>,
) -> Result<ProvingContext<D::Backend>>
where
    SubCircuit: VerifierTraceGen<D::Backend, SC, D::Ctx>,
    <D::Backend as ProverBackend>::Matrix: Clone,
{
    ensure!(
        (1..=2).contains(&children.len())
            && (children.len() == 1 || matches!(mode, Mode::Replace(_))),
        "mode and child count disagree"
    );
    ensure!(
        children.iter().all(|p| p.public_values.len() >= 2
            && p.public_values[0].len() == 66
            && p.public_values[1].len() == 16),
        "child PV layout"
    );
    let meta = &children[0].public_values[0];
    let flag = meta[0].as_canonical_u32();
    let vk = key.child_vk(flag)?;
    let pk = key.proving_key();
    // Verify untrusted children before the backend trace generator indexes proof data.
    let verifier = Engine::new(vk.inner.params.clone());
    for child in children {
        ensure!(child.public_values[0][0] == meta[0], "mixed child layers");
        verifier
            .verify(vk, child)
            .map_err(|e| eyre::eyre!("child STARK: {e:?}"))?;
    }
    let cache = cache(flag)?;
    let mut p = meta.clone();
    p[0] = F::from_u8(key.flag());
    p[49] = F::from_u32(flag);
    let offset = [17, 33, 50][flag as usize];
    p[offset..offset + 8].copy_from_slice(&cache.commitment);
    p[offset + 8..offset + 16].copy_from_slice(&vk.pre_hash);
    let mut req = Requests::default();
    let mut keys = F::zero_vec(KeyRow::<u8>::width() * children.len());
    for (i, (child, row)) in children
        .iter()
        .zip(keys.as_chunks_mut::<{ KeyRow::<u8>::width() }>().0)
        .enumerate()
    {
        let k: &mut KeyRow<F> = row.as_mut_slice().borrow_mut();
        let depth = child.public_values[0][49].as_canonical_u32();
        ensure!(
            matches!((flag, depth), (0 | 1, 0) | (2, 1 | 2)),
            "child profile"
        );
        k.i = F::from_usize(i);
        k.v = F::ONE;
        k.l = F::from_bool(flag == 0);
        k.j = F::from_bool(flag == 1);
        k.u = F::from_bool(flag == 2 && depth == 1);
        k.child.copy_from_slice(&child.public_values[0]);
    }
    let mut statements = F::zero_vec(StatementRow::<u8>::width());
    let row: &mut StatementRow<F> = statements.as_mut_slice().borrow_mut();
    let roots = |child: &Proof<SC>| -> (Digest, Digest) {
        let pv = &child.public_values[1];
        (pv[..8].try_into().unwrap(), pv[8..].try_into().unwrap())
    };
    (row.a0, row.b0) = roots(&children[0]);
    let (before, after, optional) = match mode {
        Mode::Replace(levels) => {
            let (a, b) = if let Some(right) = children.get(1) {
                row.t = F::ONE;
                (row.a1, row.b1) = roots(right);
                (row.a1, row.b1)
            } else {
                row.u = F::ONE;
                (row.a0, row.b0)
            };
            row.k = F::from_usize(levels.len());
            let (path, outer, after) = double_path_trace(a, b, levels, &mut req)?;
            let before = if children.len() == 2 {
                ensure!(outer == row.b0, "Replace middle roots differ");
                row.a0
            } else {
                outer
            };
            (before, after, vec![(42, path)])
        }
        Mode::Rearrange(items) => {
            row.a = F::ONE;
            let tree = ItemTree::build(items, row.b0, &mut req)?;
            row.nb = req.bytes(tree.size);
            (row.a0, tree.root, vec![(43, tree.paths), (44, tree.rows)])
        }
    };
    let mut external = VerifierExternalData {
        poseidon2_compress_inputs: &req.compress,
        poseidon2_permute_inputs: &Vec::new(),
        range_check_inputs: &req.bytes,
        power_check_inputs: &req.powers,
        required_heights: None,
        final_transcript_state: None,
    };
    let sub = key
        .sub()
        .generate_proving_ctxs(
            vk,
            CachedTraceCtx::PcsData(cache),
            children,
            &mut external,
            device.ctx(),
            default_duplex_sponge_recorder(),
        )
        .ok_or_else(|| eyre::eyre!("verifier trace generation failed"))?;
    let head = AirProvingContext::simple(RowMajorMatrix::new(keys, KeyRow::<u8>::width()), p);
    let stmt = AirProvingContext::simple(
        RowMajorMatrix::new(statements, StatementRow::<u8>::width()),
        [before, after].concat(),
    );
    let mut tables = Vec::new();
    for (i, host) in [head, stmt, unset::generate_proving_ctx(&[], false)]
        .into_iter()
        .enumerate()
    {
        tables.push((i, device.upload(host)?));
    }
    tables.extend((tables.len()..).zip(sub));
    for (i, host) in optional {
        tables.push((i, device.upload(host)?));
    }
    let params = &pk.params;
    let mut dims = Vec::new();
    let mut slots = 0usize;
    let mut cached_width = 0;
    for (i, t) in &tables {
        let h = t.height();
        ensure!(
            h.is_power_of_two() && h <= 1 << params.log_stacked_height(),
            "AIR {i} padded height {h} exceeds stacking height"
        );
        let log = h.ilog2() as usize;
        let v = &pk.per_air[*i].vk;
        slots += v.num_interactions() * h.max(1 << params.l_skip);
        dims.push((v.params.width.common_main, log));
        for &w in &v.params.width.cached_mains {
            cached_width +=
                StackedLayout::new(params.l_skip, params.log_stacked_height(), vec![(w, log)])?
                    .width();
        }
    }
    dims.sort_by_key(|d| std::cmp::Reverse(d.1));
    let common = StackedLayout::new(params.l_skip, params.log_stacked_height(), dims)?.width();
    ensure!(
        common + cached_width <= params.w_stack
            && slots < (params.logup.max_interaction_count as usize),
        "join shape exceeds stacking width or LogUp budget"
    );
    Ok(ProvingContext::new(tables))
}
