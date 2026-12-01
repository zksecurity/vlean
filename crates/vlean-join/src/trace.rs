use super::*;
use crate::air::{ItemRow, KeyRow, StatementRow};
use openvm_continuations::circuit::inner::unset;
use openvm_cpu_backend::CpuBackend;
use openvm_recursion_circuit::system::{CachedTraceCtx, VerifierExternalData, VerifierTraceGen};
use openvm_stark_backend::prover::stacked_pcs::StackedLayout;
use openvm_stark_backend::{
    proof::Proof,
    prover::{AirProvingContext, DeviceDataTransporter, ProvingContext},
};
use openvm_stark_sdk::config::baby_bear_poseidon2::default_duplex_sponge_recorder;
use openvm_verify_stark_host::pvs::VkCommit;
use p3_field::{PrimeCharacteristicRing, PrimeField32};
use p3_matrix::dense::RowMajorMatrix;
use std::borrow::BorrowMut;
use vlean_hash::Digest;
use vlean_link::{double_path_trace, item_paths, Level, Requests};
use vlean_spike::F;
type PB = CpuBackend<SC>;
fn generator(sub: &SubCircuit) -> &impl VerifierTraceGen<PB, SC, ()> {
    sub
}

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

impl JoinKey {
    pub fn child_vk(&self, flag: u32) -> Result<&Vk> {
        match (self.flag, flag) {
            (1, 0) | (2, 1) => Ok(&self.child),
            (2, 2) => self
                .self_child
                .as_deref()
                .ok_or_else(|| eyre::eyre!("unchecked recursive key")),
            _ => eyre::bail!("wrong layer"),
        }
    }
    pub fn child_pin(&self, flag: u32) -> Result<VkCommit<F>> {
        let vk = self.child_vk(flag)?;
        if let Some(pin) = self.producer_child_pins[flag as usize].get() {
            return Ok(*pin);
        }
        let engine = Engine::new(self.pk.params.clone());
        Ok(VkCommit {
            vk_pre_hash: vk.pre_hash,
            cached_commit: generator(&self.sub).commit_child_vk(&engine, vk).commitment,
        })
    }
    pub fn proving_ctx(
        &self,
        children: &[Proof<SC>],
        mode: Mode<'_>,
    ) -> Result<ProvingContext<PB>> {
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
        let vk = self.child_vk(flag)?;
        let engine = Engine::new(self.pk.params.clone());
        // Verify untrusted children before the backend trace generator indexes proof data.
        let verifier = Engine::new(vk.inner.params.clone());
        for child in children {
            ensure!(child.public_values[0][0] == meta[0], "mixed child layers");
            verifier
                .verify(vk, child)
                .map_err(|e| eyre::eyre!("child STARK: {e:?}"))?;
        }
        let cache = generator(&self.sub).commit_child_vk(&engine, vk);
        self.producer_child_pins[flag as usize].get_or_init(|| VkCommit {
            vk_pre_hash: vk.pre_hash,
            cached_commit: cache.commitment,
        });
        let mut p = meta.clone();
        p[0] = F::from_u8(self.flag);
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
        let sub = generator(&self.sub)
            .generate_proving_ctxs(
                vk,
                CachedTraceCtx::PcsData(cache),
                children,
                &mut external,
                &(),
                default_duplex_sponge_recorder(),
            )
            .ok_or_else(|| eyre::eyre!("verifier trace generation failed"))?;
        let key = AirProvingContext::simple(RowMajorMatrix::new(keys, KeyRow::<u8>::width()), p);
        let stmt = AirProvingContext::simple(
            RowMajorMatrix::new(statements, StatementRow::<u8>::width()),
            [before, after].concat(),
        );
        let mut tables: Vec<_> = [key, stmt, unset::generate_proving_ctx(&[], false)]
            .into_iter()
            .chain(sub)
            .enumerate()
            .collect();
        tables.extend(optional);
        let params = &self.pk.params;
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
            let v = &self.pk.per_air[*i].vk;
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
    pub fn prove(&self, children: &[Proof<SC>], mode: Mode<'_>) -> Result<Proof<SC>> {
        let ctx = self.proving_ctx(children, mode)?;
        self.prove_ctx(ctx)
    }

    pub fn prove_ctx(&self, ctx: ProvingContext<PB>) -> Result<Proof<SC>> {
        let engine = Engine::new(self.pk.params.clone());
        engine
            .prove(&engine.device().transport_pk_to_device(&self.pk), ctx)
            .map_err(|e| eyre::eyre!("join STARK: {e:?}"))
    }
}
