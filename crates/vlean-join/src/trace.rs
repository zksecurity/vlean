use super::*;
use crate::air::{KeyRow, StatementRow};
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
use p3_field::{Field, PrimeCharacteristicRing, PrimeField32};
use p3_matrix::dense::RowMajorMatrix;
use std::borrow::BorrowMut;
use vlean_hash::Digest;
use vlean_link::{weakening_trace, Level};
use vlean_spike::F;
type PB = CpuBackend<SC>;
fn generator(sub: &SubCircuit) -> &impl VerifierTraceGen<PB, SC, ()> {
    sub
}

impl JoinKey {
    fn child_vk(&self, flag: u32) -> Result<&Vk> {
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
        let engine = Engine::new(self.pk.params.clone());
        Ok(VkCommit {
            vk_pre_hash: vk.pre_hash,
            cached_commit: generator(&self.sub).commit_child_vk(&engine, vk).commitment,
        })
    }
    pub fn proving_ctx(
        &self,
        children: &[Proof<SC>],
        context: Digest,
        paths: &[&[Level]],
    ) -> Result<ProvingContext<PB>> {
        ensure!(
            (1..=2).contains(&children.len()) && paths.len() == children.len(),
            "need one or two children with corresponding paths"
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
        let mut p = meta.clone();
        p[0] = F::from_u8(self.flag);
        let max_depth = children
            .iter()
            .map(|c| c.public_values[0][49].as_canonical_u32())
            .max()
            .unwrap();
        ensure!(max_depth <= 255, "terminal child depth");
        p[49] = F::from_u32(max_depth + u32::from(self.flag - 1));
        let offset = [17, 33, 50][flag as usize];
        p[offset..offset + 8].copy_from_slice(&cache.commitment);
        p[offset + 8..offset + 16].copy_from_slice(&vk.pre_hash);
        let endpoints: Vec<_> = children
            .iter()
            .zip(paths)
            .map(|(c, path)| (c.public_values[1][8..].try_into().unwrap(), *path))
            .collect();
        let (path, mut req) = weakening_trace(&endpoints, context)?;
        let mut keys = F::zero_vec(KeyRow::<u8>::width() * children.len());
        let mut statements = F::zero_vec(StatementRow::<u8>::width() * 2);
        let mut subjects = [vlean_hash::empty(); 2];
        for (i, row) in statements
            .as_chunks_mut::<{ StatementRow::<u8>::width() }>()
            .0
            .iter_mut()
            .enumerate()
        {
            let s: &mut StatementRow<F> = row.as_mut_slice().borrow_mut();
            s.a = F::from_bool(i == 0);
            s.b = F::from_bool(i == 1);
            if let Some(c) = children.get(i) {
                let d = c.public_values[0][49];
                let depth = d.as_canonical_u32();
                let width = KeyRow::<u8>::width();
                let k: &mut KeyRow<F> = keys[i * width..(i + 1) * width].borrow_mut();
                k.i = F::from_usize(i);
                k.v = F::ONE;
                k.l = F::from_bool(flag == 0);
                k.j = F::from_bool(flag == 1);
                k.u = F::from_bool(flag == 2 && depth == 1);
                k.inv = (d * (d - F::ONE)).try_inverse().unwrap_or(F::ZERO);
                k.gap = std::array::from_fn(|j| F::from_u32(((max_depth - depth) >> j) & 1));
                k.child.copy_from_slice(&c.public_values[0]);
                req.bytes.push(depth as usize);
                s.v = F::ONE;
                s.w = F::from_bool(!paths[i].is_empty());
                s.k = F::from_usize(paths[i].len());
                subjects[i].copy_from_slice(&c.public_values[1][..8]);
                s.y = endpoints[i].0;
            }
            s.x = subjects[i];
        }
        let subject = if children.len() == 2 {
            let inner = req.hash(subjects[0], subjects[1]);
            for (i, row) in statements
                .as_chunks_mut::<{ StatementRow::<u8>::width() }>()
                .0
                .iter_mut()
                .enumerate()
            {
                let s: &mut StatementRow<F> = row.as_mut_slice().borrow_mut();
                s.half.copy_from_slice(&inner[4 * i..4 * i + 4]);
            }
            let mut tag = [F::ZERO; 8];
            tag[0] = F::from_u32(vlean_hash::tag::NODE);
            req.hash(tag, inner)
        } else {
            subjects[0]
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
            [subject, context].concat(),
        );
        let mut tables: Vec<_> = [key, stmt, unset::generate_proving_ctx(&[], false)]
            .into_iter()
            .chain(sub)
            .enumerate()
            .collect();
        tables.push((43, path));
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
    /// Lift one proof, optionally extending its context opening.
    pub fn lift(&self, child: &Proof<SC>, context: Digest, path: &[Level]) -> Result<Proof<SC>> {
        self.prove(std::slice::from_ref(child), context, &[path])
    }

    /// Join two ordered child proofs under their common verifying key.
    pub fn join(
        &self,
        children: &[Proof<SC>; 2],
        context: Digest,
        paths: [&[Level]; 2],
    ) -> Result<Proof<SC>> {
        self.prove(children, context, &paths)
    }

    pub fn prove(
        &self,
        children: &[Proof<SC>],
        context: Digest,
        paths: &[&[Level]],
    ) -> Result<Proof<SC>> {
        let ctx = self.proving_ctx(children, context, paths)?;
        let engine = Engine::new(self.pk.params.clone());
        engine
            .prove(&engine.device().transport_pk_to_device(&self.pk), ctx)
            .map_err(|e| eyre::eyre!("join STARK: {e:?}"))
    }
}
