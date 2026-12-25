//! Untrusted recording of whole admission units. The resulting certificates
//! still require replay and a check of their public boundary.
use eyre::{ensure, Result};
use std::{
    collections::HashSet,
    io::{BufReader, Read},
    sync::{atomic::AtomicUsize, Arc},
};
mod archive;
pub use archive::{Archive, Batch};
use sha2::Digest;
use vlean_cert::Certificate;
use vlean_import::Import;
use vlean_trace::{
    certificate::{self, BatchEmissionFailure, Boundary},
    env::{self, ConstInfo, Declaration, Env},
    inductive,
    tc::{Options, TypeChecker},
};

pub fn members(d: &Declaration) -> Vec<&ConstInfo> {
    match d {
        Declaration::Simple(c) => vec![c],
        Declaration::Inductive { types, ctors, recs } => {
            types.iter().chain(ctors).chain(recs).collect()
        }
    }
}

pub fn check_native(
    env: &mut Env,
    d: &Declaration,
    unfold_theorems: bool,
) -> vlean_trace::tc::R<()> {
    let cp = env.store.checkpoint();
    let opts = Options { unfold_theorems };
    let result = match d {
        Declaration::Simple(c) => TypeChecker::new(env, opts).check_simple(c),
        Declaration::Inductive { types, ctors, recs } => {
            inductive::add_inductive(env, opts, types.clone(), ctors.clone(), recs.clone())
                .map(|_| ())
        }
    };
    if matches!(d, Declaration::Inductive { .. }) {
        for c in members(d) {
            env.consts.remove(&c.name);
        }
    }
    env.store.rollback(cp);
    result
}

/// Planner metadata stripped of the importer's expression tables.
pub struct Metadata {
    pub import: Import,
    pub cores: Vec<[u32; 8]>,
    sizes: Vec<u64>,
}

impl Metadata {
    /// Cover every addressable admission unit in order. A block stays whole
    /// even if its own node count exceeds the target. Sizes are estimates of
    /// input work, not bounds on the number of derived rules.
    pub fn groups(&self, target: u64) -> Result<Vec<Job>> {
        ensure!(target > 0, "expected a positive node target");
        let mut jobs = Vec::new();
        let mut indices = Vec::new();
        let mut size = 0u64;
        for (i, &count) in self.sizes.iter().enumerate() {
            if !indices.is_empty() && count > target.saturating_sub(size) {
                jobs.push(Job {
                    indices: std::mem::take(&mut indices),
                    rows: 0,
                });
                size = 0;
            }
            indices.push(i);
            size = size.saturating_add(count);
        }
        if !indices.is_empty() {
            jobs.push(Job { indices, rows: 0 });
        }
        Ok(jobs)
    }
}

pub struct Recorder {
    input_sha256: [u8; 32],
    env: Env,
    next: usize,
    decls: Arc<[Declaration]>,
    boundary: Boundary,
}

impl Recorder {
    pub fn load(reader: impl Read) -> Result<(Self, Metadata)> {
        let mut input = archive::Hashed {
            inner: reader,
            hash: Default::default(),
        };
        let (mut env, mut decls, mut s) =
            env::load_with_import(BufReader::new(&mut input)).map_err(eyre::Report::msg)?;
        let cores = (0..s.decls.len())
            .map(|i| vlean_hash::to_u32s(&s.core(i as u32)))
            .collect();
        let mut meta = Import::new();
        meta.skipped = std::mem::take(&mut s.skipped);
        meta.decls = std::mem::take(&mut s.decls);
        meta.names = std::mem::take(&mut s.names);
        meta.by_name = std::mem::take(&mut s.by_name);
        meta.axiom_sets = std::mem::take(&mut s.axiom_sets);
        meta.blocks = std::mem::take(&mut s.blocks);
        drop(s);
        decls.retain(|d| {
            members(d)
                .iter()
                .all(|c| meta.by_name.contains_key(&c.name))
        });
        let sizes = decls
            .iter()
            .map(|d| {
                let c = &meta.decls[meta.by_name[&members(d)[0].name] as usize];
                c.block.map_or(c.size, |b| meta.blocks[b as usize].size)
            })
            .collect();
        let boundary = Boundary::from_export(&env, &decls, &mut meta)?;
        env.store.separate_input_index();
        ensure!(
            env.consts.is_empty(),
            "expected export with empty initial environment"
        );
        Ok((
            Self {
                input_sha256: input.hash.finalize().into(),
                env,
                next: 0,
                decls: decls.into(),
                boundary,
            },
            Metadata {
                sizes,
                import: meta,
                cores,
            },
        ))
    }

    pub fn declarations(&self) -> &[Declaration] {
        &self.decls
    }

    pub fn name(&self, c: &ConstInfo) -> String {
        self.env.name_string(c.name)
    }

    pub fn release_scratch(&mut self) {
        self.env.store.release_empty_scratch_indices();
    }

    pub fn native(&mut self, index: usize, unfold: bool) -> Result<()> {
        ensure!(index < self.decls.len(), "unit index outside export");
        self.prefix(index);
        Ok(check_native(&mut self.env, &self.decls[index], unfold)?)
    }

    fn prefix(&mut self, index: usize) {
        if self.next > index {
            for d in &self.decls[index..self.next] {
                for c in members(d) {
                    self.env.consts.remove(&c.name);
                }
            }
        } else {
            for d in &self.decls[self.next..index] {
                for c in members(d) {
                    self.env.add(c.clone());
                }
            }
        }
        self.env.quot_initialized = self.env.quot_package_present();
        self.next = index;
    }

    /// Record one batch on the calling thread, in the supplied order. Use
    /// a large stack for recursive terms. Keep failure details for adaptive
    /// splitting and restore the environment even after a capped failure.
    pub fn emit(
        &mut self,
        indices: &[usize],
        max_rows: Option<usize>,
        progress: Option<&AtomicUsize>,
    ) -> Result<Certificate, BatchEmissionFailure> {
        let invalid = |msg: &str| BatchEmissionFailure {
            error: vlean_trace::tc::KernelError::operational(msg.into()),
            row_limit_hit: false,
            unit_usage: None,
        };
        let last = *indices
            .iter()
            .max()
            .ok_or_else(|| invalid("empty admission batch"))?;
        if last >= self.decls.len() {
            return Err(invalid("unit index outside export"));
        }
        if indices.iter().collect::<HashSet<_>>().len() != indices.len() {
            return Err(invalid("duplicate unit index"));
        }
        // Install the external interfaces once. Withhold every selected unit,
        // including those earlier in export order, until its admission succeeds.
        self.prefix(last + 1);
        let units: Vec<_> = indices.iter().map(|&i| &self.decls[i]).collect();
        for d in &units {
            for c in members(d) {
                self.env.consts.remove(&c.name);
            }
        }
        self.env.quot_initialized = self.env.quot_package_present();
        let result = certificate::emit_batch_with_usage(
            &mut self.env,
            &mut self.boundary,
            units.iter().copied(),
            max_rows,
            progress,
        );
        for d in units {
            for c in members(d) {
                self.env.add(c.clone());
            }
        }
        result
    }
}

mod workers;
pub use workers::{Job, Recorded};
