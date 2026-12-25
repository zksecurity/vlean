//! Work that one worker can carry from one certificate to the next.
use super::Boundary;
use crate::{
    env::Env,
    expr::{ExprNode, E, N},
};
use indexmap::IndexSet;
use rustc_hash::FxBuildHasher;
use std::sync::Arc;
use vlean_hash::Digest;

/// Results kept between calls of `emit_batch_cached` with the same environment and boundary.
/// It empties itself when either was replaced or the imported expressions were rolled back.
/// Memory use is bounded. Every worker needs its own. The literal tables of the store are
/// public: the entries that the imported expressions refer to must not be edited in between.
#[derive(Default)]
pub struct DerivationCache {
    pub(super) digests: Digests,
}

/// Contexts of universe parameters that are numbered before starting over.
const SCOPES: usize = 1 << 12;
const MAX_ENTRIES: usize = 1 << 18;
const VACANT: E = E::MAX;

/// Digests of imported expressions. Their nodes never change while the input arena is alive,
/// and the addresses of the exported constants are fixed by the boundary's export.
#[derive(Default)]
pub(super) struct Digests {
    source: Option<(Arc<Vec<ExprNode>>, Arc<()>)>,
    scopes: IndexSet<Vec<N>, FxBuildHasher>,
    /// Direct-mapped. The full key is compared, and a collision replaces the older entry.
    entries: Vec<(E, u32, Digest)>,
}

/// A power of two in proportion to the input.
fn entries(input: &[ExprNode]) -> usize {
    input.len().next_power_of_two().min(MAX_ENTRIES)
}

impl Digests {
    pub(super) fn prepare(&mut self, env: &Env, boundary: &Boundary) {
        let (input, export) = (env.store.input(), &boundary.export);
        // Holding both allocations keeps their addresses from being reused.
        let same = self
            .source
            .as_ref()
            .is_some_and(|(i, e)| Arc::ptr_eq(i, input) && Arc::ptr_eq(e, export));
        if !same || self.scopes.len() >= SCOPES {
            self.source = Some((input.clone(), export.clone()));
            self.scopes.clear();
            self.entries.clear();
        }
    }

    /// Number an ordered list of universe parameters.
    pub(super) fn scope(&mut self, scope: &[N]) -> u32 {
        let id = self.scopes.get_index_of(scope);
        id.unwrap_or_else(|| self.scopes.insert_full(scope.to_vec()).0) as u32
    }

    fn position(&self, e: E, scope: u32) -> Option<usize> {
        let (input, _) = self.source.as_ref()?;
        ((e as usize) < input.len()).then(|| {
            let key = u64::from(scope) << 32 | u64::from(e);
            (key.wrapping_mul(0x9e37_79b9_7f4a_7c15) >> 32) as usize & (entries(input) - 1)
        })
    }

    pub(super) fn get(&self, e: E, scope: u32) -> Option<Digest> {
        let &(key, context, digest) = self.entries.get(self.position(e, scope)?)?;
        (key == e && context == scope).then_some(digest)
    }

    pub(super) fn insert(&mut self, e: E, scope: u32, digest: Digest) {
        let Some(i) = self.position(e, scope) else {
            return;
        };
        if self.entries.is_empty() {
            let (input, _) = self.source.as_ref().expect("position in an input");
            self.entries = vec![(VACANT, 0, Default::default()); entries(input)];
        }
        self.entries[i] = (e, scope, digest);
    }
}
