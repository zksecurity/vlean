//! Work that one worker can carry from one certificate to the next.
use super::Boundary;
use crate::{
    env::Env,
    expr::{ExprNode, E, N},
};
use indexmap::IndexSet;
use rustc_hash::{FxBuildHasher, FxHashSet, FxHasher};
use std::{
    hash::{Hash, Hasher},
    sync::{Arc, OnceLock},
};
use vlean_hash::{self as h, Digest};

/// Results kept between calls of `emit_batch_cached` with the same environment and boundary.
/// It empties itself when either was replaced or the imported expressions were rolled back.
/// Memory use is bounded. Every worker needs its own. The literal tables of the store are
/// public: the entries that the imported expressions refer to must not be edited in between.
#[derive(Default)]
pub struct DerivationCache {
    pub(super) digests: Digests,
}

impl Binary {
    /// Every binary expression of one kind has the same initial hash state.
    /// Keep the three states once across all workers.
    fn start(self) -> &'static Digest {
        static STATES: OnceLock<[Digest; 3]> = OnceLock::new();
        let states = STATES.get_or_init(|| {
            [h::tag::EXPR_APP, h::tag::EXPR_LAM, h::tag::EXPR_PI]
                .map(|tag| h::hash(&h::header(tag, &[]).unwrap(), &[]))
        });
        &states[self as usize]
    }

    pub(super) fn digest(self, a: &Digest, b: &Digest) -> Digest {
        h::compress(&h::compress(self.start(), a), b)
    }

    #[cfg(test)]
    fn reference(self, a: &Digest, b: &Digest) -> Digest {
        match self {
            Self::App => vlean_hash::expr_app(a, b),
            Self::Lam => vlean_hash::expr_lam(a, b),
            Self::Pi => vlean_hash::expr_pi(a, b),
        }
    }
}

/// Contexts of universe parameters that are numbered before starting over.
const SCOPES: usize = 1 << 12;
const MAX_ENTRIES: usize = 1 << 18;
const NODES: usize = 1 << 14;
const PREFIXES: usize = NODES / 4;
const VACANT: E = E::MAX;

/// Digests of imported expressions. Their nodes never change while the input arena is alive,
/// and the addresses of the exported constants are fixed by the boundary's export.
#[derive(Default)]
pub(super) struct Digests {
    source: Option<(Arc<Vec<ExprNode>>, Arc<()>)>,
    scopes: IndexSet<Vec<N>, FxBuildHasher>,
    /// Direct-mapped. The full key is compared, and a collision replaces the older entry.
    entries: Vec<(E, u32, Digest)>,
    /// Constants whose frozen interface was hashed and agreed with their address.
    addressed: FxHashSet<N>,
    /// Digests of binary nodes over known children, direct-mapped as well. These only depend
    /// on the key. Expressions outside the input often have the same digests in many
    /// certificates.
    nodes: Vec<(Option<Binary>, [Digest; 3])>,
    /// Partial applications can share a function, and binders can share a domain.
    /// The kind and the complete first digest are the only inputs at this point.
    prefixes: Vec<(Option<Binary>, [Digest; 2])>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Binary {
    App,
    Lam,
    Pi,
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
            self.addressed.clear();
        }
    }

    pub(super) fn is_addressed(&self, n: N) -> bool {
        self.addressed.contains(&n)
    }

    /// The caller compared the hashes of this constant of the export, whose interface consists
    /// of `expressions`. The boundary fixes the interface and the address, and imported
    /// expressions keep their meaning. Another interface is checked every time.
    pub(super) fn set_addressed(&mut self, n: N, expressions: impl IntoIterator<Item = E>) {
        let Some((input, _)) = &self.source else {
            return;
        };
        if expressions.into_iter().all(|e| (e as usize) < input.len()) {
            self.addressed.insert(n);
        }
    }

    pub(super) fn node(&mut self, kind: Binary, a: Digest, b: Digest) -> Digest {
        if self.nodes.is_empty() {
            self.nodes = vec![Default::default(); NODES];
            self.prefixes = vec![Default::default(); PREFIXES];
        }
        let mut hasher = FxHasher::default();
        (kind as u8, a).hash(&mut hasher);
        let prefix_index = hasher.finish() as usize & (PREFIXES - 1);
        b.hash(&mut hasher);
        let entry = &mut self.nodes[hasher.finish() as usize & (NODES - 1)];
        if entry.0 != Some(kind) || entry.1[..2] != [a, b] {
            let prefix = &mut self.prefixes[prefix_index];
            if prefix.0 != Some(kind) || prefix.1[0] != a {
                *prefix = (Some(kind), [a, h::compress(kind.start(), &a)]);
            }
            *entry = (Some(kind), [a, b, h::compress(&prefix.1[1], &b)]);
        }
        entry.1[2]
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

#[cfg(test)]
mod tests {
    use super::*;

    fn digest(n: u64) -> Digest {
        vlean_hash::expr_bvar(n).unwrap()
    }

    fn fixture() -> (Env, Boundary) {
        let mut env = Env::default();
        for i in 0..3 {
            env.store.bvar(i);
        }
        env.store.separate_input_index();
        (env, Boundary::default())
    }

    #[test]
    fn a_context_is_an_ordered_list_and_scratch_expressions_are_never_kept() {
        let (mut env, boundary) = fixture();
        let scratch = env.store.bvar(9);
        let mut cache = Digests::default();
        cache.prepare(&env, &boundary);
        let (uv, vu) = (cache.scope(&[1, 2]), cache.scope(&[2, 1]));
        assert_ne!(uv, vu);
        assert_eq!(cache.scope(&[1, 2]), uv);
        cache.insert(1, uv, digest(1));
        assert_eq!(cache.get(1, uv), Some(digest(1)));
        assert_eq!(cache.get(1, vu), None);
        cache.insert(scratch, uv, digest(9));
        assert_eq!(cache.get(scratch, uv), None);
        // Four slots hold more keys than that. A lost entry is a miss.
        for scope in 0..64 {
            cache.insert(2, scope, digest(scope.into()));
            assert_eq!(cache.get(2, scope), Some(digest(scope.into())));
        }
        let kept = (0..64).filter(|&s| cache.get(2, s).is_some());
        assert!(kept.count() <= 4);
    }

    #[test]
    fn an_interface_outside_the_input_is_never_kept() {
        let (mut env, boundary) = fixture();
        let scratch = env.store.bvar(9);
        let mut cache = Digests::default();
        cache.set_addressed(7, [0]);
        assert!(!cache.is_addressed(7));
        cache.prepare(&env, &boundary);
        cache.set_addressed(7, [0, scratch]);
        assert!(!cache.is_addressed(7));
        cache.set_addressed(7, [0, 1]);
        assert!(cache.is_addressed(7) && !cache.is_addressed(8));
    }

    #[test]
    fn a_kept_node_digest_belongs_to_its_kind_and_ordered_children() {
        let mut cache = Digests::default();
        // Twice as many keys as slots, so entries also replace each other.
        let count = (2 * NODES / 6) as u64;
        for _ in 0..2 {
            for i in 0..count {
                let (a, b) = (digest(i), digest(i + 1));
                for kind in [Binary::App, Binary::Lam, Binary::Pi] {
                    for (a, b) in [(a, b), (b, a)] {
                        let expected = kind.reference(&a, &b);
                        assert_eq!(kind.digest(&a, &b), expected);
                        assert_eq!(cache.node(kind, a, b), expected);
                        assert_eq!(cache.node(kind, a, b), expected);
                        assert_eq!(cache.node(kind, a, a), kind.reference(&a, &a));
                    }
                }
            }
        }
        assert_eq!(cache.nodes.len(), NODES);
    }

    #[test]
    fn another_export_worker_input_or_rollback_empties_the_cache() {
        let (mut env, boundary) = fixture();
        let mut cache = Digests::default();
        let mut fill = |env: &Env, boundary: &Boundary, reused: bool| {
            cache.prepare(env, boundary);
            assert_eq!(cache.get(1, 0).is_some(), reused);
            assert_eq!(cache.is_addressed(7), reused);
            cache.scope(&[]);
            cache.insert(1, 0, digest(1));
            cache.set_addressed(7, [1, 2]);
        };
        fill(&env, &boundary, false);
        let cp = env.store.checkpoint();
        env.store.bvar(9);
        env.store.rollback(cp);
        fill(&env, &boundary.clone(), true);
        // The addresses may differ although every handle is the same.
        let other = Boundary::default();
        fill(&env, &other, false);
        let (replacement, _) = fixture();
        fill(&replacement, &other, false);
        fill(&env, &other, false);
        // Roll back into the input and give the same handle to another expression.
        let mut empty = Env::default();
        let cp = empty.store.checkpoint();
        for i in 0..3 {
            empty.store.bvar(i);
        }
        empty.store.separate_input_index();
        fill(&empty, &other, false);
        empty.store.rollback(cp);
        empty.store.bvar(5);
        empty.store.bvar(6);
        fill(&empty, &other, false);
    }
}
