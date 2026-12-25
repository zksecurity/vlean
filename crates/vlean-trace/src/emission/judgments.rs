//! Reuse positive providers within a single scope resolution and kernel environment.
use super::*;

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub(super) enum Query {
    Type(E, bool),
    Reduce(E, Reduction),
    Delta(E),
    /// `DefEq(a, b)`, with whether the remembered fact holds in eager mode.
    Equal(E, E, bool),
}

type Key = (Vec<N>, Query);

/// Hash the borrowed scope exactly as the owned key, without allocating
/// a parameter vector on a cache hit.
#[derive(Hash)]
struct Lookup<'a>(&'a [N], Query);

impl indexmap::Equivalent<Key> for Lookup<'_> {
    fn equivalent(&self, key: &Key) -> bool {
        self.1 == key.1 && self.0 == key.0
    }
}

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub(super) struct Judgments {
    providers: indexmap::IndexMap<Key, (E, u64), rustc_hash::FxBuildHasher>,
}

impl Judgments {
    pub(super) fn len(&self) -> usize {
        self.providers.len()
    }

    pub(super) fn rollback(&mut self, len: usize) {
        self.providers.truncate(len);
    }
}

impl Recording {
    pub(crate) fn with_judgments<T>(&mut self, f: impl FnOnce(&mut Self) -> R<T>) -> R<T> {
        let previous = self.judgments.replace(Judgments::default());
        let result = f(self);
        self.judgments = previous;
        result
    }

    pub(super) fn lookup(&self, query: Query) -> Option<(E, u64)> {
        self.judgments
            .as_ref()?
            .providers
            .get(&Lookup(&self.scope, query))
            .copied()
    }

    pub(super) fn remember(&mut self, query: Query, result: E, rank: u64) {
        if let Some(cache) = &mut self.judgments {
            cache
                .providers
                .entry((self.scope.clone(), query))
                .or_insert((result, rank));
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn borrowed_keys_preserve_scope_order_and_the_first_provider() {
        let mut r = Recording::new();
        r.with_judgments(|r| {
            let q = Query::Equal(1, 2, true);
            r.set_scope(vec![2, 1]);
            r.remember(q, 4, 5);
            r.remember(q, 6, 7);
            assert_eq!(r.lookup(q), Some((4, 5)));
            r.set_scope(vec![1, 2]);
            assert_eq!(r.lookup(q), None);
            Ok(())
        })
        .unwrap();
    }

    #[test]
    fn rollback_removes_only_discarded_providers() {
        let mut env = crate::env::Env::default();
        let prop = env.store.sort(0);
        let mut tc = TypeChecker::new(
            &mut env,
            crate::tc::Options {
                unfold_theorems: false,
            },
        );
        let mut recorder = Recording::new();
        recorder
            .with_judgments(|r| {
                let (ty, rank) = r.infer(&mut tc, prop, false)?;
                let kept = r.rules.len();
                let cp = r.checkpoint();
                let inferred = r.infer(&mut tc, prop, true)?;
                assert_eq!(inferred, (ty, rank));
                assert_eq!(r.rules.len(), kept + 1);
                r.rollback(cp);
                assert_eq!(r.infer(&mut tc, prop, false)?, (ty, rank));
                assert_eq!(r.rules.len(), kept);
                assert_eq!(r.infer(&mut tc, prop, true)?, inferred);
                assert_eq!(r.rules.len(), kept + 1);
                Ok(())
            })
            .unwrap();
    }
}
