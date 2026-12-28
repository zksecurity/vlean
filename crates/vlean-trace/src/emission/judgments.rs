//! Reuse positive providers within a single scope resolution and kernel environment.
//! Complete reductions also last across consecutive simple admissions, which only add
//! constants that no earlier term mentions.
use super::*;

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub(super) enum Query {
    Type(E, bool),
    Reduce(E, Reduction),
    Delta(E),
    /// `DefEq(a, b)`, with whether the remembered fact holds in eager mode.
    Equal(E, E, bool),
}

impl Query {
    fn is_reduction(self) -> bool {
        matches!(self, Self::Reduce(..) | Self::Delta(_))
    }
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
    /// Keep complete reductions for the next admission. The caller must stop before the
    /// environment changes in any way other than by adding a simple declaration.
    pub(crate) fn keep_reductions(&mut self, keep: bool) {
        assert_eq!(
            self.transaction_depth, 0,
            "kept reductions span transactions"
        );
        if keep {
            self.reductions.get_or_insert_default();
        } else {
            self.reductions = None;
        }
    }

    pub(crate) fn with_judgments<T>(&mut self, f: impl FnOnce(&mut Self) -> R<T>) -> R<T> {
        let previous = self.judgments.replace(Judgments::default());
        let result = f(self);
        self.judgments = previous;
        result
    }

    pub(super) fn lookup(&self, query: Query) -> Option<(E, u64)> {
        let current = self.judgments.as_ref()?;
        let cache = match &self.reductions {
            Some(kept) if query.is_reduction() => kept,
            _ => current,
        };
        cache.providers.get(&Lookup(&self.scope, query)).copied()
    }

    pub(super) fn remember(&mut self, query: Query, result: E, rank: u64) {
        let cache = match &mut self.reductions {
            Some(kept) if query.is_reduction() => Some(kept),
            _ => self.judgments.as_mut(),
        };
        if let Some(cache) = cache {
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
    fn only_reductions_last_until_the_environment_changes() {
        let mut r = Recording::new();
        r.keep_reductions(true);
        let (reduce, delta) = (Query::Reduce(1, Reduction::Whnf), Query::Delta(2));
        let equal = Query::Equal(1, 2, true);
        r.with_judgments(|r| {
            r.remember(reduce, 3, 4);
            r.remember(equal, 2, 5);
            let cp = r.checkpoint();
            r.remember(delta, 6, 7);
            assert_eq!(r.lookup(delta), Some((6, 7)));
            r.rollback(cp);
            assert_eq!(r.lookup(delta), None);
            Ok(())
        })
        .unwrap();
        assert_eq!(r.lookup(reduce), None, "outside an admission");
        r.keep_reductions(true);
        r.with_judgments(|r| {
            assert_eq!(r.lookup(reduce), Some((3, 4)));
            assert_eq!(r.lookup(equal), None);
            r.set_scope(vec![1]);
            assert_eq!(r.lookup(reduce), None);
            r.set_scope(vec![]);
            Ok(())
        })
        .unwrap();
        r.keep_reductions(false);
        r.with_judgments(|r| {
            assert_eq!(r.lookup(reduce), None);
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
