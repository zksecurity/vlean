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

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub(super) struct Judgments {
    providers: HashMap<Key, (E, u64)>,
    inserted: Vec<Key>,
}

impl Judgments {
    pub(super) fn len(&self) -> usize {
        self.inserted.len()
    }

    pub(super) fn rollback(&mut self, len: usize) {
        for key in self.inserted.drain(len..) {
            self.providers.remove(&key);
        }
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
            .get(&(self.scope.clone(), query))
            .copied()
    }

    pub(super) fn remember(&mut self, query: Query, result: E, rank: u64) {
        if let Some(cache) = &mut self.judgments {
            let key = (self.scope.clone(), query);
            if let std::collections::hash_map::Entry::Vacant(entry) = cache.providers.entry(key) {
                cache.inserted.push(entry.key().clone());
                entry.insert((result, rank));
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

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
