//! Nested witness transactions. Checkpoints copy only the parameter scope and
//! buffer/journal lengths; undo work is proportional to mutations after the mark.
use super::*;

#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) enum Undo {
    Memo(MemoKey, Option<u64>),
    MemoArray(MemoKey, Option<Vec<L>>),
    Fvar(E, Option<FreeVariable>),
    ConstantRank(N, Option<u64>),
    Admission(N, Option<AdmittedDeclaration>),
}

pub(crate) struct Checkpoint {
    providers: ([usize; 3], usize, usize),
    openings: usize,
    judgments: usize,
    rules: usize,
    counted: Option<([usize; 7], Option<usize>)>,
    expression_arrays: usize,
    level_arrays: usize,
    undo: usize,
    scope: Vec<N>,
    depth: usize,
    last_admission_rank: u64,
}

impl Recording {
    fn push_undo(&mut self, entry: Undo) {
        self.undo.push(entry);
        #[cfg(feature = "recorder-metrics")]
        super::metrics::pushed(
            self.undo.last().unwrap(),
            self.undo.len(),
            self.undo.capacity(),
        );
    }
    pub(crate) fn checkpoint(&mut self) -> Checkpoint {
        let cp = Checkpoint {
            providers: self.providers.mark(),
            openings: self.opening_witnesses.len(),
            judgments: self.judgments.as_ref().map_or(0, Judgments::len),
            rules: self.rules.len(),
            counted: self.counts.as_ref().map(|c| c.mark()),
            expression_arrays: self.expression_arrays.len(),
            level_arrays: self.level_arrays.len(),
            undo: self.undo.len(),
            scope: self.scope.clone(),
            depth: self.transaction_depth,
            last_admission_rank: self.last_admission_rank,
        };
        self.transaction_depth += 1;
        cp
    }

    pub(crate) fn commit(&mut self, cp: Checkpoint) {
        assert_eq!(self.transaction_depth, cp.depth + 1, "transaction order");
        self.transaction_depth -= 1;
        // A successful child must keep its undo records for a possible parent
        // rollback. Only the outermost commit can release those records.
        if self.transaction_depth == 0 {
            #[cfg(feature = "recorder-metrics")]
            super::metrics::cleared();
            self.undo.clear();
        }
    }

    pub(crate) fn rollback(&mut self, cp: Checkpoint) {
        assert_eq!(self.transaction_depth, cp.depth + 1, "transaction order");
        while self.undo.len() > cp.undo {
            let entry = self.undo.pop().unwrap();
            #[cfg(feature = "recorder-metrics")]
            super::metrics::popped(&entry);
            match entry {
                Undo::Memo(key, old) => match old {
                    Some(value) => {
                        self.memo.insert(key, value);
                    }
                    None => {
                        self.memo.remove(&key);
                    }
                },
                Undo::MemoArray(key, old) => match old {
                    Some(value) => {
                        self.memo_arrays.insert(key, value);
                    }
                    None => {
                        self.memo_arrays.remove(&key);
                    }
                },
                Undo::Fvar(key, old) => match old {
                    Some(value) => {
                        self.free_variables.insert(key, value);
                    }
                    None => {
                        self.free_variables.remove(&key);
                    }
                },
                Undo::ConstantRank(key, old) => match old {
                    Some(value) => {
                        self.constant_ranks.insert(key, value);
                    }
                    None => {
                        self.constant_ranks.remove(&key);
                    }
                },
                Undo::Admission(key, old) => match old {
                    Some(value) => {
                        self.admissions.insert(key, value);
                    }
                    None => {
                        self.admissions.remove(&key);
                    }
                },
            }
        }
        for cell in self.expression_arrays.drain(cp.expression_arrays..) {
            self.expression_array_index.remove(&cell.expect("snoc row"));
        }
        for cell in self.level_arrays.drain(cp.level_arrays..) {
            self.level_array_index.remove(&cell.expect("snoc row"));
        }
        if let Some(cache) = &mut self.judgments {
            cache.rollback(cp.judgments);
        }
        self.providers.rollback(cp.providers);
        self.opening_witnesses.truncate(cp.openings);
        self.rules.truncate(cp.rules);
        if let Some(mark) = cp.counted {
            self.counts.as_mut().unwrap().rollback(mark);
        }
        self.scope = cp.scope;
        self.last_admission_rank = cp.last_admission_rank;
        self.transaction_depth -= 1;
    }

    pub(super) fn memo_insert(&mut self, key: MemoKey, value: u64) {
        if self.transaction_depth == 0 {
            self.memo.insert(key, value);
        } else {
            let old = self.memo.insert(key.clone(), value);
            self.push_undo(Undo::Memo(key, old));
        }
    }

    pub(super) fn memo_array_insert(&mut self, key: MemoKey, value: Vec<L>) {
        if self.transaction_depth == 0 {
            self.memo_arrays.insert(key, value);
        } else {
            let old = self.memo_arrays.insert(key.clone(), value);
            self.push_undo(Undo::MemoArray(key, old));
        }
    }

    /// Register a constant-fact rank without losing rollback of admission metadata.
    /// Imports need no entry: their rank defaults to zero.
    pub(super) fn set_constant_rank(&mut self, name: N, rank: u64) {
        let old = self.constant_ranks.insert(name, rank);
        if self.transaction_depth != 0 {
            self.push_undo(Undo::ConstantRank(name, old));
        }
    }

    pub(super) fn admission_insert(&mut self, name: N, value: AdmittedDeclaration) {
        if self.transaction_depth == 0 {
            self.admissions.insert(name, value);
        } else {
            let old = self.admissions.insert(name, value);
            self.push_undo(Undo::Admission(name, old));
        }
    }

    pub(super) fn fvar_insert(&mut self, key: E, value: FreeVariable) {
        let old = self.free_variables.insert(key, value);
        if self.transaction_depth != 0 {
            self.push_undo(Undo::Fvar(key, old));
        }
    }

    pub(crate) fn attempt<T>(&mut self, f: impl FnOnce(&mut Self) -> R<T>) -> R<T> {
        let cp = self.checkpoint();
        let result = f(self);
        if result.is_ok() {
            self.commit(cp);
        } else {
            self.rollback(cp);
        }
        result
    }

    /// Roll back a failed search branch, but never conceal operational errors.
    pub(super) fn alternative<T>(&mut self, f: impl FnOnce(&mut Self) -> R<T>) -> R<Option<T>> {
        match self.attempt(f) {
            Ok(value) => Ok(Some(value)),
            Err(error) if error.is_not_applicable() => Ok(None),
            Err(error) => Err(error),
        }
    }

    pub(super) fn attempt_bool(&mut self, f: impl FnOnce(&mut Self) -> R<bool>) -> R<bool> {
        let cp = self.checkpoint();
        let result = f(self);
        if matches!(result, Ok(true)) {
            self.commit(cp);
        } else {
            self.rollback(cp);
        }
        result
    }

    /// Public low-level operations are atomic on error. Inside a transaction the
    /// caller owns failure handling; speculative alternatives use `attempt`.
    pub(super) fn atomic<T>(&mut self, f: impl FnOnce(&mut Self) -> R<T>) -> R<T> {
        if self.transaction_depth == 0 {
            self.attempt(f)
        } else {
            f(self)
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn alternatives_propagate_operational_errors_and_allow_search_failure() {
        let mut r = Recording::new();
        r.set_row_limit(Some(0));
        let error = r
            .alternative(|r| r.structural("inst-skip", &[("e", 0), ("s", 0), ("k", 0)]))
            .unwrap_err();
        assert_eq!(
            crate::certificate::recording_failure(&r, &error).0,
            "resource_limit"
        );
        assert!(r.rules().is_empty());
        r.set_row_limit(None);
        let (mut env, _) = crate::env::load(std::io::Cursor::new("")).unwrap();
        let one = env.store.levels.one();
        let param = env.store.levels.param(42);
        let mut tc = checker(&mut env);
        let overflow = r
            .alternative(|r| r.level_leq(&mut tc, one, u64::MAX, 0, 0))
            .unwrap_err();
        assert_eq!(overflow.0, "level offset overflow");
        let scope = r
            .alternative(|r| r.level_leq(&mut tc, param, 0, param, 0))
            .unwrap_err();
        assert_eq!(scope.0, "undeclared universe parameter");
        assert!(!r.row_limit_hit());
        let mut next = false;
        let result = r
            .alternative::<()>(|_| Err(KernelError::not_applicable("no rule")))
            .unwrap();
        if result.is_none() {
            next = true;
            row(&mut r, 0);
        }
        assert!(next);
        assert_eq!(r.rules().len(), 1);
    }

    #[test]
    fn unsupported_alternative_rolls_back_and_next_rule_succeeds() {
        let mut r = Recording::new();
        let before = r.clone();
        let first = r
            .alternative::<u64>(|r| {
                row(r, 1);
                Recording::unsupported("iota or quotient reduction")
            })
            .unwrap();
        assert!(first.is_none());
        assert_eq!(r, before);
        let next = r
            .alternative(|r| r.structural("inst-skip", &[("e", 0), ("s", 0), ("k", 0)]))
            .unwrap();
        assert!(next.is_some());
        assert_eq!(r.rules().len(), 1);
        let error = Recording::unsupported::<()>("typing projections or literals").unwrap_err();
        assert_eq!(
            error.to_string(),
            "unsupported certificate step: typing projections or literals"
        );
        assert!(error.is_not_applicable());
    }

    fn row(r: &mut Recording, e: u64) {
        r.structural("inst-skip", &[("e", e), ("s", 0), ("k", 0)])
            .unwrap();
    }
    fn fail<T>() -> R<T> {
        Err(KernelError::operational("discard this branch".into()))
    }
    fn checker(env: &mut crate::env::Env) -> TypeChecker<'_> {
        TypeChecker::new(
            env,
            crate::tc::Options {
                unfold_theorems: false,
            },
        )
    }

    #[test]
    fn successful_child_is_undone_when_parent_fails() {
        let (mut env, _) = crate::env::load(std::io::Cursor::new("")).unwrap();
        let ty = env.store.sort(0);
        let mut tc = checker(&mut env);
        let mut r = Recording::new();
        r.scope = vec![10, 20];
        row(&mut r, ty as u64);
        r.expression_array(&[ty]);
        r.level_array(&[0]);
        let key = r.key("test", &[], vec![1]);
        r.memo_insert(key.clone(), 7);
        r.memo_array_insert(key.clone(), vec![0]);
        let fv = r.fresh(&mut tc, ty, 0).unwrap();
        r.set_constant_rank(99, 4);
        let before = r.clone();
        let result: R<()> = r.attempt(|r| {
            r.scope = vec![30];
            row(r, 2);
            r.expression_array(&[ty, fv]);
            r.level_array(&[0, 0]);
            r.memo_insert(key.clone(), 8);
            r.memo_array_insert(key.clone(), vec![0, 0]);
            r.fvar_insert(fv, FreeVariable { level: 1, ty });
            r.set_constant_rank(99, 5);
            r.attempt(|r| {
                row(r, 3);
                r.expression_array(&[fv, ty]);
                r.level_array(&[0, 0, 0]);
                r.memo_insert(key.clone(), 9);
                r.memo_array_insert(key.clone(), vec![0, 0, 0]);
                r.fvar_insert(fv, FreeVariable { level: 2, ty });
                r.set_constant_rank(99, 6);
                r.set_constant_rank(100, 7);
                r.fresh(&mut tc, ty, 3)?;
                let new = r.key("new", &[], vec![2]);
                r.memo_insert(new.clone(), 99);
                r.memo_array_insert(new, vec![0]);
                Ok(())
            })?;
            assert!(!r.undo.is_empty());
            fail()
        });
        assert!(result.is_err());
        assert_eq!(r, before);
        assert_eq!(r.transaction_depth, 0);
        assert!(r.undo.is_empty());
    }

    #[test]
    fn failed_child_preserves_parent_and_removed_array_ids_can_be_reused() {
        let mut r = Recording::new();
        row(&mut r, 0);
        r.attempt(|r| {
            r.scope = vec![10];
            row(r, 1);
            r.expression_array(&[1]);
            r.level_array(&[1]);
            let key = r.key("parent", &[], vec![]);
            r.memo_insert(key, 42);
            let before = r.clone();
            let discarded_e = r.expression_arrays.len() as u64;
            let discarded_l = r.level_arrays.len() as u64;
            let failed: R<()> = r.attempt(|r| {
                r.scope = vec![20];
                row(r, 2);
                assert_eq!(r.expression_array(&[1, 2]), discarded_e);
                assert_eq!(r.level_array(&[1, 2]), discarded_l);
                let key = r.key("child", &[], vec![]);
                r.memo_insert(key, 9);
                fail()
            });
            assert!(failed.is_err());
            assert_eq!(*r, before);
            assert_eq!(r.expression_array(&[1, 3]), discarded_e);
            assert_eq!(r.level_array(&[1, 3]), discarded_l);
            let id = r.expression_array(&[1, 2]);
            assert_ne!(id, discarded_e);
            assert_eq!(r.expression_arrays[id as usize], Some((1, 2)));
            let id = r.level_array(&[1, 2]);
            assert_ne!(id, discarded_l);
            assert_eq!(r.level_arrays[id as usize], Some((1, 2)));
            row(r, 3);
            Ok(())
        })
        .unwrap();
        assert_eq!(r.rules.len(), 3);
        assert_eq!(r.scope, vec![10]);
        assert!(r.undo.is_empty());
        assert_eq!(r.transaction_depth, 0);
        let before = r.clone();
        let result: R<()> = r.attempt(|r| {
            row(r, 4);
            fail()
        });
        assert!(result.is_err());
        assert_eq!(r, before);
    }

    #[test]
    fn empty_failed_attempts_keep_existing_witness_allocations() {
        let mut r = Recording::new();
        for i in 0..1024 {
            row(&mut r, i);
        }
        let buffer = r.rules.as_ptr();
        let name = r.rules[0].instance.rule.as_ptr();
        for _ in 0..1024 {
            let result: R<()> = r.attempt(|_| fail());
            assert!(result.is_err());
            assert_eq!(r.rules.as_ptr(), buffer);
            assert_eq!(r.rules[0].instance.rule.as_ptr(), name);
            assert_eq!(r.rules.len(), 1024);
            assert!(r.undo.is_empty());
        }
    }
}
