//! Nested witness transactions. Checkpoints copy only the parameter scope and
//! buffer/journal lengths; undo work is proportional to mutations after the mark.
use super::*;

#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) enum Undo {
    Memo(MemoKey, Option<u64>),
    MemoArray(MemoKey, Option<Vec<L>>),
    Fvar(E, Option<u64>),
}

pub(crate) struct Checkpoint {
    rules: usize,
    expression_arrays: usize,
    level_arrays: usize,
    undo: usize,
    scope: Vec<N>,
    depth: usize,
}

impl Recording {
    pub(crate) fn checkpoint(&mut self) -> Checkpoint {
        let cp = Checkpoint {
            rules: self.rules.len(),
            expression_arrays: self.expression_arrays.len(),
            level_arrays: self.level_arrays.len(),
            undo: self.undo.len(),
            scope: self.scope.clone(),
            depth: self.transaction_depth,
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
            self.undo.clear();
        }
    }

    pub(crate) fn rollback(&mut self, cp: Checkpoint) {
        assert_eq!(self.transaction_depth, cp.depth + 1, "transaction order");
        while self.undo.len() > cp.undo {
            match self.undo.pop().unwrap() {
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
                        self.fvar_levels.insert(key, value);
                    }
                    None => {
                        self.fvar_levels.remove(&key);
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
        self.rules.truncate(cp.rules);
        self.scope = cp.scope;
        self.transaction_depth -= 1;
    }

    pub(super) fn memo_insert(&mut self, key: MemoKey, value: u64) {
        if self.transaction_depth == 0 {
            self.memo.insert(key, value);
        } else {
            let old = self.memo.insert(key.clone(), value);
            self.undo.push(Undo::Memo(key, old));
        }
    }

    pub(super) fn memo_array_insert(&mut self, key: MemoKey, value: Vec<L>) {
        if self.transaction_depth == 0 {
            self.memo_arrays.insert(key, value);
        } else {
            let old = self.memo_arrays.insert(key.clone(), value);
            self.undo.push(Undo::MemoArray(key, old));
        }
    }

    fn fvar_insert(&mut self, key: E, value: u64) {
        let old = self.fvar_levels.insert(key, value);
        if self.transaction_depth != 0 {
            self.undo.push(Undo::Fvar(key, old));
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

    pub(super) fn fresh(&mut self, tc: &mut TypeChecker<'_>, ty: E, d: u64) -> E {
        let e = tc.env.store.mk_fvar(ty, None);
        self.fvar_insert(e, d);
        e
    }
}
