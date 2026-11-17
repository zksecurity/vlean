//! Catalogue-sized witness recording for the ported kernel.
//!
//! These are declaration-local events, not serialized certificates. Expression and level
//! references are kernel arena handles, array references index the recorder's snoc tables,
//! and slots are export name handles. `scope` gives parameter-name order; `source_scope`
//! overrides the source of LInst/LInstL/LInstA and the declaration type/value in
//! check-const/infer-const/red-delta. Materialization must translate handles
//! (including parameter scopes) before using these rows in a `vlean-cert` certificate.
use crate::{
    expr::{ExprNode, E, N},
    level::{LevelNode, L},
    tc::{KernelError, TypeChecker, R},
};
use std::collections::HashMap;
use vlean_cert::{Field, RuleInstance};
mod equality;
mod levels;
mod rollback;
mod scopes;
mod structural;
mod typing;

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
struct MemoKey {
    relation: &'static str,
    scope: Vec<N>,
    source_scope: Vec<N>,
    args: Vec<u64>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RecordedRule {
    pub instance: RuleInstance,
    pub scope: Vec<N>,
    pub source_scope: Option<Vec<N>>,
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Recording {
    rules: Vec<RecordedRule>,
    /// Row zero is nil; each subsequent row is snoc(prefix, entry).
    expression_arrays: Vec<Option<(u64, E)>>,
    level_arrays: Vec<Option<(u64, L)>>,
    scope: Vec<N>,
    fvar_levels: HashMap<E, u64>,
    /// Constant-fact ranks. Absent entries refer to imports at rank zero.
    constant_ranks: HashMap<N, u64>,
    memo: HashMap<MemoKey, u64>,
    memo_arrays: HashMap<MemoKey, Vec<L>>,
    expression_array_index: HashMap<(u64, E), u64>,
    level_array_index: HashMap<(u64, L), u64>,
    undo: Vec<rollback::Undo>,
    transaction_depth: usize,
}
impl Recording {
    pub fn new() -> Self {
        Self::default()
    }
    /// Read-only witness access keeps append-only buffers and rollback indexes coherent.
    pub fn rules(&self) -> &[RecordedRule] {
        &self.rules
    }
    /// Row zero is nil; subsequent rows are snoc(prefix, entry).
    pub fn expression_arrays(&self) -> &[Option<(u64, E)>] {
        &self.expression_arrays
    }
    pub fn level_arrays(&self) -> &[Option<(u64, L)>] {
        &self.level_arrays
    }
    pub fn scope(&self) -> &[N] {
        &self.scope
    }
    pub fn fvar_levels(&self) -> &HashMap<E, u64> {
        &self.fvar_levels
    }
    pub fn constant_ranks(&self) -> &HashMap<N, u64> {
        &self.constant_ranks
    }

    /// Set the target parameter order for low-level operations. A failed
    /// transaction restores its previous scope; a successful one keeps this scope.
    /// TypeChecker resolves its own scope independently at every recording hook.
    pub fn set_scope(&mut self, scope: Vec<N>) {
        self.scope = scope;
    }

    fn key(&self, relation: &'static str, source_scope: &[N], args: Vec<u64>) -> MemoKey {
        MemoKey {
            relation,
            scope: self.scope.clone(),
            source_scope: source_scope.to_vec(),
            args,
        }
    }
    fn push(
        &mut self,
        name: &str,
        fields: &[(&str, u64)],
        premises: &[(usize, u64)],
        ranked: bool,
    ) -> R<u64> {
        let rank = if ranked {
            Some(
                premises
                    .iter()
                    .map(|(_, r)| *r)
                    .max()
                    .unwrap_or(0)
                    .checked_add(1)
                    .ok_or_else(|| KernelError("emission rank overflow".into()))?,
            )
        } else {
            None
        };
        let mut map = fields
            .iter()
            .map(|(k, v)| (k.to_string(), Field::Integer(*v)))
            .collect::<std::collections::BTreeMap<_, _>>();
        for &(i, r) in premises {
            map.insert(format!("premise_{i}_rank"), Field::Integer(r));
        }
        let instance = RuleInstance {
            rule: name.into(),
            fields: map,
            rank,
        };
        vlean_cert::schema::catalog()
            .validate_rule_shape(&instance)
            .map_err(|e| KernelError(e.to_string()))?;
        self.rules.push(RecordedRule {
            instance,
            scope: self.scope.clone(),
            source_scope: None,
        });
        Ok(rank.unwrap_or(0))
    }
    fn structural(&mut self, name: &str, fields: &[(&str, u64)]) -> R<()> {
        self.push(name, fields, &[], false).map(|_| ())
    }
    pub fn expression_array(&mut self, xs: &[E]) -> u64 {
        let mut p = 0;
        for &x in xs {
            let cell = (p, x);
            p = *self.expression_array_index.entry(cell).or_insert_with(|| {
                let id = self.expression_arrays.len() as u64;
                self.expression_arrays.push(Some(cell));
                id
            });
        }
        p
    }
    pub fn level_array(&mut self, xs: &[L]) -> u64 {
        let mut p = 0;
        for &x in xs {
            let cell = (p, x);
            p = *self.level_array_index.entry(cell).or_insert_with(|| {
                let id = self.level_arrays.len() as u64;
                self.level_arrays.push(Some(cell));
                id
            });
        }
        p
    }
    pub fn fvb(&self, tc: &TypeChecker<'_>, e: E) -> u64 {
        // Memoise within the traversal so DAG sharing is linear without retaining
        // stale attributes if the caller changes a free-variable mapping.
        fn visit(r: &Recording, tc: &TypeChecker<'_>, e: E, memo: &mut HashMap<E, u64>) -> u64 {
            if let Some(&d) = memo.get(&e) {
                return d;
            }
            let d = match tc.env.store.node(e) {
                ExprNode::FVar(i) => r.fvar_levels.get(&e).copied().unwrap_or(i as u64) + 1,
                ExprNode::App(a, b) | ExprNode::Lam(a, b) | ExprNode::Pi(a, b) => {
                    visit(r, tc, a, memo).max(visit(r, tc, b, memo))
                }
                ExprNode::Let(a, b, c) => visit(r, tc, a, memo)
                    .max(visit(r, tc, b, memo))
                    .max(visit(r, tc, c, memo)),
                ExprNode::Proj(_, _, e) => visit(r, tc, e, memo),
                _ => 0,
            };
            memo.insert(e, d);
            d
        }
        visit(self, tc, e, &mut HashMap::new())
    }
    fn unsupported<T>(what: &str) -> R<T> {
        Err(KernelError(format!("unsupported certificate step: {what}")))
    }
    pub fn check(&mut self, tc: &mut TypeChecker<'_>, e: E, scope: &[N]) -> R<(E, u64)> {
        self.attempt(|s| {
            s.scope = scope.to_vec();
            s.infer(tc, e, false)
        })
    }
    fn optional_eq(
        &mut self,
        tc: &mut TypeChecker<'_>,
        a: E,
        b: E,
        index: usize,
        ps: &mut Vec<(usize, u64)>,
    ) -> R<()> {
        if a != b {
            ps.push((index, self.defeq(tc, a, b)?));
        }
        Ok(())
    }
    fn optional_red(
        &mut self,
        from: E,
        to: E,
        rank: Option<u64>,
        index: usize,
        ps: &mut Vec<(usize, u64)>,
    ) -> R<()> {
        if from != to {
            ps.push((
                index,
                rank.ok_or_else(|| KernelError("missing reduction derivation".into()))?,
            ));
        }
        Ok(())
    }
}

impl Default for Recording {
    fn default() -> Self {
        Self {
            rules: Vec::new(),
            expression_arrays: vec![None],
            level_arrays: vec![None],
            scope: Vec::new(),
            fvar_levels: HashMap::new(),
            constant_ranks: HashMap::new(),
            memo: HashMap::new(),
            memo_arrays: HashMap::new(),
            expression_array_index: HashMap::new(),
            level_array_index: HashMap::new(),
            undo: Vec::new(),
            transaction_depth: 0,
        }
    }
}
