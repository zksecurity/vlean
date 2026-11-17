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
mod structural;
mod typing;

#[derive(Clone, Debug)]
pub struct RecordedRule {
    pub instance: RuleInstance,
    pub scope: Vec<N>,
    pub source_scope: Option<Vec<N>>,
}
#[derive(Clone, Debug)]
pub struct Recording {
    pub rules: Vec<RecordedRule>,
    /// Row zero is nil; each subsequent row is snoc(prefix, entry).
    pub expression_arrays: Vec<Option<(u64, E)>>,
    pub level_arrays: Vec<Option<(u64, L)>>,
    pub scope: Vec<N>,
    pub fvar_levels: HashMap<E, u64>,
    /// Constant-fact ranks. Absent entries refer to imports at rank zero.
    pub constant_ranks: HashMap<N, u64>,
    equality_depth: usize,
}
impl Recording {
    pub fn new() -> Self {
        Self::default()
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
            let cell = Some((p, x));
            p = match self.expression_arrays.iter().position(|c| *c == cell) {
                Some(i) => i as u64,
                None => {
                    self.expression_arrays.push(cell);
                    (self.expression_arrays.len() - 1) as u64
                }
            };
        }
        p
    }
    pub fn level_array(&mut self, xs: &[L]) -> u64 {
        let mut p = 0;
        for &x in xs {
            let cell = Some((p, x));
            p = match self.level_arrays.iter().position(|c| *c == cell) {
                Some(i) => i as u64,
                None => {
                    self.level_arrays.push(cell);
                    (self.level_arrays.len() - 1) as u64
                }
            };
        }
        p
    }
    pub fn fvb(&self, tc: &TypeChecker<'_>, e: E) -> u64 {
        match tc.env.store.node(e) {
            ExprNode::FVar(i) => self.fvar_levels.get(&e).copied().unwrap_or(i as u64) + 1,
            ExprNode::App(a, b) | ExprNode::Lam(a, b) | ExprNode::Pi(a, b) => {
                self.fvb(tc, a).max(self.fvb(tc, b))
            }
            ExprNode::Let(a, b, c) => self.fvb(tc, a).max(self.fvb(tc, b)).max(self.fvb(tc, c)),
            ExprNode::Proj(_, _, e) => self.fvb(tc, e),
            _ => 0,
        }
    }
    fn fresh(&mut self, tc: &mut TypeChecker<'_>, ty: E, d: u64) -> E {
        let e = tc.env.store.mk_fvar(ty, None);
        self.fvar_levels.insert(e, d);
        e
    }
    fn unsupported<T>(what: &str) -> R<T> {
        Err(KernelError(format!("unsupported certificate step: {what}")))
    }
    /// Restore witness buffers on failed alternatives, including rank/array bookkeeping.
    fn attempt<T>(&mut self, f: impl FnOnce(&mut Self) -> R<T>) -> R<T> {
        let saved = self.clone();
        match f(self) {
            Ok(x) => Ok(x),
            Err(e) => {
                *self = saved;
                Err(e)
            }
        }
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
            equality_depth: 0,
        }
    }
}
