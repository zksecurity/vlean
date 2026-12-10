//! Hand-built row sets for the nested public rules. [`Rows`] interns levels, expressions and
//! arrays into canonical stores (one id per structural node, children before parents, store
//! attributes computed as `vlean-refcheck` recomputes them), collects rule rows, and runs the two
//! checkers on the result. Until the recorder produces these rows, every control is built here.
// The families use the builders as their rules arrive.
#![allow(dead_code)]
use std::collections::HashMap;

use vlean_cert::{ArrayNode, AxiomSet, Expression, ExpressionArray, LevelArray, Store};

pub(super) use super::super::premise_controls::reject_exact;
use super::*;

/// A certificate under construction: stores plus rule rows, no boundary.
pub(crate) struct Rows {
    cert: Certificate,
    empty_axioms: u64,
    levels: Interned,
    exprs: Interned,
    expr_arrays: Interned,
    level_arrays: Interned,
}

/// The index of one store: node (by its `Debug` text) to id, id to row.
#[derive(Default)]
struct Interned {
    ids: HashMap<String, u64>,
    rows: HashMap<u64, usize>,
}

impl Interned {
    fn of<T: std::fmt::Debug>(store: &Store<T>, node: impl Fn(&T) -> String) -> Self {
        let mut index = Self::default();
        for (i, row) in store.rows.iter().enumerate() {
            let id = row.id(store.providers).unwrap();
            index.ids.entry(node(&row.node)).or_insert(id);
            index.rows.insert(id, i);
        }
        index
    }

    fn get<'a, T>(&self, store: &'a Store<T>, id: u64) -> &'a T {
        &store.rows[*self.rows.get(&id).unwrap_or_else(|| panic!("no row {id}"))].node
    }

    /// Append `row` to `store` with an id above every id in it, so that children precede
    /// parents.
    fn push<T>(&mut self, store: &mut Store<T>, key: String, node: T) -> u64 {
        let seq = store.rows.iter().map(|r| r.seq + 1).max().unwrap_or(0);
        let id = seq * u64::from(store.providers);
        self.rows.insert(id, store.rows.len());
        store.rows.push(Row { seq, tag: 0, node });
        self.ids.insert(key, id);
        id
    }
}

fn store<T>() -> Store<T> {
    Store {
        providers: 1,
        rows: Vec::new(),
    }
}

impl Rows {
    /// Empty stores with the opened empty axiom set at id 0, no slots and no rows.
    pub(crate) fn new() -> Self {
        let empty = hash::to_u32s(&hash::axiom_set(&[]).unwrap());
        Self::from_certificate(Certificate {
            stores: vlean_cert::Stores {
                expressions: store(),
                levels: store(),
                expression_arrays: store(),
                level_arrays: store(),
                axiom_sets: vec![AxiomSet {
                    id: 0,
                    digest: empty,
                    addresses: Some(Vec::new()),
                }],
            },
            slots: store(),
            imports: Vec::new(),
            exports: Vec::new(),
            rules: Vec::new(),
            boundary: None,
        })
    }

    /// Extend an emitted certificate, for rows that need its slots (constants, inductive data)
    /// or its ranked facts. Its nodes are reused when a term is interned again.
    pub(crate) fn from_certificate(cert: Certificate) -> Self {
        let empty = hash::to_u32s(&hash::axiom_set(&[]).unwrap());
        let empty_axioms = cert
            .stores
            .axiom_sets
            .iter()
            .find(|set| set.digest == empty)
            .expect("an empty axiom set")
            .id;
        let s = &cert.stores;
        Self {
            levels: Interned::of(&s.levels, |l| format!("{:?}", l.node)),
            exprs: Interned::of(&s.expressions, |e| format!("{:?}", e.node)),
            expr_arrays: Interned::of(&s.expression_arrays, |a| format!("{:?}", a.node)),
            level_arrays: Interned::of(&s.level_arrays, |a| format!("{:?}", a.node)),
            cert,
            empty_axioms,
        }
    }

    pub(crate) fn certificate(&self) -> &Certificate {
        &self.cert
    }

    pub(crate) fn certificate_mut(&mut self) -> &mut Certificate {
        &mut self.cert
    }

    // Levels.

    fn level_node(&mut self, node: LevelNode) -> u64 {
        let key = format!("{node:?}");
        if let Some(&id) = self.levels.ids.get(&key) {
            return id;
        }
        let lpb = |rows: &Self, id: u64| rows.level(id).lpb;
        let lpb = match node {
            LevelNode::Zero => 0,
            LevelNode::Param { index } => index + 1,
            LevelNode::Succ { level } => lpb(self, level),
            LevelNode::Max { left, right } | LevelNode::Imax { left, right } => {
                lpb(self, left).max(lpb(self, right))
            }
        };
        self.levels
            .push(&mut self.cert.stores.levels, key, Level { node, lpb })
    }

    fn level(&self, id: u64) -> &Level {
        self.levels.get(&self.cert.stores.levels, id)
    }

    pub(crate) fn zero(&mut self) -> u64 {
        self.level_node(LevelNode::Zero)
    }
    pub(crate) fn param(&mut self, index: u64) -> u64 {
        self.level_node(LevelNode::Param { index })
    }
    pub(crate) fn succ(&mut self, level: u64) -> u64 {
        self.level_node(LevelNode::Succ { level })
    }
    pub(crate) fn max(&mut self, left: u64, right: u64) -> u64 {
        self.level_node(LevelNode::Max { left, right })
    }
    pub(crate) fn imax(&mut self, left: u64, right: u64) -> u64 {
        self.level_node(LevelNode::Imax { left, right })
    }

    // Expressions.

    /// The stored node of expression `id`.
    pub(crate) fn expr(&self, id: u64) -> &Expression {
        self.exprs.get(&self.cert.stores.expressions, id)
    }

    /// Intern `node`, computing `lbr`, `fvb`, `lpb` and the axiom set as `vlean-refcheck` does.
    /// Axiom sets are not merged: every constant below one node must share its slot's set.
    pub(crate) fn node(&mut self, node: ExprNode) -> u64 {
        let key = format!("{node:?}");
        if let Some(&id) = self.exprs.ids.get(&key) {
            return id;
        }
        let mut bounds = (0, 0, 0);
        let mut axioms = Vec::new();
        let mut child = |rows: &Self, id: u64, binder: bool| {
            let child = rows.expr(id);
            bounds.0 = bounds.0.max(child.lbr.saturating_sub(u64::from(binder)));
            bounds.1 = bounds.1.max(child.fvb);
            bounds.2 = bounds.2.max(child.lpb);
            axioms.push(child.ax);
        };
        match node {
            ExprNode::Bvar { index } => bounds.0 = index + 1,
            ExprNode::Fvar { level, ty } => {
                let carried = self.expr(ty);
                assert!(
                    carried.lbr == 0 && carried.fvb <= level,
                    "fvar type out of scope"
                );
                child(self, ty, false);
                bounds.1 = level + 1;
            }
            ExprNode::Sort { level } => bounds.2 = self.level(level).lpb,
            ExprNode::Const { slot, levels } => {
                bounds.2 = self.level_array(levels).lpb;
                axioms.push(self.cert.slots.rows[slot as usize].node.ax);
            }
            ExprNode::App { function, argument } => {
                child(self, function, false);
                child(self, argument, false);
            }
            ExprNode::Lam { domain, body } | ExprNode::Pi { domain, body } => {
                child(self, domain, false);
                child(self, body, true);
            }
            ExprNode::Let { ty, value, body } => {
                child(self, ty, false);
                child(self, value, false);
                child(self, body, true);
            }
            ExprNode::Proj { target, .. } => child(self, target, false),
            ExprNode::Nat { .. } | ExprNode::Str { .. } => (),
        }
        axioms.retain(|&ax| ax != self.empty_axioms);
        axioms.dedup();
        assert!(
            axioms.len() <= 1,
            "the harness does not merge axiom sets: {axioms:?}"
        );
        let (lbr, fvb, lpb) = bounds;
        let ax = axioms.first().copied().unwrap_or(self.empty_axioms);
        self.exprs.push(
            &mut self.cert.stores.expressions,
            key,
            Expression {
                node,
                lbr,
                fvb,
                lpb,
                ax,
            },
        )
    }

    pub(crate) fn bvar(&mut self, index: u64) -> u64 {
        self.node(ExprNode::Bvar { index })
    }
    pub(crate) fn fvar(&mut self, level: u64, ty: u64) -> u64 {
        self.node(ExprNode::Fvar { level, ty })
    }
    pub(crate) fn sort(&mut self, level: u64) -> u64 {
        self.node(ExprNode::Sort { level })
    }
    /// `Sort 0`, the usual closed annotation of a test local.
    pub(crate) fn sort_zero(&mut self) -> u64 {
        let zero = self.zero();
        self.sort(zero)
    }
    pub(crate) fn cnst(&mut self, slot: u64, levels: u64) -> u64 {
        self.node(ExprNode::Const { slot, levels })
    }
    pub(crate) fn app(&mut self, function: u64, argument: u64) -> u64 {
        self.node(ExprNode::App { function, argument })
    }
    /// `f a_0 … a_{n-1}`.
    pub(crate) fn apps(&mut self, function: u64, args: &[u64]) -> u64 {
        args.iter().fold(function, |f, &a| self.app(f, a))
    }
    pub(crate) fn lam(&mut self, domain: u64, body: u64) -> u64 {
        self.node(ExprNode::Lam { domain, body })
    }
    pub(crate) fn pi(&mut self, domain: u64, body: u64) -> u64 {
        self.node(ExprNode::Pi { domain, body })
    }
    pub(crate) fn let_(&mut self, ty: u64, value: u64, body: u64) -> u64 {
        self.node(ExprNode::Let { ty, value, body })
    }
    pub(crate) fn proj(&mut self, structure: u64, index: u64, target: u64) -> u64 {
        self.node(ExprNode::Proj {
            structure,
            index,
            target,
        })
    }
    /// A natural literal below `2^NAT_BASE_BITS`.
    pub(crate) fn nat(&mut self, value: u32) -> u64 {
        assert!(value < 1 << hash::NAT_BASE_BITS);
        let digits = if value == 0 { vec![] } else { vec![value] };
        self.node(ExprNode::Nat { digits })
    }

    // Arrays: the id of an array is the id of its last snoc cell.

    fn expr_array(&self, id: u64) -> &ExpressionArray {
        self.expr_arrays
            .get(&self.cert.stores.expression_arrays, id)
    }

    fn level_array(&self, id: u64) -> &LevelArray {
        self.level_arrays.get(&self.cert.stores.level_arrays, id)
    }

    /// The expression array `[entries…]`.
    pub(crate) fn exprs(&mut self, entries: &[u64]) -> u64 {
        let mut array = self.array_node(false, ArrayNode::Nil);
        for &entry in entries {
            array = self.array_node(
                false,
                ArrayNode::Snoc {
                    prefix: array,
                    entry,
                },
            );
        }
        array
    }

    /// The level array `[entries…]`.
    pub(crate) fn levels(&mut self, entries: &[u64]) -> u64 {
        let mut array = self.array_node(true, ArrayNode::Nil);
        for &entry in entries {
            array = self.array_node(
                true,
                ArrayNode::Snoc {
                    prefix: array,
                    entry,
                },
            );
        }
        array
    }

    fn array_node(&mut self, universe: bool, node: ArrayNode) -> u64 {
        let key = format!("{node:?}");
        if universe {
            if let Some(&id) = self.level_arrays.ids.get(&key) {
                return id;
            }
            let (len, lpb) = match node {
                ArrayNode::Nil => (0, 0),
                ArrayNode::Snoc { prefix, entry } => {
                    let prefix = self.level_array(prefix);
                    (prefix.len + 1, prefix.lpb.max(self.level(entry).lpb))
                }
            };
            self.level_arrays.push(
                &mut self.cert.stores.level_arrays,
                key,
                LevelArray { node, len, lpb },
            )
        } else {
            if let Some(&id) = self.expr_arrays.ids.get(&key) {
                return id;
            }
            let (len, lbr, fvb) = match node {
                ArrayNode::Nil => (0, 0, 0),
                ArrayNode::Snoc { prefix, entry } => {
                    let prefix = self.expr_array(prefix);
                    let entry = self.expr(entry);
                    (
                        prefix.len + 1,
                        prefix.lbr.max(entry.lbr),
                        prefix.fvb.max(entry.fvb),
                    )
                }
            };
            self.expr_arrays.push(
                &mut self.cert.stores.expression_arrays,
                key,
                ExpressionArray {
                    node,
                    len,
                    lbr,
                    fvb,
                },
            )
        }
    }

    // Rule rows.

    /// Add an unranked row. Every field is an integer: a store id or a natural.
    pub(crate) fn row(&mut self, rule: &str, fields: &[(&str, u64)]) -> &mut RuleInstance {
        self.push(rule, fields, None)
    }

    /// Add a ranked row; `fields` includes its `premise_<i>_rank` columns.
    pub(crate) fn ranked(
        &mut self,
        rule: &str,
        rank: u64,
        fields: &[(&str, u64)],
    ) -> &mut RuleInstance {
        self.push(rule, fields, Some(rank))
    }

    fn push(&mut self, rule: &str, fields: &[(&str, u64)], rank: Option<u64>) -> &mut RuleInstance {
        self.cert.rules.push(RuleInstance {
            rule: rule.into(),
            fields: fields
                .iter()
                .map(|&(k, v)| (k.into(), Field::Integer(v)))
                .collect(),
            rank,
        });
        self.cert.rules.last_mut().unwrap()
    }

    /// The `nth` row of `rule`, in insertion order.
    pub(crate) fn nth(&mut self, rule: &str, nth: usize) -> &mut RuleInstance {
        self.cert
            .rules
            .iter_mut()
            .filter(|r| r.rule == rule)
            .nth(nth)
            .unwrap_or_else(|| panic!("no row {nth} of {rule}"))
    }

    /// Set one field of the `nth` row of `rule`.
    pub(crate) fn set(&mut self, rule: &str, nth: usize, field: &str, value: u64) {
        let row = self.nth(rule, nth);
        assert!(
            row.fields.contains_key(field),
            "{rule} has no field {field}"
        );
        row.fields.insert(field.into(), Field::Integer(value));
    }

    /// Remove the `nth` row of `rule`.
    pub(crate) fn remove(&mut self, rule: &str, nth: usize) -> RuleInstance {
        let index = self
            .cert
            .rules
            .iter()
            .enumerate()
            .filter(|(_, r)| r.rule == rule)
            .nth(nth)
            .unwrap_or_else(|| panic!("no row {nth} of {rule}"))
            .0;
        self.cert.rules.remove(index)
    }

    // Checks.

    /// Replay in `vlean-refcheck`, then run the AIR debugger on the honest traces.
    pub(crate) fn accept(&self, m: &Mutations) -> Traces {
        vlean_refcheck::check(&self.cert).unwrap_or_else(|e| panic!("replay: {e}"));
        m.honest(&self.cert)
    }

    /// Traces of the rows even when a lookup has no provider, for mutating cells by hand with
    /// [`Rows::cell`] and checking with [`reject_traces`].
    pub(crate) fn traces(&self, m: &Mutations) -> Traces {
        m.traces(&self.cert)
    }

    /// `vlean-refcheck` refuses the rows with an error containing `reason`, and the AIR
    /// debugger refuses their traces exactly at `expected`: that bus is the only unbalanced one,
    /// or that AIR (the group's name for a grouped rule) is the only one with a failing equation.
    pub(crate) fn reject(&self, m: &Mutations, reason: &str, expected: Expect, label: &str) {
        let error = vlean_refcheck::check(&self.cert)
            .expect_err(label)
            .to_string();
        assert!(error.contains(reason), "{label}: {error}");
        reject_traces(m, &self.traces(m), expected, label);
    }
}

/// The AIR debugger refuses `traces` exactly at `expected` (see [`Rows::reject`]).
pub(crate) fn reject_traces(m: &Mutations, traces: &Traces, expected: Expect, label: &str) {
    match expected {
        Expect::Bus(bus) => reject_exact(m, traces, &[], &[bus], label),
        Expect::Air(air) => reject_exact(m, traces, &[air], &[], label),
    }
}

/// The AIR, grouped or not, that implements `rule`: what [`Expect::Air`] names.
pub(crate) fn air_of(m: &Mutations, rule: &str) -> &'static str {
    let (air, _) = m.circuit.locate(rule).unwrap();
    m.circuit.air_name(air).unwrap().to_string().leak()
}

/// The cell of input `column` in the `nth` row of `rule` in `traces`.
pub(crate) fn cell<'a>(
    m: &Mutations,
    traces: &'a mut Traces,
    rule: &str,
    nth: usize,
    column: &str,
) -> &'a mut F {
    let (air, rows) = rule_rows(&m.circuit, traces, rule);
    let column = witness_column(&m.circuit, rule, column);
    let matrix = &mut traces[air].as_mut().unwrap().matrix;
    let width = matrix.width;
    &mut matrix.values[rows[nth] * width + column]
}
