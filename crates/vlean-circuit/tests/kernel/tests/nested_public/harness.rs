//! Hand-built row sets for the nested public rules. [`Rows`] interns levels, expressions and
//! arrays into canonical stores (one id per structural node, children before parents, store
//! attributes computed as `vlean-refcheck` recomputes them), collects rule rows, and runs the two
//! checkers on the result. Every control is built here.
// Not every test uses every builder.
#![allow(dead_code)]
use std::collections::{BTreeSet, HashMap};

use p3_field::PrimeField32;
use vlean_cert::{ArrayNode, AxiomSet, Expression, ExpressionArray, LevelArray, Store};
use vlean_circuit::air::Bus;
use vlean_circuit::rule::nested_public::contract::{Ty, DECLS};

pub(super) use super::super::premise_controls::reject_exact;
use super::*;

/// A certificate under construction: stores plus rule rows, no boundary.
pub(crate) struct Rows {
    cert: Certificate,
    /// Facts stated by hand: bus and field values in contract order.
    assumed: Vec<(Bus, Vec<u64>)>,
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
            assumed: Vec::new(),
            levels: Interned::of(&s.levels, |l| format!("{:?}", l.node)),
            exprs: Interned::of(&s.expressions, |e| format!("{:?}", e.node)),
            expr_arrays: Interned::of(&s.expression_arrays, |a| format!("{:?}", a.node)),
            level_arrays: Interned::of(&s.level_arrays, |a| format!("{:?}", a.node)),
            cert,
            empty_axioms,
        }
    }

    /// `new`, but with set `0` the opened set `{address}` and the empty set at id `1`: a
    /// certificate whose set `0` is not the empty set the circuit reserves as its set `0`.
    pub(crate) fn with_set_zero(address: [u32; 8]) -> Self {
        let mut rows = Self::new();
        let one = hash::axiom_set(&[hash::from_u32s(address)]).unwrap();
        let sets = &mut rows.cert.stores.axiom_sets;
        sets[0].id = 1;
        sets.insert(
            0,
            AxiomSet {
                id: 0,
                digest: hash::to_u32s(&one),
                addresses: Some(vec![address]),
            },
        );
        rows.empty_axioms = 1;
        rows
    }

    /// The id of the empty axiom set, which every interned term without axioms carries.
    pub(crate) fn empty_axioms(&self) -> u64 {
        self.empty_axioms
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

    pub(super) fn array_node(&mut self, universe: bool, node: ArrayNode) -> u64 {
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

    // Declarations and the rows a nested admission needs besides its own rules.

    /// Add an admitted slot named `name` (dotted, string components) of kind `kind` with `u`
    /// universe parameters, type `ty` and optional value, admitted at `rank`, in the empty axiom
    /// set; return its id. Its address is not stored: the replay and the prover derive it (for a
    /// nested member, from the publication row that publishes it).
    pub(crate) fn admitted_slot(
        &mut self,
        kind: SlotKind,
        name: &str,
        u: u64,
        ty: u64,
        value: Option<u64>,
        rank: u64,
    ) -> u64 {
        let parts: Vec<_> = name
            .split('.')
            .map(|part| hash::NamePart::Str(part.into()))
            .collect();
        let slot = vlean_cert::Slot {
            kind,
            u,
            ty,
            value,
            name: hash::to_u32s(&hash::name_digest(&parts).unwrap()),
            name_components: name
                .split('.')
                .map(|part| vlean_cert::NameComponent::Str(part.into()))
                .collect(),
            ax: self.empty_axioms,
            role: vlean_cert::SlotRole::Admitted { rank },
        };
        let store = &mut self.cert.slots;
        let seq = store.rows.iter().map(|r| r.seq + 1).max().unwrap_or(0);
        store.rows.push(Row {
            seq,
            tag: 0,
            node: slot,
        });
        seq * u64::from(store.providers)
    }

    /// The `admission-span` row of an interval admission of `owner` (the block's former array)
    /// from `first` to `last`.
    pub(crate) fn admission_span(&mut self, owner: u64, first: u64, last: u64) {
        self.row(
            "admission-span",
            &[("owner", owner), ("first", first), ("last", last)],
        );
    }

    /// Add the `bldigest` row of `e` under `block` (the block's constants read by position) and
    /// return its digest.
    pub(crate) fn bldigest(&mut self, block: u64, e: u64) -> vlean_cert::Digest {
        let d = vlean_refcheck::test_support::block_digest(&self.cert, block, e).unwrap();
        let fields = [("e", Field::Integer(e)), ("block", Field::Integer(block))]
            .into_iter()
            .chain([("D", Field::Digest(d))])
            .map(|(key, value)| (key.to_string(), value))
            .collect();
        self.cert.rules.push(RuleInstance {
            rule: "bldigest".into(),
            fields,
            rank: None,
        });
        d
    }

    /// The structural root of a nested block (`hash::block_address`, what the specification
    /// fold computes): `members` lists each member's slot with its constructor slots, in block
    /// order; types are read block-relatively under `block`. Publication rows carry this `root`.
    pub(crate) fn nested_root(
        &self,
        u: u64,
        np: u64,
        block: u64,
        members: &[(u64, &[u64])],
    ) -> vlean_cert::Digest {
        let spec = |slot: u64| {
            let slot = &self.cert.slots.rows[slot as usize].node;
            let ty =
                vlean_refcheck::test_support::block_digest(&self.cert, block, slot.ty).unwrap();
            (hash::from_u32s(slot.name), hash::from_u32s(ty))
        };
        let specs: Vec<_> = members
            .iter()
            .map(|&(ind, ctors)| {
                let (name, ty) = spec(ind);
                hash::IndSpec {
                    name,
                    ty,
                    ctors: ctors.iter().map(|&k| spec(k)).collect(),
                }
            })
            .collect();
        hash::to_u32s(&hash::block_address(u, np, &specs).unwrap())
    }

    /// Add the `inductive-interfaces` row at `admission` (the seal rank): the commitment to the
    /// members the certificate publishes at that rank, which the publication rows must already
    /// be in the certificate to determine. Return it.
    pub(crate) fn interface_claim(&mut self, admission: u64) -> vlean_cert::Digest {
        let d = vlean_refcheck::test_support::interface_root(&self.cert, admission).unwrap();
        let fields = [
            ("admission".to_string(), Field::Integer(admission)),
            ("interfaces".to_string(), Field::Digest(d)),
        ]
        .into_iter()
        .collect();
        self.cert.rules.push(RuleInstance {
            rule: vlean_cert::inductive::interfaces::CLAIM.into(),
            fields,
            rank: None,
        });
        d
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

    // Facts of rules that are not written yet.

    /// State `bus(values…)` by hand: a fact that another family's rules will provide. Values are
    /// the fields in contract order (`contract::DECLS`), digests as eight words. Both checkers
    /// then require it to be looked up and never provided, and nothing else to be missing.
    pub(crate) fn assume(&mut self, bus: Bus, values: &[u64]) {
        let decl = DECLS
            .iter()
            .find(|decl| decl.bus == bus)
            .unwrap_or_else(|| panic!("{bus:?} is not a nested public bus"));
        let width: usize = decl
            .fields
            .iter()
            .map(|(_, ty)| if *ty == Ty::D { 8 } else { 1 })
            .sum();
        assert_eq!(values.len(), width, "{} has {width} words", decl.name);
        if dropped(bus, values) {
            return;
        }
        self.assumed.push((bus, values.to_vec()));
    }

    pub(crate) fn replay(&self) -> Result<vlean_refcheck::CheckedBatch, vlean_refcheck::Error> {
        let assumed: Vec<_> = self
            .assumed
            .iter()
            .map(|(bus, values)| {
                let decl = DECLS.iter().find(|decl| decl.bus == *bus).unwrap();
                (decl.name, values.clone())
            })
            .collect();
        vlean_refcheck::check_assuming(&self.cert, &assumed)
    }

    /// The assumed facts as the `(bus, message)` pairs the traces carry. The prover repacks the
    /// stores before building traces (`vlean_prove::kernel::normalize`): rows sorted by id, the
    /// new id is the position times the provider count plus the provider tag (four expression
    /// providers tagged by arity, one provider elsewhere; axiom sets by id from 1). Store ids are
    /// mapped the same way.
    fn assumed_messages(&self) -> BTreeSet<(u16, Vec<u32>)> {
        fn packed<T>(
            store: &Store<T>,
            tag: impl Fn(&T) -> u64,
            providers: u64,
        ) -> HashMap<u64, u64> {
            let mut rows: Vec<_> = store
                .rows
                .iter()
                .map(|row| (row.id(store.providers).unwrap(), tag(&row.node)))
                .collect();
            rows.sort_unstable();
            rows.into_iter()
                .enumerate()
                .map(|(i, (old, tag))| (old, i as u64 * providers + tag))
                .collect()
        }
        let s = &self.cert.stores;
        let arity = |e: &Expression| match e.node {
            ExprNode::Bvar { .. } => 0,
            ExprNode::Sort { .. } | ExprNode::Nat { .. } | ExprNode::Str { .. } => 1,
            ExprNode::Let { .. } | ExprNode::Proj { .. } => 3,
            _ => 2,
        };
        let maps = [
            (Ty::E, packed(&s.expressions, arity, 4)),
            (Ty::L, packed(&s.levels, |_| 0, 1)),
            (Ty::EA, packed(&s.expression_arrays, |_| 0, 1)),
            (Ty::LA, packed(&s.level_arrays, |_| 0, 1)),
            (Ty::C, packed(&self.cert.slots, |_| 0, 1)),
            // Axiom sets are sorted by id and renumbered from 1 (the circuit keeps 0).
            (Ty::AX, {
                let mut ids: Vec<_> = s.axiom_sets.iter().map(|set| set.id).collect();
                ids.sort_unstable();
                ids.into_iter().zip(1..).collect()
            }),
        ];
        self.assumed
            .iter()
            .map(|(bus, values)| {
                let decl = DECLS.iter().find(|decl| decl.bus == *bus).unwrap();
                let types = decl
                    .fields
                    .iter()
                    .flat_map(|(_, ty)| std::iter::repeat_n(*ty, if *ty == Ty::D { 8 } else { 1 }));
                let words = types
                    .zip(values)
                    .map(|(ty, &v)| {
                        let v = maps
                            .iter()
                            .find(|(kind, _)| *kind == ty)
                            .map_or(v, |(_, map)| map[&v]);
                        u32::try_from(v).unwrap()
                    })
                    .collect();
                (bus.index(), words)
            })
            .collect()
    }

    // Checks.

    /// Replay in `vlean-refcheck`, then check the honest traces: with no assumed fact, the AIR
    /// debugger passes; otherwise every equation holds and the unbalanced messages are exactly
    /// the assumed facts.
    pub(crate) fn accept(&self, m: &Mutations) -> Traces {
        self.replay().unwrap_or_else(|e| panic!("replay: {e}"));
        if self.assumed.is_empty() {
            return m.honest(&self.cert);
        }
        let traces = self.traces(m);
        assert_eq!(m.failing_airs(&traces), BTreeSet::new(), "AIR equations");
        assert_eq!(
            unbalanced_messages(m, &traces),
            self.assumed_messages(),
            "unbalanced messages besides the assumed facts"
        );
        traces
    }

    /// Traces of the rows even when a lookup has no provider, for mutating cells by hand with
    /// [`Rows::cell`] and checking with [`Rows::reject_traces`].
    pub(crate) fn traces(&self, m: &Mutations) -> Traces {
        m.traces(&self.cert)
    }

    /// `vlean-refcheck` refuses the rows with an error containing `reason`, and the circuit
    /// refuses their traces exactly at `expected`: that bus is the only one unbalanced besides
    /// the assumed facts, or that AIR (the group's name for a grouped rule) is the only one with a
    /// failing equation.
    pub(crate) fn reject(&self, m: &Mutations, reason: &str, expected: Expect, label: &str) {
        let error = self.replay().expect_err(label).to_string();
        assert!(error.contains(reason), "{label}: {error}");
        self.reject_traces(m, &self.traces(m), expected, label);
    }

    /// `vlean-refcheck` refuses the rows with an error containing `reason`, and the circuit
    /// refuses them exactly at the AIRs `airs` and the buses `buses` besides the assumed facts:
    /// for a premise that cannot fail without another (a head variable out of a window also
    /// leaves the spine and the read at that position without a provider).
    pub(crate) fn reject_at(
        &self,
        m: &Mutations,
        reason: &str,
        airs: &[&str],
        buses: &[Bus],
        label: &str,
    ) {
        let error = self.replay().expect_err(label).to_string();
        assert!(error.contains(reason), "{label}: {error}");
        let traces = self.traces(m);
        let assumed = self.assumed_messages();
        let extra: BTreeSet<u16> = unbalanced_messages(m, &traces)
            .into_iter()
            .filter(|message| !assumed.contains(message))
            .map(|(bus, _)| bus)
            .collect();
        let airs: BTreeSet<String> = airs.iter().map(|air| air.to_string()).collect();
        assert_eq!(m.failing_airs(&traces), airs, "{label}: AIR equations");
        let buses: BTreeSet<u16> = buses.iter().map(|bus| bus.index()).collect();
        assert_eq!(
            extra, buses,
            "{label}: unbalanced buses besides the assumed facts"
        );
    }

    /// Where the circuit refuses the rows: the failing AIRs and the unbalanced buses besides the
    /// assumed facts (for [`Rows::reject_at`]'s expectations).
    pub(crate) fn refusal(&self, m: &Mutations) -> (BTreeSet<String>, BTreeSet<u16>) {
        let traces = self.traces(m);
        let assumed = self.assumed_messages();
        let extra = unbalanced_messages(m, &traces)
            .into_iter()
            .filter(|message| !assumed.contains(message))
            .map(|(bus, _)| bus)
            .collect();
        (m.failing_airs(&traces), extra)
    }

    /// The circuit refuses `traces` exactly at `expected` (see [`Rows::reject`]).
    pub(crate) fn reject_traces(
        &self,
        m: &Mutations,
        traces: &Traces,
        expected: Expect,
        label: &str,
    ) {
        if self.assumed.is_empty() {
            return reject_traces(m, traces, expected, label);
        }
        let assumed = self.assumed_messages();
        let extra: BTreeSet<u16> = unbalanced_messages(m, traces)
            .into_iter()
            .filter(|message| !assumed.contains(message))
            .map(|(bus, _)| bus)
            .collect();
        let (airs, buses): (BTreeSet<String>, BTreeSet<u16>) = match expected {
            Expect::Bus(bus) => (BTreeSet::new(), [bus.index()].into()),
            Expect::Air(air) => ([air.to_string()].into(), BTreeSet::new()),
        };
        assert_eq!(m.failing_airs(traces), airs, "{label}: AIR equations");
        assert_eq!(
            extra, buses,
            "{label}: unbalanced buses besides the assumed facts"
        );
    }
}

/// Every `(bus, message)` whose lookups and provides do not cancel.
pub(crate) fn unbalanced_messages(m: &Mutations, traces: &Traces) -> BTreeSet<(u16, Vec<u32>)> {
    let mut sums: HashMap<(u16, Vec<u32>), F> = HashMap::new();
    m.each_row(traces, |air, values| {
        for interaction in &m.vk.inner.per_air[air].symbolic_constraints.interactions {
            let count = values[interaction.count];
            if count != F::ZERO {
                let message = interaction
                    .message
                    .iter()
                    .map(|&i| values[i].as_canonical_u32())
                    .collect();
                *sums
                    .entry((interaction.bus_index, message))
                    .or_insert(F::ZERO) += count;
            }
        }
    });
    sums.into_iter()
        .filter(|(_, count)| *count != F::ZERO)
        .map(|(key, _)| key)
        .collect()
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

/// A predicate on hand-stated facts `(bus, values)`.
/// A filter of assumed facts (see [`dropping`]).
pub(crate) type DropFn = Box<dyn Fn(Bus, &[u64]) -> bool>;

std::thread_local! {
    /// The facts [`Rows::assume`] leaves unstated, set by [`dropping`].
    static DROP: std::cell::RefCell<Option<DropFn>> = const { std::cell::RefCell::new(None) };
}

/// Whether [`dropping`] leaves the fact `(bus, values)` unstated: a fixture that keeps its own
/// list of stated facts for the replay consults it too.
pub(crate) fn dropped(bus: Bus, values: &[u64]) -> bool {
    DROP.with(|drop| drop.borrow().as_ref().is_some_and(|drop| drop(bus, values)))
}

/// What `build` makes with every hand-stated fact `(bus, values)` for which `drop` holds left
/// unstated: a rejected control of one premise on rows a builder states as a whole.
pub(crate) fn dropping<T>(
    drop: impl Fn(Bus, &[u64]) -> bool + 'static,
    build: impl FnOnce() -> T,
) -> T {
    DROP.with(|slot| *slot.borrow_mut() = Some(Box::new(drop)));
    let out = build();
    DROP.with(|slot| *slot.borrow_mut() = None);
    out
}
