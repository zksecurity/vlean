//! The arm's inputs other than the witness: the block as a `PublicBlock`, and the part of the
//! preceding history the block reaches, as the history's values (`History`), its context
//! (`before`) and the source view (`Sources`).
//!
//! The history is the recorder's environment before the block, every constant of it admitted as
//! the Lean history admits it (`fv/Spec/TermAdmission/Admitted.lean`): a definition, theorem,
//! axiom or opaque constant by `publishPoint`, a quotient constant by `publishQuotient`, an
//! inductive block by `Families.published` (a family block) or `PublicBlock.published` (an earlier
//! nested block). Only the constants the block reaches are listed: those its terms mention, and
//! transitively those mentioned by their types, definition bodies and blocks. The rule reads the
//! context only at those slots; the arm's `names` premise compares the block's names with every
//! earlier name, which the environment keeps distinct.

use std::collections::{BTreeMap, BTreeSet, HashMap};

use vlean_conleche::arm::History;
use vlean_conleche::block::{
    Block, Constant, Constructor, Member, Position, PublicBlock, RecursorRecord, ReservedRole,
    RuleRecord, SourceGroup,
};
use vlean_conleche::context::{self, Context, Provider, QuotPin, SlotKind, StringPin};
use vlean_conleche::layout::{SourceEntry, Sources};
use vlean_conleche::vlean::{self, Expr as VExpr};
use vlean_export::NameNode;

use super::term::{decl_name, slot, Scope, Unencodable, T};
use crate::env::{ConstInfo, ConstKind, Env, QuotKind};
use crate::expr::{ExprNode, E, N};

fn fail<X>(m: impl Into<String>) -> T<X> {
    Err(Unencodable(m.into()))
}

/// The constants of one inductive block, recursors in the public order: each member's `rec`,
/// then the auxiliary `rec_1`, `rec_2`, … of a nested block.
#[derive(Clone, Debug)]
pub struct Members {
    pub types: Vec<ConstInfo>,
    pub ctors: Vec<ConstInfo>,
    pub recs: Vec<ConstInfo>,
}

/// String-component children of each name, to find a block's recursors.
pub struct Names(HashMap<(N, String), N>);

impl Names {
    pub fn new(env: &Env) -> Names {
        let mut m = HashMap::new();
        for (i, n) in env.names.iter().enumerate() {
            if let NameNode::Str(p, s) = n {
                m.insert((*p, s.clone()), i as N);
            }
        }
        Names(m)
    }

    fn child(&self, p: N, s: &str) -> Option<N> {
        self.0.get(&(p, s.to_string())).copied()
    }
}

impl Members {
    /// Orders the exported recursors of a block whose formers are `types`.
    pub fn new(
        names: &Names,
        types: Vec<ConstInfo>,
        ctors: Vec<ConstInfo>,
        recs: Vec<ConstInfo>,
    ) -> T<Members> {
        let find = |n: Option<N>| n.and_then(|n| recs.iter().find(|r| r.name == n).cloned());
        let mut ordered = vec![];
        for t in &types {
            match find(names.child(t.name, "rec")) {
                Some(r) => ordered.push(r),
                None => return fail("a member's recursor is missing"),
            }
        }
        let mut i = 1;
        while ordered.len() < recs.len() {
            match find(names.child(types[0].name, &format!("rec_{i}"))) {
                Some(r) => ordered.push(r),
                None => return fail("an auxiliary recursor is missing"),
            }
            i += 1;
        }
        Ok(Members {
            types,
            ctors,
            recs: ordered,
        })
    }

    /// The block of `env` that the inductive type `ind` belongs to.
    pub fn of_env(env: &Env, names: &Names, ind: N) -> T<Members> {
        let Some(ConstKind::Induct { all, .. }) = env.get(ind).map(|c| &c.kind) else {
            return fail("not an inductive type");
        };
        let get = |n: N| env.get(n).cloned();
        let types = all.iter().map(|&n| get(n)).collect::<Option<Vec<_>>>();
        let Some(types) = types else {
            return fail("a block member is missing");
        };
        let mut ctors = vec![];
        for t in &types {
            if let ConstKind::Induct { ctors: cs, .. } = &t.kind {
                for &c in cs {
                    ctors.push(get(c).ok_or_else(|| Unencodable("missing constructor".into()))?);
                }
            }
        }
        let mut recs = vec![];
        for t in &types {
            if let Some(r) = names.child(t.name, "rec").and_then(get) {
                recs.push(r);
            }
        }
        let mut i = 1;
        while let Some(r) = names
            .child(types[0].name, &format!("rec_{i}"))
            .and_then(get)
        {
            recs.push(r);
            i += 1;
        }
        Members::new(names, types, ctors, recs)
    }

    pub fn nested(&self) -> bool {
        self.types
            .iter()
            .any(|t| matches!(t.kind, ConstKind::Induct { num_nested, .. } if num_nested > 0))
    }

    pub fn all(&self) -> impl Iterator<Item = &ConstInfo> {
        self.types.iter().chain(&self.ctors).chain(&self.recs)
    }

    fn constant(&self, env: &Env, c: &ConstInfo, scope: &mut Scope) -> T<Constant> {
        Ok(Constant {
            index: slot(c.name),
            name: decl_name(env, c.name)?,
            ty: scope.owned(c.ty)?,
        })
    }

    /// The block as the rule states it: the original block and the auxiliary recursors.
    pub fn public(&self, env: &Env, mentions: &mut BTreeSet<N>) -> T<PublicBlock> {
        let t0 = &self.types[0];
        let ConstKind::Induct {
            num_params, is_rec, ..
        } = t0.kind
        else {
            return fail("not an inductive type");
        };
        let nu = t0.lparams.len();
        let rec_params = &self.recs[0].lparams;
        let large = rec_params.len() > nu;
        let mut bs = Scope::new(env, &t0.lparams);
        let mut rs = Scope::new(env, rec_params);
        let rule_records = |r: &ConstInfo, rs: &mut Scope| -> T<Vec<RuleRecord>> {
            let ConstKind::Rec { rules, .. } = &r.kind else {
                return fail("not a recursor");
            };
            rules
                .iter()
                .map(|x| {
                    Ok(RuleRecord {
                        ctor: slot(x.ctor),
                        num_fields: u64::from(x.nfields),
                        rhs: rs.owned(x.rhs)?,
                    })
                })
                .collect()
        };
        let mut members = vec![];
        for (i, t) in self.types.iter().enumerate() {
            let ConstKind::Induct {
                num_indices,
                ctors: cs,
                ..
            } = &t.kind
            else {
                return fail("not an inductive type");
            };
            let rec = &self.recs[i];
            if rec.lparams != *rec_params || t.lparams != t0.lparams {
                return fail("the block's universe parameters differ between members");
            }
            let ConstKind::Rec { k, .. } = rec.kind else {
                return fail("not a recursor");
            };
            let rules = rule_records(rec, &mut rs)?;
            let mut ctors = vec![];
            for &cn in cs {
                let Some(c) = self.ctors.iter().find(|c| c.name == cn) else {
                    return fail("missing constructor");
                };
                let ConstKind::Ctor { num_fields, .. } = c.kind else {
                    return fail("not a constructor");
                };
                let Some(rule) = rules.iter().find(|r| r.ctor == slot(cn)) else {
                    return fail("a constructor has no recursor rule");
                };
                ctors.push(Constructor {
                    constant: self.constant(env, c, &mut bs)?,
                    num_fields: u64::from(num_fields),
                    rhs: rule.rhs.clone(),
                });
            }
            members.push(Member {
                former: self.constant(env, t, &mut bs)?,
                num_indices: u64::from(*num_indices),
                ctors,
                recursor: self.constant(env, rec, &mut rs)?,
                is_k: k,
            });
        }
        let mut auxiliary = vec![];
        for r in &self.recs[self.types.len()..] {
            let ConstKind::Rec { num_indices, .. } = r.kind else {
                return fail("not a recursor");
            };
            if r.lparams != *rec_params {
                return fail("an auxiliary recursor's universe parameters differ");
            }
            auxiliary.push(RecursorRecord {
                constant: self.constant(env, r, &mut rs)?,
                num_indices: u64::from(num_indices),
                rules: rule_records(r, &mut rs)?,
            });
        }
        mentions.extend(bs.mentions);
        mentions.extend(rs.mentions);
        Ok(PublicBlock {
            original: Block {
                num_universes: nu as u64,
                num_params: u64::from(num_params),
                members,
                recursive: is_rec,
                large,
            },
            auxiliary,
        })
    }
}

/// An earlier declaration the block reaches.
enum Earlier {
    Point(N),
    Family(Block),
    Nested(PublicBlock),
}

const PRIMITIVES: [&str; 14] = [
    "Nat.add",
    "Nat.sub",
    "Nat.mul",
    "Nat.div",
    "Nat.mod",
    "Nat.gcd",
    "Nat.pow",
    "Nat.beq",
    "Nat.ble",
    "Nat.land",
    "Nat.lor",
    "Nat.xor",
    "Nat.shiftLeft",
    "Nat.shiftRight",
];

const PROTECTED: [&str; 19] = [
    "Nat",
    "Nat.zero",
    "Nat.succ",
    "Bool.true",
    "Bool.false",
    "String",
    "String.ofList",
    "Char",
    "Char.ofNat",
    "List.nil",
    "List.cons",
    "Eq",
    "eagerReduce",
    "optParam",
    "autoParam",
    "outParam",
    "semiOutParam",
    "Quot",
    "Quot.sound",
];

/// The inputs of `check_relaxed` other than the witness and the derivations.
pub struct Inputs {
    pub h: History,
    pub before: Context,
    pub p: PublicBlock,
    pub src: Sources,
}

/// The constants a literal's typing reads besides its type's: `NatSlots` for a natural literal,
/// `StringSlots` (which includes `NatSlots`) for a string literal (`fv/Spec/Rules/Strings.lean`),
/// each with its type. Only constants already declared in `env` are returned: a support constant
/// declared later cannot be in the context before the block, and the rule then declines it at the
/// literal's `support` premise.
fn literal_support(env: &Env, names: &Names, string: bool) -> Vec<N> {
    let mut paths: Vec<&[&str]> = vec![&["Nat"], &["Nat", "zero"], &["Nat", "succ"]];
    if string {
        paths.extend([
            &["String"][..],
            &["String", "ofList"],
            &["List", "nil"],
            &["List", "cons"],
            &["Char"],
            &["Char", "ofNat"],
        ]);
    }
    paths
        .into_iter()
        .filter_map(|path| {
            path.iter()
                .try_fold(0 as N, |p, part| names.child(p, part))
                .filter(|&n| env.get(n).is_some())
        })
        .collect()
}

/// Whether the term `e` contains a natural literal and whether it contains a string literal.
fn literals(env: &Env, e: E) -> (bool, bool) {
    let (mut nat, mut string) = (false, false);
    let mut seen = BTreeSet::new();
    let mut stack = vec![e];
    while let Some(e) = stack.pop() {
        if !seen.insert(e) {
            continue;
        }
        match env.store.node(e) {
            ExprNode::NatLit(_) => nat = true,
            ExprNode::StrLit(_) => string = true,
            ExprNode::Proj(_, _, t) => stack.push(t),
            ExprNode::App(a, b) | ExprNode::Lam(a, b) | ExprNode::Pi(a, b) => stack.extend([a, b]),
            ExprNode::Let(a, b, c) => stack.extend([a, b, c]),
            _ => {}
        }
    }
    (nat, string)
}

/// Every constant the terms of `roots` reach in `env`, with its block; `own` (the block's own
/// constants) is excluded. A literal reaches the constants of its typing's support
/// ([`literal_support`]).
fn closure(env: &Env, names: &Names, roots: BTreeSet<N>, own: &BTreeSet<N>) -> T<Vec<Earlier>> {
    let mut seen: BTreeSet<N> = BTreeSet::new();
    let mut todo: Vec<N> = roots.into_iter().collect();
    let mut out: Vec<(N, Earlier)> = vec![];
    let mut visited_terms: BTreeSet<E> = BTreeSet::new();
    let mut walk = |e: E, todo: &mut Vec<N>| {
        let mut stack = vec![e];
        while let Some(e) = stack.pop() {
            if !visited_terms.insert(e) {
                continue;
            }
            match env.store.node(e) {
                ExprNode::Const(n, _) => todo.push(n),
                ExprNode::Proj(n, _, t) => {
                    todo.push(n);
                    stack.push(t);
                }
                ExprNode::App(a, b) | ExprNode::Lam(a, b) | ExprNode::Pi(a, b) => {
                    stack.extend([a, b])
                }
                ExprNode::Let(a, b, c) => stack.extend([a, b, c]),
                ExprNode::NatLit(_) => todo.extend(literal_support(env, names, false)),
                ExprNode::StrLit(_) => todo.extend(literal_support(env, names, true)),
                _ => {}
            }
        }
    };
    while let Some(n) = todo.pop() {
        if own.contains(&n) || seen.contains(&n) {
            continue;
        }
        let Some(c) = env.get(n) else {
            return fail(format!("unknown constant {}", env.name_string(n)));
        };
        let ind = match &c.kind {
            ConstKind::Induct { .. } => Some(n),
            ConstKind::Ctor { induct, .. } => Some(*induct),
            ConstKind::Rec { all, .. } => all.first().copied(),
            _ => None,
        };
        match ind {
            Some(ind) => {
                let m = Members::of_env(env, names, ind)?;
                for x in m.all() {
                    seen.insert(x.name);
                    walk(x.ty, &mut todo);
                    if let ConstKind::Rec { rules, .. } = &x.kind {
                        for r in rules {
                            walk(r.rhs, &mut todo);
                        }
                    }
                }
                let mut ms = BTreeSet::new();
                let e = if m.nested() {
                    Earlier::Nested(m.public(env, &mut ms)?)
                } else {
                    Earlier::Family(m.public(env, &mut ms)?.original)
                };
                out.push((m.types[0].name, e));
            }
            None => {
                seen.insert(n);
                walk(c.ty, &mut todo);
                if let ConstKind::Def { value, .. } = c.kind {
                    walk(value, &mut todo);
                }
                out.push((n, Earlier::Point(n)));
            }
        }
    }
    out.sort_by_key(|(n, _)| *n);
    Ok(out.into_iter().map(|(_, e)| e).collect())
}

// fv/Spec/TermAdmission/Reserved.lean roles, for a block whose names are the reserved ones.
fn reserved_role<'a>(
    env: &'a Env,
    ids: &BTreeMap<u64, N>,
) -> impl Fn(&Block, Position) -> Option<ReservedRole> + 'a {
    let ids = ids.clone();
    move |b: &Block, pos: Position| {
        let e = match pos {
            Position::Former(i) => b.members.get(i as usize).map(|m| &m.former),
            Position::Ctor(i, j) => b
                .members
                .get(i as usize)
                .and_then(|m| m.ctors.get(j as usize))
                .map(|c| &c.constant),
            Position::Recursor(i) => b.members.get(i as usize).map(|m| &m.recursor),
        }?;
        let n = env.name_string(*ids.get(&e.index)?);
        if b.members.len() != 1 || !PROTECTED.contains(&n.as_str()) {
            return None;
        }
        let pin = match n.as_str() {
            "String" => Some(StringPin::StringType),
            "List.nil" => Some(StringPin::ListNil),
            "List.cons" => Some(StringPin::ListCons),
            "Char" => Some(StringPin::CharType),
            _ => None,
        };
        Some(ReservedRole {
            nat_address: n == "Nat",
            nat_ctor_address: match n.as_str() {
                "Nat.zero" => Some(false),
                "Nat.succ" => Some(true),
                _ => None,
            },
            bool_ctor_address: match n.as_str() {
                "Bool.true" => Some(true),
                "Bool.false" => Some(false),
                _ => None,
            },
            string_address: pin,
            nat_op_class: if n == "Nat.succ" { 15 } else { 0 },
        })
    }
}

// fv/Spec/TermAdmission/PointDeclarations.lean publish
#[allow(clippy::too_many_arguments)]
fn publish(
    g: &mut Context,
    i: u64,
    n: u64,
    ty: VExpr,
    value: Option<VExpr>,
    kind: SlotKind,
    primitive: u64,
    eager: bool,
    elim: bool,
    string_pin: Option<StringPin>,
    quot_pin: Option<QuotPin>,
) {
    let s = &mut g.env;
    s.kind.set(i, kind);
    s.nat_op_class.set(i, primitive);
    s.eager_reduce.set(i, eager);
    s.eliminator.set(i, elim);
    s.string_address.set(i, string_pin);
    s.quot_address.set(i, quot_pin);
    s.slot_type.set(i, ty.clone());
    s.const_type.push((i, n, ty, Provider::Any));
    if let Some(v) = value {
        s.const_value.push((i, v, Provider::Any));
    }
    g.decls.universe_count.set(i, n);
}

/// The history, context and source view of the block `m`.
pub fn inputs(env: &Env, names: &Names, m: &Members) -> T<Inputs> {
    let own: BTreeSet<N> = m.all().map(|c| c.name).collect();
    let mut mentions = BTreeSet::new();
    let p = m.public(env, &mut mentions)?;
    // The literals of the block's own terms reach their typing's support.
    for c in m.all() {
        let mut terms = vec![c.ty];
        if let ConstKind::Rec { rules, .. } = &c.kind {
            terms.extend(rules.iter().map(|r| r.rhs));
        }
        for t in terms {
            let (nat, string) = literals(env, t);
            if nat || string {
                mentions.extend(literal_support(env, names, string));
            }
        }
    }
    let earlier = closure(env, names, mentions, &own)?;

    let mut ids: BTreeMap<u64, N> = BTreeMap::new();
    let mut constants = vec![];
    let mut groups = vec![];
    let mut annotations = BTreeMap::new();
    let mut entries = vec![];
    let mut declared = |n: N, ids: &mut BTreeMap<u64, N>| -> T<()> {
        ids.insert(slot(n), n);
        constants.push((slot(n), decl_name(env, n)?));
        Ok(())
    };
    for e in &earlier {
        match e {
            Earlier::Point(n) => declared(*n, &mut ids)?,
            Earlier::Family(b) => {
                for x in b.entries() {
                    declared(x.constant.index as N, &mut ids)?;
                }
            }
            Earlier::Nested(q) => {
                for x in q.constants() {
                    declared(x.index as N, &mut ids)?;
                }
            }
        }
    }
    let roles = reserved_role(env, &ids);
    let mut before = Context::empty();
    for e in &earlier {
        match e {
            Earlier::Point(n) => {
                let c = env.get(*n).expect("closure constant");
                let name = env.name_string(*n);
                let mut sc = Scope::new(env, &c.lparams);
                let ty = sc.owned(c.ty)?;
                let arity = c.lparams.len() as u64;
                let i = slot(*n);
                match &c.kind {
                    ConstKind::Quot(q) => {
                        let (k, elim, pin) = match q {
                            QuotKind::Type => (SlotKind::Other, false, None),
                            QuotKind::Ctor => (SlotKind::QuotMkSlot, false, Some(QuotPin::Mk)),
                            QuotKind::Lift => (SlotKind::QuotLiftSlot, true, Some(QuotPin::Lift)),
                            QuotKind::Ind => (SlotKind::QuotIndSlot, true, Some(QuotPin::Ind)),
                        };
                        publish(
                            &mut before,
                            i,
                            arity,
                            ty.clone(),
                            None,
                            k,
                            0,
                            false,
                            elim,
                            None,
                            pin,
                        );
                        entries.push(SourceEntry::TypeOnly(i, arity, ty));
                    }
                    kind => {
                        let (k, value) = match kind {
                            ConstKind::Axiom => (SlotKind::AxiomSlot, None),
                            ConstKind::Def { value, .. } => (SlotKind::Definition, Some(*value)),
                            ConstKind::Thm { .. } | ConstKind::ReplacedThm => {
                                (SlotKind::TheoremSlot, None)
                            }
                            ConstKind::Opaque { .. } => (SlotKind::OpaqueSlot, None),
                            _ => unreachable!("blocks are published separately"),
                        };
                        let value = value.map(|v| sc.owned(v)).transpose()?;
                        let primitive = PRIMITIVES
                            .iter()
                            .position(|x| *x == name)
                            .map_or(0, |x| x as u64 + 1);
                        let pin = match name.as_str() {
                            "String.ofList" => Some(StringPin::OfList),
                            "Char.ofNat" => Some(StringPin::CharOfNat),
                            _ => None,
                        };
                        publish(
                            &mut before,
                            i,
                            arity,
                            ty.clone(),
                            value.clone(),
                            k,
                            primitive,
                            name == "eagerReduce",
                            false,
                            pin,
                            None,
                        );
                        match value {
                            Some(body) if vlean::syntax(arity, &body) && primitive == 0 => {
                                entries.push(SourceEntry::Definition(i, arity, ty, body))
                            }
                            _ => entries.push(SourceEntry::TypeOnly(i, arity, ty)),
                        }
                        // fv/Spec/TermAdmission/Reserved.lean annotations
                        match name.as_str() {
                            "optParam" | "autoParam" => {
                                annotations.insert(i, 2);
                            }
                            "outParam" | "semiOutParam" => {
                                annotations.insert(i, 1);
                            }
                            _ => {}
                        }
                    }
                }
            }
            Earlier::Family(b) => {
                before = context::published(&roles, &before, b);
                let g = SourceGroup::of_block(b);
                source_entries(b, &g, &mut entries);
                groups.push(g);
            }
            Earlier::Nested(q) => {
                before = q.published(&before, &context::no_roles);
                let g = SourceGroup::of_block(&q.original);
                source_entries(&q.original, &g, &mut entries);
                for r in &q.auxiliary {
                    let u = q.original.num_universes + u64::from(q.original.large);
                    entries.push(SourceEntry::TypeOnly(
                        r.constant.index,
                        u,
                        r.constant.ty.clone(),
                    ));
                }
                groups.push(g);
            }
        }
    }
    Ok(Inputs {
        h: History {
            constants,
            groups,
            annotations,
        },
        before,
        p,
        src: Sources { entries },
    })
}

/// A block's formers, constructors and recursors as source entries.
fn source_entries(b: &Block, g: &SourceGroup, out: &mut Vec<SourceEntry>) {
    for (m, sm) in b.members.iter().zip(&g.members) {
        out.push(SourceEntry::Former(g.clone(), sm.clone()));
        for (j, c) in m.ctors.iter().enumerate() {
            out.push(SourceEntry::Ctor(
                g.clone(),
                sm.clone(),
                c.constant.clone(),
                j as u64,
                c.num_fields,
            ));
        }
        let u = b.num_universes + u64::from(b.large);
        out.push(SourceEntry::TypeOnly(
            m.recursor.index,
            u,
            m.recursor.ty.clone(),
        ));
    }
}
