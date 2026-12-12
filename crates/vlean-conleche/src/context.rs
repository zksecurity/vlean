//! A finite model of the context the nested rule reads (`fv/Spec/Rules/Environment.lean`
//! `Environment`, `fv/Spec/Rules/RecursorRows.lean` `Declarations`, `fv/Spec/Rules/Families/
//! Block.lean` `Context`) and the stage functions that extend it.
//!
//! The Lean context is a record of functions and relations. Here a function is a `Column`: an
//! explicit value per listed slot and a value for every other slot. A relation is the list of its
//! facts. A fact's provider rank is either a rank or `Provider::Any`, which stands for the facts a
//! stage adds for every rank (`withTypes` and `published` add type and data facts whose provider
//! is unconstrained). Membership is the relation, so every relation query below is decided
//! exactly on the model.

use std::collections::BTreeMap;

use crate::block::{Block, Entry, Position, PublicBlock, Roles};
use crate::vlean::Expr;
use crate::{add, len, Nat};

/// fv/Spec/Rules/Environment.lean SlotKind
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum SlotKind {
    Definition,
    TheoremSlot,
    OpaqueSlot,
    AxiomSlot,
    CtorSlot,
    RecursorSlot,
    QuotMkSlot,
    QuotLiftSlot,
    QuotIndSlot,
    Other,
}

/// fv/Spec/Rules/Environment.lean StringPin
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum StringPin {
    StringType,
    OfList,
    ListNil,
    ListCons,
    CharType,
    CharOfNat,
}

/// fv/Spec/Rules/Environment.lean QuotPin
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum QuotPin {
    Mk,
    Lift,
    Ind,
}

/// A function `Nat → T`: the listed slots' values, and `other` everywhere else.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Column<T> {
    pub listed: BTreeMap<Nat, T>,
    pub other: T,
}

impl<T: Clone> Column<T> {
    pub fn constant(other: T) -> Column<T> {
        Column {
            listed: BTreeMap::new(),
            other,
        }
    }

    pub fn at(&self, c: Nat) -> T {
        self.listed.get(&c).unwrap_or(&self.other).clone()
    }

    /// Sets the value at `c`.
    pub fn set(&mut self, c: Nat, v: T) {
        self.listed.insert(c, v);
    }
}

/// A fact's provider: a rank, or every rank.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Provider {
    At(Nat),
    Any,
}

impl Provider {
    /// Whether this fact holds at provider `q`.
    pub fn at(self, q: Nat) -> bool {
        match self {
            Provider::At(r) => r == q,
            Provider::Any => true,
        }
    }

    /// Whether some provider rank satisfies both facts.
    pub fn meets(self, other: Provider) -> bool {
        match (self, other) {
            (Provider::At(a), Provider::At(b)) => a == b,
            _ => true,
        }
    }
}

/// fv/Spec/Rules/Environment.lean Environment
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Environment {
    pub kind: Column<SlotKind>,
    pub nat_op_class: Column<Nat>,
    pub eliminator: Column<bool>,
    pub eager_reduce: Column<bool>,
    /// `constType c arity type q`.
    pub const_type: Vec<(Nat, Nat, Expr, Provider)>,
    /// `constValue c value q`.
    pub const_value: Vec<(Nat, Expr, Provider)>,
    pub nat_address: Column<bool>,
    pub nat_ctor_address: Column<Option<bool>>,
    pub bool_ctor_address: Column<Option<bool>>,
    pub string_address: Column<Option<StringPin>>,
    pub quot_address: Column<Option<QuotPin>>,
    pub slot_type: Column<Expr>,
    pub slot_private: Column<bool>,
    /// `recData c prefix nIdx q`.
    pub rec_data: Vec<(Nat, Nat, Nat, Provider)>,
}

/// fv/Spec/Rules/RecursorRows.lean Declarations (with ProjectionRows.Declarations)
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Declarations {
    pub universe_count: Column<Nat>,
    /// `ctorOf k c j`.
    pub ctor_of: Vec<(Nat, Nat, Nat)>,
    /// `indData c np nIdx nCtors recursive`.
    pub ind_data: Vec<(Nat, Nat, Nat, Nat, Nat)>,
    /// `ctorData k np nf q`.
    pub ctor_data: Vec<(Nat, Nat, Nat, Provider)>,
    pub is_ind: Column<bool>,
    /// The expressions `exprPrivate` holds of; it is false elsewhere.
    pub expr_private: Vec<Expr>,
    /// `recK c np q`.
    pub rec_k: Vec<(Nat, Nat, Provider)>,
    /// `recItem c j nf k rhs`.
    pub rec_item: Vec<(Nat, Nat, Nat, Nat, Expr)>,
}

/// fv/Spec/Rules/Families/Block.lean Context
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Context {
    pub env: Environment,
    pub decls: Declarations,
}

impl Environment {
    /// `constType c n t q`.
    pub fn const_type_at(&self, c: Nat, n: Nat, t: &Expr, q: Nat) -> bool {
        self.const_type
            .iter()
            .any(|(c2, n2, t2, p)| *c2 == c && *n2 == n && t2 == t && p.at(q))
    }

    /// `recData c pre nIdx q`.
    pub fn rec_data_at(&self, c: Nat, pre: Nat, n_idx: Nat, q: Nat) -> bool {
        self.rec_data
            .iter()
            .any(|(c2, p2, i2, p)| (*c2, *p2, *i2) == (c, pre, n_idx) && p.at(q))
    }

    /// `∃ q, constType c n t q`.
    pub fn has_const_type(&self, c: Nat, n: Nat, t: &Expr) -> bool {
        self.const_type
            .iter()
            .any(|(c2, n2, t2, _)| *c2 == c && *n2 == n && t2 == t)
    }

    /// `∃ n t q, constType c n t q`.
    pub fn typed(&self, c: Nat) -> bool {
        self.const_type.iter().any(|(c2, ..)| *c2 == c)
    }

    /// `∃ q, constType c n t q ∧ constValue c v q`.
    pub fn type_and_value(&self, c: Nat, n: Nat, t: &Expr, v: &Expr) -> bool {
        self.const_type.iter().any(|(c2, n2, t2, q)| {
            *c2 == c
                && *n2 == n
                && t2 == t
                && self
                    .const_value
                    .iter()
                    .any(|(c3, v3, q3)| *c3 == c && v3 == v && q.meets(*q3))
        })
    }
}

impl Declarations {
    /// `indData c np nIdx nCtors recursive`.
    pub fn has_ind_data(&self, f: (Nat, Nat, Nat, Nat, Nat)) -> bool {
        self.ind_data.contains(&f)
    }

    /// `ctorOf k c j`.
    pub fn has_ctor_of(&self, f: (Nat, Nat, Nat)) -> bool {
        self.ctor_of.contains(&f)
    }

    /// `ctorData k np nf q`.
    pub fn ctor_data_at(&self, k: Nat, np: Nat, nf: Nat, q: Nat) -> bool {
        self.ctor_data
            .iter()
            .any(|(k2, p2, f2, p)| (*k2, *p2, *f2) == (k, np, nf) && p.at(q))
    }

    /// `recK c np q`.
    pub fn rec_k_at(&self, c: Nat, np: Nat, q: Nat) -> bool {
        self.rec_k
            .iter()
            .any(|(c2, p2, p)| (*c2, *p2) == (c, np) && p.at(q))
    }

    /// `recItem c j nf k rhs`.
    pub fn has_rec_item(&self, c: Nat, j: Nat, nf: Nat, k: Nat, rhs: &Expr) -> bool {
        self.rec_item
            .iter()
            .any(|(c2, j2, f2, k2, r2)| (*c2, *j2, *f2, *k2) == (c, j, nf, k) && r2 == rhs)
    }

    /// `∃ q, ctorData k np nf q`.
    pub fn has_ctor_data(&self, k: Nat, np: Nat, nf: Nat) -> bool {
        self.ctor_data
            .iter()
            .any(|(k2, p2, f2, _)| (*k2, *p2, *f2) == (k, np, nf))
    }
}

/// fv/Spec/Rules/Families/Block.lean withTypes
pub fn with_types(base: &Context, b: &Block, roles: Roles, entries: &[Entry]) -> Context {
    let all = b.entries();
    let mut s = base.env.clone();
    let mut ds = base.decls.clone();
    // `atKey c` is the first entry at `c`; `column` replaces the value there.
    let mut seen = std::collections::BTreeSet::new();
    for e in &all {
        let c = e.constant.index;
        if !seen.insert(c) {
            continue;
        }
        let role = roles(b, e.position);
        s.kind.set(c, e.kind());
        s.slot_type.set(c, e.constant.ty.clone());
        s.slot_private.set(c, false);
        s.eliminator
            .set(c, matches!(e.position, Position::Recursor(_)));
        s.nat_op_class
            .set(c, role.as_ref().map(|r| r.nat_op_class).unwrap_or(0));
        s.nat_address
            .set(c, role.as_ref().map(|r| r.nat_address).unwrap_or(false));
        s.nat_ctor_address
            .set(c, role.as_ref().and_then(|r| r.nat_ctor_address));
        s.bool_ctor_address
            .set(c, role.as_ref().and_then(|r| r.bool_ctor_address));
        s.string_address
            .set(c, role.as_ref().and_then(|r| r.string_address));
        s.eager_reduce.set(c, false);
        s.quot_address.set(c, None);
        ds.universe_count.set(c, e.universes);
        ds.is_ind.set(c, matches!(e.position, Position::Former(_)));
    }
    for e in entries {
        s.const_type.push((
            e.constant.index,
            e.universes,
            e.constant.ty.clone(),
            Provider::Any,
        ));
    }
    Context { env: s, decls: ds }
}

/// fv/Spec/Rules/Families/Block.lean withColumns
pub fn with_columns(base: &Context, b: &Block, roles: Roles) -> Context {
    let mut fixed = with_types(base, b, roles, &[]);
    fixed.env.const_type = base.env.const_type.clone();
    fixed
}

/// fv/Spec/Rules/Families/Block.lean published
pub fn published(roles: Roles, base: &Context, b: &Block) -> Context {
    let Context {
        env: mut s,
        decls: mut ds,
    } = with_types(base, b, roles, &b.entries());
    let pre = b.rec_prefix();
    for m in &b.members {
        s.rec_data
            .push((m.recursor.index, pre, m.num_indices, Provider::Any));
        ds.ind_data.push((
            m.former.index,
            b.num_params,
            m.num_indices,
            len(m.ctors.len()),
            Nat::from(b.recursive),
        ));
        for (j, d) in m.ctors.iter().enumerate() {
            ds.ctor_of.push((d.constant.index, m.former.index, len(j)));
            ds.ctor_data
                .push((d.constant.index, b.num_params, d.num_fields, Provider::Any));
            ds.rec_item.push((
                m.recursor.index,
                len(j),
                d.num_fields,
                d.constant.index,
                d.rhs.clone(),
            ));
        }
        if m.is_k {
            ds.rec_k
                .push((m.recursor.index, b.num_params, Provider::Any));
        }
    }
    Context { env: s, decls: ds }
}

impl PublicBlock {
    // fv/Spec/Rules/Families/NestedPublicData.lean PublicBlock.auxTypes
    pub fn aux_types(&self, g: &Context, typed: bool) -> Context {
        let u = add(self.original.num_universes, Nat::from(self.original.large));
        let mut s = g.env.clone();
        let mut ds = g.decls.clone();
        // `find i` is the first auxiliary at `i`; every column value it sets is independent of
        // which auxiliary that is, except `slotType`.
        let mut seen = std::collections::BTreeSet::new();
        for r in &self.auxiliary {
            let i = r.constant.index;
            if !seen.insert(i) {
                continue;
            }
            s.kind.set(i, SlotKind::RecursorSlot);
            s.slot_type.set(i, r.constant.ty.clone());
            s.slot_private.set(i, false);
            s.eliminator.set(i, true);
            s.nat_op_class.set(i, 0);
            s.nat_address.set(i, false);
            s.nat_ctor_address.set(i, None);
            s.bool_ctor_address.set(i, None);
            s.string_address.set(i, None);
            s.eager_reduce.set(i, false);
            s.quot_address.set(i, None);
            ds.universe_count.set(i, u);
            ds.is_ind.set(i, false);
        }
        if typed {
            for a in &self.auxiliary {
                s.const_type
                    .push((a.constant.index, u, a.constant.ty.clone(), Provider::Any));
            }
        }
        Context { env: s, decls: ds }
    }

    // fv/Spec/Rules/Families/NestedPublicData.lean PublicBlock.columns
    pub fn columns(&self, before: &Context, roles: Roles) -> Context {
        self.aux_types(&with_columns(before, &self.original, roles), false)
    }

    // fv/Spec/Rules/Families/NestedPublicData.lean PublicBlock.staged
    pub fn staged(&self, before: &Context, roles: Roles) -> Context {
        self.aux_types(
            &with_types(before, &self.original, roles, &self.original.entries()),
            true,
        )
    }

    // fv/Spec/Rules/Families/NestedPublicData.lean PublicBlock.published
    pub fn published(&self, before: &Context, roles: Roles) -> Context {
        let mut g = self.aux_types(&published(roles, before, &self.original), true);
        g.env.rec_data = before.env.rec_data.clone();
        g.decls.rec_item = before.decls.rec_item.clone();
        let pre = self.rec_prefix();
        for r in self.recursors() {
            g.env
                .rec_data
                .push((r.constant.index, pre, r.num_indices, Provider::Any));
            for (j, item) in r.rules.iter().enumerate() {
                g.decls.rec_item.push((
                    r.constant.index,
                    len(j),
                    item.num_fields,
                    item.ctor,
                    item.rhs.clone(),
                ));
            }
        }
        g
    }
}

// fv/Spec/Rules/Families/NestedLiteral.lean formerStage
pub fn former_stage(before: &Context, p: &PublicBlock, roles: Roles) -> Context {
    with_types(before, &p.original, roles, &p.original.formers())
}

// fv/Spec/Rules/Families/NestedLiteral.lean ctorStage
pub fn ctor_stage(before: &Context, p: &PublicBlock, roles: Roles) -> Context {
    let mut es = p.original.formers();
    es.extend(p.original.constructors());
    with_types(before, &p.original, roles, &es)
}

// fv/Spec/Rules/Families/NestedLiteral.lean ruleStage
pub fn rule_stage(before: &Context, p: &PublicBlock, roles: Roles) -> Context {
    p.staged(before, roles)
}

/// The roles of a nested block: none at every position. `Reserved.roles h b pos` is `none`
/// whenever the entry's declared name is not protected (`fv/Spec/TermAdmission/Reserved.lean`
/// `roles`), and the arm's `unprotected` premise (P3), checked first, says no constant of the
/// block has a protected name.
pub fn no_roles(_: &Block, _: Position) -> Option<crate::block::ReservedRole> {
    None
}

impl Context {
    // fv/Spec/TermAdmission/PointDeclarations.lean empty (with RecursorRows.emptyDeclarations)
    pub fn empty() -> Context {
        Context {
            env: Environment {
                kind: Column::constant(SlotKind::Other),
                nat_op_class: Column::constant(0),
                eliminator: Column::constant(false),
                eager_reduce: Column::constant(false),
                const_type: vec![],
                const_value: vec![],
                nat_address: Column::constant(false),
                nat_ctor_address: Column::constant(None),
                bool_ctor_address: Column::constant(None),
                string_address: Column::constant(None),
                quot_address: Column::constant(None),
                slot_type: Column::constant(Expr::Sort(crate::vlean::Level::Zero)),
                slot_private: Column::constant(false),
                rec_data: vec![],
            },
            decls: Declarations {
                universe_count: Column::constant(0),
                ctor_of: vec![],
                ind_data: vec![],
                ctor_data: vec![],
                is_ind: Column::constant(false),
                expr_private: vec![],
                rec_k: vec![],
                rec_item: vec![],
            },
        }
    }
}

// fv/Spec/TermAdmission/PointDeclarations.lean publish
#[allow(clippy::too_many_arguments)]
pub fn publish(
    g: &Context,
    i: Nat,
    n: Nat,
    ty: &Expr,
    value: Option<&Expr>,
    kind: SlotKind,
    primitive: Nat,
    eager: bool,
    elim: bool,
    string_pin: Option<StringPin>,
    quot_pin: Option<QuotPin>,
) -> Context {
    let mut out = g.clone();
    let s = &mut out.env;
    s.kind.set(i, kind);
    s.nat_op_class.set(i, primitive);
    s.eager_reduce.set(i, eager);
    s.eliminator.set(i, elim);
    s.string_address.set(i, string_pin);
    s.quot_address.set(i, quot_pin);
    s.slot_type.set(i, ty.clone());
    s.const_type.push((i, n, ty.clone(), Provider::Any));
    if let Some(v) = value {
        s.const_value.push((i, v.clone(), Provider::Any));
    }
    out.decls.universe_count.set(i, n);
    out
}
