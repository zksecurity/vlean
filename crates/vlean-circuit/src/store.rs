use crate::air::{c, Bus, Spec, D, E};

pub(crate) const BVAR: u32 = 0;
pub(crate) const FVAR: u32 = 1;
pub(crate) const SORT: u32 = 2;
pub(crate) const CONST: u32 = 3;
pub(crate) const APP: u32 = 4;
pub(crate) const LAM: u32 = 5;
pub(crate) const PI: u32 = 6;
pub(crate) const LET: u32 = 7;
pub(crate) const PROJ: u32 = 8;
pub(crate) const NAT: u32 = 9;
pub(crate) const STR: u32 = 10;
pub(crate) const ZERO: u32 = 0;
pub(crate) const PARAM: u32 = 1;
pub(crate) const SUCC: u32 = 2;
pub(crate) const MAX: u32 = 3;
pub(crate) const IMAX: u32 = 4;
pub(crate) const AXIOM: u32 = 0;
pub(crate) const DEF: u32 = 1;
pub(crate) const THM: u32 = 2;
pub(crate) const OPAQUE: u32 = 3;
pub(crate) const IND: u32 = 4;
pub(crate) const CTOR: u32 = 5;
pub(crate) const REC: u32 = 6;
pub(crate) const QUOT: u32 = 7;
pub(crate) const QUOT_LIFT: u32 = 9;
pub(crate) const QUOT_IND: u32 = 10;

pub(crate) const EXPR_FIELDS: [&str; 8] = ["kind", "x", "y", "z", "lbr", "fvb", "lpb", "ax"];
pub(crate) const LEVEL_FIELDS: [&str; 6] = ["kind", "x", "y", "lpb", "zero", "positive"];
pub(crate) const EA_FIELDS: [&str; 6] = ["snoc", "prefix", "entry", "len", "lbr", "fvb"];
pub(crate) const LA_FIELDS: [&str; 5] = ["snoc", "prefix", "entry", "len", "lpb"];
pub(crate) const SLOT_FIELDS: [&str; 7] = ["kind", "u", "ty", "value", "has_value", "ax", "rank"];

#[derive(Clone)]
pub(crate) struct Expr {
    pub kind: E,
    pub fields: [E; 3],
    pub lbr: E,
    pub fvb: E,
    pub lpb: E,
    pub ax: E,
}

impl From<[E; 8]> for Expr {
    fn from([kind, x, y, z, lbr, fvb, lpb, ax]: [E; 8]) -> Self {
        Self {
            kind,
            fields: [x, y, z],
            lbr,
            fvb,
            lpb,
            ax,
        }
    }
}

#[derive(Clone)]
pub(crate) struct Level {
    pub kind: E,
    pub fields: [E; 2],
    pub lpb: E,
    pub zero: E,
    pub positive: E,
}

impl From<[E; 6]> for Level {
    fn from([kind, x, y, lpb, zero, positive]: [E; 6]) -> Self {
        Self {
            kind,
            fields: [x, y],
            lpb,
            zero,
            positive,
        }
    }
}

#[derive(Clone)]
pub(crate) struct Slot {
    pub kind: E,
    pub u: E,
    pub ty: E,
    pub value: E,
    pub has_value: E,
    pub ax: E,
    pub rank: E,
    pub name: D,
    pub address: D,
}

impl From<[E; 23]> for Slot {
    fn from(row: [E; 23]) -> Self {
        let [kind, u, ty, value, has_value, ax, rank, n0, n1, n2, n3, n4, n5, n6, n7, a0, a1, a2, a3, a4, a5, a6, a7] =
            row;
        Self {
            kind,
            u,
            ty,
            value,
            has_value,
            ax,
            rank,
            name: [n0, n1, n2, n3, n4, n5, n6, n7],
            address: [a0, a1, a2, a3, a4, a5, a6, a7],
        }
    }
}

pub(crate) fn expression(s: &mut Spec, g: &E, id: E) -> Expr {
    s.record(Bus::Expr, id, g).into()
}

pub(crate) fn level(s: &mut Spec, g: &E, id: E) -> Level {
    s.record(Bus::Level, id, g).into()
}

pub(crate) fn slot(s: &mut Spec, g: &E, id: E) -> Slot {
    s.record(Bus::Slot, id, g).into()
}

pub(crate) fn declaration_expr(s: &mut Spec, g: &E, expr: &Expr, universes: E) {
    s.eq(g.clone(), expr.lbr.clone(), c(0));
    s.eq(g.clone(), expr.fvb.clone(), c(0));
    s.le(g, expr.lpb.clone(), universes);
}

pub(crate) fn expression_air(arity: usize) -> Spec {
    let mut s = Spec::new(format!("expression-{arity}"), 0);
    let valid = s.valid.clone();
    let seq = s.input("seq");
    s.sequence(seq.clone());
    let id = seq.scale(4) + c(arity as u32);
    s.range(&valid, id.clone());
    let row = EXPR_FIELDS.map(|name| s.input(name));
    let expr = Expr::from(row.clone());
    for x in [expr.lbr.clone(), expr.fvb.clone(), expr.lpb.clone()] {
        s.range(&valid, x);
    }
    let [x, y, z] = expr.fields.clone();
    let kinds: &[u32] = match arity {
        0 => &[BVAR],
        1 => &[SORT, NAT, STR],
        2 => &[FVAR, CONST, APP, LAM, PI],
        3 => &[LET, PROJ],
        _ => unreachable!(),
    };
    let mut recognized = c(0);
    let mut literal = c(0);
    let mut binary = c(0);
    let mut binder = c(0);
    let mut kinds_and_gates = Vec::new();
    for &kind in kinds {
        let eq = s.is_zero(&valid, expr.kind.clone() - c(kind));
        let g = s.and(valid.clone(), eq);
        recognized = recognized + g.clone();
        for field in &expr.fields[arity..] {
            // A bound variable carries its index in the first payload field.
            if kind != BVAR {
                s.eq(g.clone(), field.clone(), c(0));
            }
        }
        kinds_and_gates.push((kind, g.clone()));
        match kind {
            BVAR => {
                s.range(&g, x.clone());
                s.eq(g.clone(), y.clone(), c(0));
                s.eq(g.clone(), z.clone(), c(0));
                attributes(&mut s, &g, &expr, [x.clone() + c(1), c(0), c(0), c(0)]);
            }
            FVAR => {
                s.range(&g, x.clone());
                s.lt(&g, y.clone(), id.clone());
                let a = expression(&mut s, &g, y.clone());
                s.eq(g.clone(), a.lbr, c(0));
                s.le(&g, a.fvb, x.clone());
                attributes(&mut s, &g, &expr, [c(0), x.clone() + c(1), a.lpb, a.ax]);
            }
            SORT => {
                let a = level(&mut s, &g, x.clone());
                attributes(&mut s, &g, &expr, [c(0), c(0), a.lpb, c(0)]);
            }
            NAT | STR => {
                s.range(&g, x.clone());
                attributes(&mut s, &g, &expr, std::array::from_fn(|_| c(0)));
                literal = literal + g;
            }
            CONST => {
                let slot = slot(&mut s, &g, x.clone());
                let [_, _, _, _, lpb] = s.record(Bus::LevelArray, y.clone(), &g);
                attributes(&mut s, &g, &expr, [c(0), c(0), lpb, slot.ax]);
            }
            PROJ => {
                let owner = slot(&mut s, &g, x.clone());
                s.eq(g.clone(), owner.kind, c(IND));
                s.range(&g, y.clone());
                s.lt(&g, z.clone(), id.clone());
                let target = expression(&mut s, &g, z.clone());
                attributes(
                    &mut s,
                    &g,
                    &expr,
                    [target.lbr, target.fvb, target.lpb, target.ax],
                );
            }
            APP | LAM | PI => {
                binary = binary + g.clone();
                if kind != APP {
                    binder = binder + g;
                }
            }
            LET => composite(&mut s, &g, &expr, id.clone(), None),
            _ => unreachable!(),
        }
    }
    if arity == 2 {
        composite(&mut s, &binary, &expr, id.clone(), Some(binder));
    }
    if arity == 1 {
        let digest = s.digest("literal-hash");
        s.provide(
            Bus::LiteralCommit,
            std::iter::once(id.clone()).chain(digest),
            literal,
        );
    }
    s.eq(c(1), recognized, valid.clone());
    s.provide(
        Bus::Expr,
        std::iter::once(id.clone()).chain(row),
        valid.clone(),
    );

    // A private reference propagates through every expression child, including a
    // free variable's type and a projection's owner slot.
    let private = s.flag(&valid, "private");
    let mut expected = c(0);
    for (kind, gate) in kinds_and_gates {
        let record = |s: &mut Spec, bus, key| s.record::<1>(bus, key, &gate)[0].clone();
        let from_children = match kind {
            CONST => record(&mut s, Bus::SlotPrivate, x.clone()),
            PROJ => {
                let owner = record(&mut s, Bus::SlotPrivate, x.clone());
                let target = record(&mut s, Bus::ExprPrivate, z.clone());
                s.bit_or(owner, target)
            }
            FVAR => record(&mut s, Bus::ExprPrivate, y.clone()),
            LET => {
                let a = record(&mut s, Bus::ExprPrivate, x.clone());
                let b = record(&mut s, Bus::ExprPrivate, y.clone());
                let body = record(&mut s, Bus::ExprPrivate, z.clone());
                let tail = s.bit_or(b, body);
                s.bit_or(a, tail)
            }
            _ => continue,
        };
        expected = expected + s.and(gate, from_children);
    }
    if arity == 2 {
        let [a] = s.record(Bus::ExprPrivate, x, &binary);
        let [b] = s.record(Bus::ExprPrivate, y, &binary);
        let either = s.bit_or(a, b);
        expected = expected + s.and(binary, either);
    }
    s.eq(valid.clone(), private.clone(), expected);
    s.provide(Bus::ExprPrivate, [id, private], valid);
    s
}

/// A binary constructor carries the LAM + PI selector. LET has a third child.
fn composite(s: &mut Spec, g: &E, expr: &Expr, id: E, binary_binder: Option<E>) {
    let [x, y, z] = &expr.fields;
    s.lt(g, x.clone(), id.clone());
    s.lt(g, y.clone(), id.clone());
    let a = expression(s, g, x.clone());
    let b = expression(s, g, y.clone());
    let (lbr, fvb, lpb, extra_ax) = if let Some(binder) = binary_binder {
        let zero = s.is_zero(&binder, b.lbr.clone());
        let decrement = s.and(binder, c(1) - zero);
        (b.lbr - decrement, b.fvb, b.lpb, c(0))
    } else {
        s.lt(g, z.clone(), id);
        let d = expression(s, g, z.clone());
        let body = s.pred(g, d.lbr);
        (
            s.maximum(g, b.lbr, body),
            s.maximum(g, b.fvb, d.fvb),
            s.maximum(g, b.lpb, d.lpb),
            d.ax,
        )
    };
    s.max(g, a.lbr, lbr, expr.lbr.clone());
    s.max(g, a.fvb, fvb, expr.fvb.clone());
    s.max(g, a.lpb, lpb, expr.lpb.clone());
    s.lookup(
        Bus::AxiomUnion,
        [expr.ax.clone(), a.ax, b.ax, extra_ax],
        g.clone(),
    );
}

fn attributes(s: &mut Spec, g: &E, expr: &Expr, [lbr, fvb, lpb, ax]: [E; 4]) {
    s.eq(g.clone(), expr.lbr.clone(), lbr);
    s.eq(g.clone(), expr.fvb.clone(), fvb);
    s.eq(g.clone(), expr.lpb.clone(), lpb);
    let [_, _, a, b, c0, d, e, f, h, i] = s.record(Bus::AxiomSet, expr.ax.clone(), g);
    let [_, _, a0, b0, c1, d0, e0, f0, h0, i0] = s.record(Bus::AxiomSet, ax, g);
    s.digest_eq(
        g,
        &[a, b, c0, d, e, f, h, i],
        &[a0, b0, c1, d0, e0, f0, h0, i0],
    );
}

/// `NatOp(slot, class, elim)`: the class of a slot's authenticated address among the primitives
/// the pinned kernel's `reduce_nat` evaluates (`vlean_hash::reserved::nat_primitive_addresses`),
/// or 0. The first limbs of the pinned addresses are distinct, so at most one is selected, and
/// the full digest comparison decides it. Each slot has exactly one class, and every slot
/// with a nonzero class is public. `elim` is 1 for a recursor, `Quot.lift` or `Quot.ind`, the
/// constants whose applications `whnf_core` reduces through `reduce_recursor`.
fn nat_primitive_class(s: &mut Spec, v: &E, id: E, address: &D, kind: &E, private: E) {
    let mut candidate: D = std::array::from_fn(|_| c(0));
    let mut found = c(0);
    let mut class = c(0);
    let mut prefixes = std::collections::HashSet::new();
    for (i, pin) in vlean_hash::reserved::nat_primitive_addresses()
        .iter()
        .enumerate()
    {
        let pin = vlean_hash::to_u32s(pin);
        assert!(prefixes.insert(pin[0]));
        let pick = s.is_zero(v, address[0].clone() - c(pin[0]));
        for (limb, &value) in candidate.iter_mut().zip(&pin) {
            *limb = limb.clone() + pick.clone().scale(value);
        }
        found = found + pick.clone();
        class = class + pick.scale(i as u32 + 1);
    }
    let gate = s.and(v.clone(), found);
    let pinned = s.digest_equal(&gate, address, &candidate);
    s.eq(pinned.clone(), private, c(0));
    let class = s.and(pinned, class);
    let mut elim = c(0);
    for k in [REC, QUOT_LIFT, QUOT_IND] {
        elim = elim + s.is_zero(v, kind.clone() - c(k));
    }
    let elim = s.and(v.clone(), elim);
    s.provide(Bus::NatOp, [id, class, elim], v.clone());
}

pub(crate) fn level_air() -> Spec {
    let mut s = Spec::new("level-store", 0);
    let v = s.valid.clone();
    let id = s.input("seq");
    s.sequence(id.clone());
    let row = LEVEL_FIELDS.map(|name| s.input(name));
    let [kind, x, y, lpb, zero, positive] = row.clone();
    s.range(&v, lpb.clone());
    let mut recognized = c(0);
    for k in [ZERO, PARAM, SUCC, MAX, IMAX] {
        let eq = s.is_zero(&v, kind.clone() - c(k));
        let g = s.and(v.clone(), eq);
        recognized = recognized + g.clone();
        if k != MAX && k != IMAX {
            s.eq(g.clone(), y.clone(), c(0));
        }
        let (is_zero, is_positive) = match k {
            ZERO => {
                s.eq(g.clone(), x.clone(), c(0));
                s.eq(g.clone(), lpb.clone(), c(0));
                (c(1), c(0))
            }
            PARAM => {
                s.range(&g, x.clone());
                s.eq(g.clone(), lpb.clone(), x.clone() + c(1));
                (c(0), c(0))
            }
            SUCC => {
                s.lt(&g, x.clone(), id.clone());
                let a = level(&mut s, &g, x.clone());
                s.eq(g.clone(), lpb.clone(), a.lpb);
                (c(0), c(1))
            }
            MAX | IMAX => {
                s.lt(&g, x.clone(), id.clone());
                s.lt(&g, y.clone(), id.clone());
                let a = level(&mut s, &g, x.clone());
                let b = level(&mut s, &g, y.clone());
                s.max(&g, a.lpb, b.lpb, lpb.clone());
                if k == MAX {
                    let zero = s.and(a.zero, b.zero);
                    let both_positive = s.and(a.positive.clone(), b.positive.clone());
                    (zero, a.positive + b.positive - both_positive)
                } else {
                    (b.zero, b.positive)
                }
            }
            _ => unreachable!(),
        };
        s.eq(g.clone(), zero.clone(), is_zero);
        s.eq(g, positive.clone(), is_positive);
    }
    s.eq(c(1), recognized, v.clone());
    s.provide(Bus::Level, std::iter::once(id).chain(row), v);
    s
}

pub(crate) fn array_air(universe: bool) -> Spec {
    let (name, bus, fields) = if universe {
        ("level-array-store", Bus::LevelArray, LA_FIELDS.as_slice())
    } else {
        (
            "expression-array-store",
            Bus::ExprArray,
            EA_FIELDS.as_slice(),
        )
    };
    let mut s = Spec::new(name, 0);
    let v = s.valid.clone();
    let id = s.input("seq");
    s.sequence(id.clone());
    let row: Vec<_> = fields.iter().map(|name| s.input(name)).collect();
    let [snoc, prefix, entry, len, attr, rest @ ..] = row.as_slice() else {
        unreachable!()
    };
    s.boolean(v.clone(), snoc.clone());
    let g = s.and(v.clone(), snoc.clone());
    let nil = v.clone() - g.clone();
    for field in &row[1..] {
        s.eq(nil.clone(), field.clone(), c(0));
    }
    s.range(&v, len.clone());
    s.lt(&g, prefix.clone(), id.clone());
    if universe {
        let [_, _, _, plen, plpb] = s.record(bus, prefix.clone(), &g);
        let e = level(&mut s, &g, entry.clone());
        s.eq(g.clone(), len.clone(), plen + c(1));
        s.max(&g, plpb, e.lpb, attr.clone());
    } else {
        let [_, _, _, plen, plbr, pfvb] = s.record(bus, prefix.clone(), &g);
        let e = expression(&mut s, &g, entry.clone());
        s.eq(g.clone(), len.clone(), plen + c(1));
        s.max(&g, plbr, e.lbr, attr.clone());
        s.max(&g, pfvb, e.fvb, rest[0].clone());
    }
    s.provide(bus, std::iter::once(id).chain(row), v);
    s
}

pub(crate) fn slot_air() -> Spec {
    let mut s = Spec::new("slot-store", 0);
    let v = s.valid.clone();
    let id = s.input("seq");
    s.sequence(id.clone());
    let row: Vec<_> = SLOT_FIELDS
        .map(|name| s.input(name))
        .into_iter()
        .chain(s.digest("name"))
        .chain(s.digest("address"))
        .collect();
    let payload: [E; 23] = row.clone().try_into().unwrap();
    let slot = Slot::from(payload);
    s.range(&v, slot.kind.clone());
    s.le(&v, slot.kind.clone(), c(QUOT_IND));
    s.range(&v, slot.u.clone());
    s.range(&v, slot.rank.clone());
    s.boolean(v.clone(), slot.has_value.clone());
    let private = s.flag(&v, "private");
    let public = v.clone() - private.clone();
    s.lt(&private, c(0), slot.rank.clone());
    s.le(&private, c(IND), slot.kind.clone());
    s.le(&private, slot.kind.clone(), c(REC));
    s.lookup(Bus::ExprPrivate, [slot.ty.clone(), c(0)], public.clone());
    let ty = expression(&mut s, &v, slot.ty.clone());
    declaration_expr(&mut s, &v, &ty, slot.u.clone());
    let has = s.and(v.clone(), slot.has_value.clone());
    let value = expression(&mut s, &has, slot.value.clone());
    declaration_expr(&mut s, &has, &value, slot.u.clone());
    s.lookup(Bus::ExprPrivate, [slot.value.clone(), c(0)], has.clone());
    s.eq(v.clone() - has.clone(), slot.value.clone(), c(0));
    s.lt(&has, c(AXIOM), slot.kind.clone());
    s.le(&has, slot.kind.clone(), c(OPAQUE));
    let imported = s.is_zero(&v, slot.rank.clone());
    let im = s.and(v.clone(), imported);
    let adm = v.clone() - im.clone();
    let depth = s.input("name-depth");
    s.range(&adm, depth.clone());
    let empty = s.is_zero(&adm, depth.clone());
    let anon = s.and(adm.clone(), empty);
    let ind = s.is_zero(&adm, slot.kind.clone() - c(IND));
    let scoped = s.flag(&adm, "macro-scoped");
    let inductive = s.and(adm.clone(), ind.clone());
    let scoped_inductive = s.and(inductive, scoped.clone());
    s.eq(scoped_inductive, ty.kind, c(SORT));
    s.eq(anon.clone(), ind, c(0));
    s.digest_eq(
        &anon,
        &slot.name,
        &vlean_hash::to_u32s(&vlean_hash::name_anon()).map(c),
    );
    s.lookup(
        Bus::NamePrefix,
        [depth, scoped].into_iter().chain(slot.name.clone()),
        adm.clone() - anon,
    );
    // The first limbs of the fixed names are distinct. Select at most one candidate,
    // then compare its entire name so a first-limb collision imposes no restriction.
    let mut candidate_name: D = std::array::from_fn(|_| c(0));
    let mut candidate_address: D = std::array::from_fn(|_| c(0));
    let mut found = c(0);
    let mut prefixes = std::collections::HashSet::new();
    for entry in vlean_hash::reserved::reserved_names() {
        let name = vlean_hash::to_u32s(&entry.name);
        let address = vlean_hash::to_u32s(&entry.address);
        assert!(prefixes.insert(name[0]));
        let pick = s.is_zero(&v, slot.name[0].clone() - c(name[0]));
        for i in 0..8 {
            candidate_name[i] = candidate_name[i].clone() + pick.clone().scale(name[i]);
            candidate_address[i] = candidate_address[i].clone() + pick.clone().scale(address[i]);
        }
        found = found + pick;
    }
    let candidate = s.and(v.clone(), found);
    let reserved = s.digest_equal(&candidate, &slot.name, &candidate_name);
    s.digest_eq(&reserved, &slot.address, &candidate_address);
    s.eq(reserved, private.clone(), c(0));
    nat_primitive_class(
        &mut s,
        &v,
        id.clone(),
        &slot.address,
        &slot.kind,
        private.clone(),
    );
    s.provide_once(
        Bus::PublicSlotName,
        std::iter::once(id.clone()).chain(slot.name),
        public,
    );
    s.provide_once(Bus::DeclarationImportOccurrence, [id.clone()], im.clone());
    let published = s.flag(&adm, "exported");
    let selected = s.and(adm.clone(), published);
    s.eq(selected.clone(), private.clone(), c(0));
    s.provide_once(Bus::DeclarationExportOccurrence, [id.clone()], selected);
    s.lookup(Bus::Imported, [id.clone()], im);
    for kind in [IND, CTOR, REC] {
        let member = s.is_zero(&adm, slot.kind.clone() - c(kind));
        let gate = s.and(adm.clone(), member);
        s.lookup(Bus::BatchMode, [c(0)], gate);
    }
    s.lookup(Bus::Admitted, [id.clone(), slot.rank], adm);
    s.provide(Bus::SlotPrivate, [id.clone(), private], v.clone());
    s.provide(Bus::Slot, std::iter::once(id).chain(row), v);
    s
}

/// Consume exactly one occurrence from each public slot, in strict name order.
pub(crate) fn public_slot_names() -> Spec {
    let mut s = Spec::new("public-slot-names", 0);
    let id = s.input("slot");
    let name = s.digest("name");
    let next = s.next_valid();
    s.digest_lt(&next, &name, &name.each_ref().map(E::next));
    s.lookup(
        Bus::PublicSlotName,
        std::iter::once(id).chain(name),
        s.valid.clone(),
    );
    s
}
