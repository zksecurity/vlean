//! The `shift` rows (`docs/nested-public/shift.json`, `docs/nested-public/contract.md` §1.1): one
//! row per case of con-leche's bound-variable operations (`vlean_conleche::expr`), recursing over
//! the stored term as the function recurses. Every fact is derived once ([`Cx::first`]); each
//! function returns con-leche's result.

use vlean_conleche::expr::{self, Expr};
use vlean_conleche::level::Level;
use vlean_conleche::{add, len, pos, sub, Name, Nat};

use super::cx::Cx;
use super::sink::Id;
use super::{apps, level as lv, main, tele};

/// Whether this module emits the family's rows (rather than stating its facts).
pub const EMITS: bool = true;

/// The family's roots among the certificate's judgments.
pub fn roots(_: &mut Cx) {}

/// How a term is stored: judged (A2) or raw over a view entry's universe names
/// (`docs/nested-public/contract.md` §0).
#[derive(Clone, Copy)]
pub enum Rep<'a> {
    Judged,
    Raw(&'a [Name]),
}

/// The store id of `e` in the representation `rep`.
pub fn tr(cx: &mut Cx, rep: Rep, e: &Expr) -> Id {
    match rep {
        Rep::Judged => cx.e(e),
        Rep::Raw(ps) => cx.e_in(e, ps),
    }
}

/// The leaf kinds of a term as the rules name them (`.lit` is either literal), or `None` for a
/// compound term.
pub fn leaf(e: &Expr) -> Option<&'static str> {
    match e {
        Expr::BVar(_) => Some("bvar"),
        Expr::FVar(..) => Some("fvar"),
        Expr::Sort(_) => Some("sort"),
        Expr::Const(..) => Some("const"),
        Expr::Lit(_) => Some("lit"),
        _ => None,
    }
}

/// The congruence row `{prefix}-{app,lam,pi,let,proj}` of a walk at a compound term `e`: the row's
/// `fixed` fields, `e`, every child `x` with its image `x_prime = walk(x, under)` (`under` the
/// binders added above `x`), and `out`, the node rebuilt from the images. The children are named
/// `fun`/`a` (app), `t`/`body` (binders) and `t`/`x`/`body` (let), and `t` (proj). Inputs are
/// stored as `rin`, images as `rout`. Returns `out`.
#[allow(clippy::too_many_arguments)]
pub fn congruence(
    cx: &mut Cx,
    prefix: &str,
    fixed: &[(&str, u64)],
    e: &Expr,
    (fun, body): (&str, &str),
    (rin, rout): (Rep, Rep),
    walk: &mut dyn FnMut(&mut Cx, &Expr, Nat) -> Expr,
) -> Expr {
    let (kind, names, kids): (&str, Vec<&str>, Vec<(&Expr, Nat)>) = match e {
        Expr::App(f, a) => ("app", vec![fun, "a"], vec![(f, 0), (a, 0)]),
        Expr::Lam(t, b) => ("lam", vec!["t", body], vec![(t, 0), (b, 1)]),
        Expr::ForallE(t, b) => ("pi", vec!["t", body], vec![(t, 0), (b, 1)]),
        Expr::LetE(t, x, b) => ("let", vec!["t", "x", body], vec![(t, 0), (x, 0), (b, 1)]),
        Expr::Proj(_, _, t) => ("proj", vec!["t"], vec![(t, 0)]),
        _ => unreachable!("a congruence at a leaf"),
    };
    let outs: Vec<Expr> = kids.iter().map(|(x, u)| walk(cx, x, *u)).collect();
    let out = match e {
        Expr::App(..) => expr::app(outs[0].clone(), outs[1].clone()),
        Expr::Lam(..) => expr::lam(outs[0].clone(), outs[1].clone()),
        Expr::ForallE(..) => expr::pi(outs[0].clone(), outs[1].clone()),
        Expr::LetE(..) => expr::let_e(outs[0].clone(), outs[1].clone(), outs[2].clone()),
        Expr::Proj(s, i, _) => expr::proj(*s, *i, outs[0].clone()),
        _ => unreachable!(),
    };
    let primes: Vec<String> = names.iter().map(|n| format!("{n}_prime")).collect();
    let mut fields: Vec<(&str, u64)> = fixed.to_vec();
    fields.push(("e", tr(cx, rin, e)));
    fields.push(("out", tr(cx, rout, &out)));
    for (j, ((x, _), y)) in kids.iter().zip(&outs).enumerate() {
        fields.push((names[j], tr(cx, rin, x)));
        fields.push((&primes[j], tr(cx, rout, y)));
    }
    cx.row(&format!("{prefix}-{kind}"), &fields);
    out
}

/// The row `rule` with the `fixed` fields and `e`.
fn same(cx: &mut Cx, rule: &str, fixed: &[(&str, u64)], e: Id) {
    let mut fields = fixed.to_vec();
    fields.push(("e", e));
    cx.row(rule, &fields);
}

/// `NpInst1(e, v, d, out)`: `out = e.instantiate1 v d` (judged terms; `Kernel/ExprOps.lean:28–40`).
pub fn inst1(cx: &mut Cx, e: &Expr, v: &Expr, d: Nat) -> Expr {
    let (ei, vi) = (cx.e(e), cx.e(v));
    let fixed = [("v", vi), ("d", d)];
    let first = cx.first("NpInst1", &[ei, vi, d]);
    if leaf(e).is_none() && cx.sink().expression(ei).lbr <= d {
        if first {
            same(cx, "np-shift-inst1-skip", &fixed, ei);
        }
        return e.clone();
    }
    if !first {
        return expr::instantiate1(e, v, d);
    }
    if leaf(e).is_none() {
        return congruence(
            cx,
            "np-shift-inst1",
            &fixed,
            e,
            ("f", "b"),
            (Rep::Judged, Rep::Judged),
            &mut |cx, x, u| inst1(cx, x, v, add(d, u)),
        );
    }
    let out = expr::instantiate1(e, v, d);
    match e {
        // `| .bvar i => if i = d then v`
        Expr::BVar(i) if *i == d => same(cx, "np-shift-inst1-eq", &fixed, ei),
        // `… else if i > d then .bvar (i - 1)`
        Expr::BVar(i) if *i > d => {
            let oi = cx.e(&out);
            cx.row(
                "np-shift-inst1-gt",
                &[("e", ei), ("out", oi), ("v", vi), ("d", d), ("i", *i)],
            );
        }
        // `… else .bvar i`
        Expr::BVar(i) => cx.row(
            "np-shift-inst1-below",
            &[("e", ei), ("v", vi), ("d", d), ("i", *i)],
        ),
        // `| .fvar …`, `| .sort u`, `| .const n us`, `| .lit l`: the input
        _ if leaf(e).is_some() => same(
            cx,
            &format!("np-shift-inst1-{}", leaf(e).unwrap()),
            &fixed,
            ei,
        ),
        // `| .app f a`, `| .lam`, `| .forallE`, `| .letE`, `| .proj`: `d + 1` under a binder
        _ => unreachable!("compound term handled above"),
    }
    out
}

/// `NpInstL(e, vs, d, out)`: `out = e.instantiateList vs d` (judged terms; `:552–571`).
pub fn inst_l(cx: &mut Cx, e: &Expr, vs: &[Expr], d: Nat) -> Expr {
    let (ei, vsi) = (cx.e(e), cx.es(vs));
    let fixed = [("vs", vsi), ("d", d)];
    let first = cx.first("NpInstL", &[ei, vsi, d]);
    if leaf(e).is_none() && cx.sink().expression(ei).lbr <= d {
        if first {
            same(cx, "np-shift-instl-skip", &fixed, ei);
        }
        return e.clone();
    }
    if !first {
        return expr::instantiate_list(e, vs, d);
    }
    if leaf(e).is_none() {
        return congruence(
            cx,
            "np-shift-instl",
            &fixed,
            e,
            ("f", "b"),
            (Rep::Judged, Rep::Judged),
            &mut |cx, x, u| inst_l(cx, x, vs, add(d, u)),
        );
    }
    let out = expr::instantiate_list(e, vs, d);
    match e {
        // `| .bvar j => if j < d then .bvar j`
        Expr::BVar(j) if *j < d => cx.row(
            "np-shift-instl-below",
            &[("e", ei), ("vs", vsi), ("d", d), ("j", *j)],
        ),
        Expr::BVar(j) => match pos(sub(*j, d)).filter(|k| *k < vs.len()) {
            // `… else if h : j - d < vs.length then instantiateList vs[j - d] (vs.take (j - d)) d`
            Some(k) => {
                let ids: Vec<Id> = vs.iter().map(|x| cx.e(x)).collect();
                if matches!(vs[k], Expr::FVar(..)) {
                    let rev: Vec<_> = ids.iter().rev().copied().collect();
                    let xs = cx.ea(&rev);
                    assert_eq!(
                        cx.memo("ArrayReverse", vec![xs], |cx| main::reverse(cx, &rev)),
                        vsi
                    );
                    let x = main::get(cx, &rev, ids.len() - 1 - k);
                    cx.row(
                        "np-shift-instl-fvhit",
                        &[
                            ("e", ei),
                            ("vs", vsi),
                            ("xs", xs),
                            ("d", d),
                            ("j", *j),
                            ("out", x),
                        ],
                    );
                    return out;
                }
                let x = main::get(cx, &ids, k);
                let p = tele::take(cx, &ids, len(k));
                inst_l(cx, &vs[k], &vs[..k], d);
                let oi = cx.e(&out);
                cx.row(
                    "np-shift-instl-hit",
                    &[
                        ("e", ei),
                        ("out", oi),
                        ("x", x),
                        ("p", p),
                        ("vs", vsi),
                        ("d", d),
                        ("j", *j),
                    ],
                );
            }
            // `… else .bvar (j - vs.length)`
            None => {
                let oi = cx.e(&out);
                cx.row(
                    "np-shift-instl-high",
                    &[("e", ei), ("out", oi), ("vs", vsi), ("d", d), ("j", *j)],
                );
            }
        },
        _ if leaf(e).is_some() => same(
            cx,
            &format!("np-shift-instl-{}", leaf(e).unwrap()),
            &fixed,
            ei,
        ),
        _ => unreachable!("compound term handled above"),
    }
    out
}

/// `NpLift(e, n, c, out)`: `out = liftLooseBVars n c e` (judged terms; `:678–692`).
pub fn lift(cx: &mut Cx, e: &Expr, n: Nat, c: Nat) -> Expr {
    let ei = cx.e(e);
    let fixed = [("n", n), ("c", c)];
    let first = cx.first("NpLift", &[ei, n, c]);
    if leaf(e).is_none() && cx.sink().expression(ei).lbr <= c {
        if first {
            same(cx, "np-shift-lift-skip", &fixed, ei);
        }
        return e.clone();
    }
    if !first {
        return expr::lift_loose_bvars(n, c, e);
    }
    if leaf(e).is_none() {
        return congruence(
            cx,
            "np-shift-lift",
            &fixed,
            e,
            ("f", "b"),
            (Rep::Judged, Rep::Judged),
            &mut |cx, x, u| lift(cx, x, n, add(c, u)),
        );
    }
    let out = expr::lift_loose_bvars(n, c, e);
    match e {
        // `| c, .bvar i => if i ≥ c then .bvar (i + amount)`
        Expr::BVar(i) if *i >= c => {
            let oi = cx.e(&out);
            cx.row(
                "np-shift-lift-var",
                &[("e", ei), ("out", oi), ("n", n), ("c", c), ("i", *i)],
            );
        }
        // `… else .bvar i`
        Expr::BVar(i) => cx.row(
            "np-shift-lift-below",
            &[("e", ei), ("n", n), ("c", c), ("i", *i)],
        ),
        _ if leaf(e).is_some() => same(
            cx,
            &format!("np-shift-lift-{}", leaf(e).unwrap()),
            &fixed,
            ei,
        ),
        _ => unreachable!("compound term handled above"),
    }
    out
}

/// `NpInstLift(e, vs, d, out)`: `out = instantiateLift e vs d` (judged terms; `:943–961`).
pub fn inst_lift(cx: &mut Cx, e: &Expr, vs: &[Expr], d: Nat) -> Expr {
    let (ei, vsi) = (cx.e(e), cx.es(vs));
    let fixed = [("vs", vsi), ("d", d)];
    let first = cx.first("NpInstLift", &[ei, vsi, d]);
    if leaf(e).is_none() && cx.sink().expression(ei).lbr <= d {
        if first {
            same(cx, "np-shift-instlift-skip", &fixed, ei);
        }
        return e.clone();
    }
    if !first {
        return expr::instantiate_lift(e, vs, d);
    }
    if leaf(e).is_none() {
        return congruence(
            cx,
            "np-shift-instlift",
            &fixed,
            e,
            ("f", "b"),
            (Rep::Judged, Rep::Judged),
            &mut |cx, x, u| inst_lift(cx, x, vs, add(d, u)),
        );
    }
    let out = expr::instantiate_lift(e, vs, d);
    match e {
        // `| .bvar j => if j < d then .bvar j`
        Expr::BVar(j) if *j < d => cx.row(
            "np-shift-instlift-below",
            &[("e", ei), ("vs", vsi), ("d", d), ("j", *j)],
        ),
        Expr::BVar(j) => match pos(sub(*j, d)).filter(|k| *k < vs.len()) {
            // `… else if h : j - d < vs.length then Expr.liftLooseBVars d 0 vs[j - d]`
            Some(k) => {
                let ids: Vec<Id> = vs.iter().map(|x| cx.e(x)).collect();
                let x = main::get(cx, &ids, k);
                lift(cx, &vs[k], d, 0);
                let oi = cx.e(&out);
                cx.row(
                    "np-shift-instlift-hit",
                    &[
                        ("e", ei),
                        ("out", oi),
                        ("x", x),
                        ("vs", vsi),
                        ("d", d),
                        ("j", *j),
                    ],
                );
            }
            // `… else .bvar (j - vs.length)`
            None => {
                let oi = cx.e(&out);
                cx.row(
                    "np-shift-instlift-high",
                    &[("e", ei), ("out", oi), ("vs", vsi), ("d", d), ("j", *j)],
                );
            }
        },
        _ if leaf(e).is_some() => same(
            cx,
            &format!("np-shift-instlift-{}", leaf(e).unwrap()),
            &fixed,
            ei,
        ),
        _ => unreachable!("compound term handled above"),
    }
    out
}

/// `NpDrop(e, n, out)`: `out = dropVars n e` (judged terms; `:1161`).
pub fn drop(cx: &mut Cx, e: &Expr, n: Nat) -> Expr {
    let ei = cx.e(e);
    if !cx.first("NpDrop", &[ei, n]) {
        return expr::drop_vars(n, e);
    }
    match n {
        // `| 0, e => e`
        0 => {
            cx.row("np-shift-drop-zero", &[("e", ei)]);
            e.clone()
        }
        // `| n + 1, e => dropVars n (e.instantiate1 (.sort .zero))`
        _ => {
            let z = expr::sort0();
            let e2 = inst1(cx, e, &z, 0);
            let out = drop(cx, &e2, n - 1);
            let (zi, e2i, oi) = (cx.e(&z), cx.e(&e2), cx.e(&out));
            cx.row(
                "np-shift-drop-step",
                &[
                    ("e", ei),
                    ("e_prime", e2i),
                    ("out", oi),
                    ("z", zi),
                    ("n", n),
                ],
            );
            out
        }
    }
}

/// `NpAbs1(e, i, k, out)`: `out = e.abstract1 i k` (judged terms; `:740`).
pub fn abs1(cx: &mut Cx, e: &Expr, i: Nat, k: Nat) -> Expr {
    let ei = cx.e(e);
    let fixed = [("i", i), ("k", k)];
    let first = cx.first("NpAbs1", &[ei, i, k]);
    if leaf(e).is_none() && cx.sink().expression(ei).fvb <= i {
        if first {
            same(cx, "np-shift-abs1-skip", &fixed, ei);
        }
        return e.clone();
    }
    if !first {
        return expr::abstract1(e, i, k);
    }
    if leaf(e).is_none() {
        return congruence(
            cx,
            "np-shift-abs1",
            &fixed,
            e,
            ("f", "b"),
            (Rep::Judged, Rep::Judged),
            &mut |cx, x, u| abs1(cx, x, i, add(k, u)),
        );
    }
    let out = expr::abstract1(e, i, k);
    match e {
        // `| .fvar idx ty => if idx = d then .bvar k`
        Expr::FVar(idx, _) if *idx == i => {
            let oi = cx.e(&out);
            cx.row(
                "np-shift-abs1-hit",
                &[("e", ei), ("out", oi), ("i", i), ("k", k)],
            );
        }
        // `… else .fvar idx ty`
        Expr::FVar(idx, _) => cx.row(
            "np-shift-abs1-keep",
            &[("e", ei), ("i", i), ("idx", *idx), ("k", k)],
        ),
        // `| .bvar i`, `| .sort u`, `| .const n us`, `| .lit l`: the input
        _ if leaf(e).is_some() => same(
            cx,
            &format!("np-shift-abs1-{}", leaf(e).unwrap()),
            &fixed,
            ei,
        ),
        _ => unreachable!("compound term handled above"),
    }
    out
}

/// Con-leche Expr.abstractRange. Derive a single traversal for all n binders.
fn range(cx: &mut Cx, e: &Expr, i: Nat, n: Nat, c: Nat) -> Expr {
    let ei = cx.e(e);
    let fixed = [("i", i), ("n", n), ("c", c)];
    let first = cx.first("NpRange", &[ei, i, n, c]);
    if n == 0 || cx.sink().expression(ei).fvb <= i {
        if first {
            let rule = if n == 0 {
                "np-shift-range-zero"
            } else {
                "np-shift-range-skip"
            };
            same(cx, rule, &fixed, ei);
        }
        return e.clone();
    }
    if !first {
        return expr::abstract_range(e, i, n, c);
    }
    if let Expr::FVar(idx, _) = e {
        let out = expr::abstract_range(e, i, n, c);
        let mut fields = fixed.to_vec();
        fields.extend([("e", ei), ("idx", *idx)]);
        if *idx < add(i, n) {
            fields.push(("out", cx.e(&out)));
            cx.row("np-shift-range-hit", &fields);
        } else {
            cx.row("np-shift-range-keep", &fields);
        }
        return out;
    }
    congruence(
        cx,
        "np-shift-range",
        &fixed,
        e,
        ("f", "b"),
        (Rep::Judged, Rep::Judged),
        &mut |cx, x, u| range(cx, x, i, n, add(c, u)),
    )
}

/// Proof.Families.NestedTelescope.abstractPrefix_eq_range.
pub fn abs_pre(cx: &mut Cx, n: Nat, c: Nat, e: &Expr) -> Expr {
    let ei = cx.e(e);
    let out = range(cx, e, 0, n, c);
    if cx.first("NpAbsPre", &[n, c, ei]) {
        let oi = cx.e(&out);
        cx.row(
            "np-shift-abspre-range",
            &[("e", ei), ("out", oi), ("c", c), ("n", n)],
        );
    }
    out
}

/// `NpLInst(raw, us, out)`: `out = instantiateLevelParams ps us (encode ps raw)`, for a view
/// entry's term `e` over its universe names `ps` (stored raw) and judged levels `us`
/// (`Kernel/Level.lean:234`).
pub fn linst(cx: &mut Cx, ps: &[Name], e: &Expr, us: &[Level]) -> Expr {
    let (ei, usi) = (cx.e_in(e, ps), cx.ls(us));
    let fixed = [("us", usi)];
    let first = cx.first("NpLInst", &[ei, usi]);
    if !matches!(e, Expr::BVar(_) | Expr::Lit(_)) && cx.sink().expression(ei).lpb == 0 {
        if first {
            same(cx, "np-shift-linst-skip", &fixed, ei);
        }
        return e.clone();
    }
    if !first {
        return expr::instantiate_level_params(ps, us, e);
    }
    if leaf(e).is_none() {
        return congruence(
            cx,
            "np-shift-linst",
            &fixed,
            e,
            ("f", "b"),
            (Rep::Raw(ps), Rep::Judged),
            &mut |cx, x, _| linst(cx, ps, x, us),
        );
    }
    let out = expr::instantiate_level_params(ps, us, e);
    match e {
        // `| .bvar i => .bvar i`, `| .lit l => .lit l`
        Expr::BVar(_) | Expr::Lit(_) => same(
            cx,
            &format!("np-shift-linst-{}", leaf(e).unwrap()),
            &fixed,
            ei,
        ),
        // `| .fvar idx ty => .fvar idx (ty.instantiateLevelParams ks us)`
        Expr::FVar(_, t) => {
            let t2 = linst(cx, ps, t, us);
            let (ti, t2i, oi) = (cx.e_in(t, ps), cx.e(&t2), cx.e(&out));
            cx.row(
                "np-shift-linst-fvar",
                &[
                    ("e", ei),
                    ("out", oi),
                    ("t", ti),
                    ("t_prime", t2i),
                    ("us", usi),
                ],
            );
        }
        // `| .sort u => .sort (Level.subst ks us u)`
        Expr::Sort(u) => {
            let u2 = vlean_conleche::level::subst(ps, us, u);
            let usids: Vec<Id> = us.iter().map(|x| cx.l(x)).collect();
            let u2id = lv::l_subst(cx, ps, u, &usids);
            assert_eq!(u2id, cx.l(&u2));
            let (ui, u2i, oi) = (cx.l_in(u, ps), cx.l(&u2), cx.e(&out));
            cx.row(
                "np-shift-linst-sort",
                &[
                    ("e", ei),
                    ("out", oi),
                    ("u", ui),
                    ("u_prime", u2i),
                    ("us", usi),
                ],
            );
        }
        // `| .const n vs => .const n (vs.map (Level.subst ks us))`
        Expr::Const(_, ls) => {
            let ls2: Vec<Level> = ls
                .iter()
                .map(|l| vlean_conleche::level::subst(ps, us, l))
                .collect();
            let usids: Vec<Id> = us.iter().map(|x| cx.l(x)).collect();
            let ls2id = lv::l_subst_a(cx, ps, ls, &usids);
            assert_eq!(ls2id, cx.ls(&ls2));
            let lsi: Vec<Id> = ls.iter().map(|l| cx.l_in(l, ps)).collect();
            let (lsi, ls2i, oi) = (cx.la(&lsi), cx.ls(&ls2), cx.e(&out));
            cx.row(
                "np-shift-linst-const",
                &[
                    ("e", ei),
                    ("out", oi),
                    ("ls", lsi),
                    ("ls_prime", ls2i),
                    ("us", usi),
                ],
            );
        }
        _ => unreachable!("compound term handled above"),
    }
    out
}

/// The operation `f_op` of an `NpMap` fact (`docs/nested-public/contract.md` §1.1) with its
/// arguments.
#[derive(Clone, Copy)]
pub enum Op<'a> {
    /// 1: `instantiate1 · v d`, `ea = [v]`.
    Inst1 { v: &'a Expr, d: Nat },
    /// 2: `liftLooseBVars n c`.
    Lift { n: Nat, c: Nat },
    /// 3: `List.mapIdx (fun j d => d.liftLooseBVars n j)`.
    LiftJ { n: Nat },
    /// 4: `dropVars n`.
    Drop { n: Nat },
    /// 5: `dropVars n`, then `liftLooseBVars m c`.
    DropLift { n: Nat, m: Nat, c: Nat },
    /// 6: `Expr.abstractPrefix n c`.
    AbsPre { n: Nat, c: Nat },
    /// 7: `replaceFVars` at `f` (`NpRepF`).
    RepF { f: &'a [Expr] },
    /// 8: `instantiateLevelParams ps us` on raw terms over `ps`.
    LInst { ps: &'a [Name], us: &'a [Level] },
    /// 9: `fvarTypeD`.
    FvType,
    /// 10: `instantiateLift · vs d`.
    InstLift { vs: &'a [Expr], d: Nat },
    /// 11: `eraseFVarTys`.
    Erase,
    /// 12: `grpHoles hi = List.mapIdx (fun i ty => .fvar (hi + i) ty)` over the types
    /// (`Verify/Inductives/PosDeriv.lean:84–85`).
    Hole { hi: Nat },
}

impl Op<'_> {
    /// `(op, n1, n2, n3)` of the fact.
    fn code(&self) -> [Nat; 4] {
        match *self {
            Op::Inst1 { d, .. } => [1, d, 0, 0],
            Op::Lift { n, c } => [2, n, c, 0],
            Op::LiftJ { n } => [3, n, 0, 0],
            Op::Drop { n } => [4, n, 0, 0],
            Op::DropLift { n, m, c } => [5, n, m, c],
            Op::AbsPre { n, c } => [6, n, c, 0],
            Op::RepF { .. } => [7, 0, 0, 0],
            Op::LInst { .. } => [8, 0, 0, 0],
            Op::FvType => [9, 0, 0, 0],
            Op::InstLift { d, .. } => [10, d, 0, 0],
            Op::Erase => [11, 0, 0, 0],
            Op::Hole { hi } => [12, hi, 0, 0],
        }
    }

    /// The representation of the mapped terms.
    fn rep(&self) -> Rep<'_> {
        match *self {
            Op::LInst { ps, .. } => Rep::Raw(ps),
            _ => Rep::Judged,
        }
    }

    /// The fact's `ea` and `la`: the operation's arrays, the empty array where it has none.
    fn arrays(&self, cx: &mut Cx) -> (Id, Id) {
        let ea = match *self {
            Op::Inst1 { v, .. } => cx.es(std::slice::from_ref(v)),
            Op::RepF { f } => cx.es(f),
            Op::InstLift { vs, .. } => cx.es(vs),
            _ => cx.ea(&[]),
        };
        let la = match *self {
            Op::LInst { us, .. } => cx.ls(us),
            _ => cx.la(&[]),
        };
        (ea, la)
    }

    /// `f_op x`, emitting its premise.
    fn apply(&self, cx: &mut Cx, x: &Expr) -> Expr {
        match *self {
            Op::Inst1 { v, d } => inst1(cx, x, v, d),
            Op::Lift { n, c } => lift(cx, x, n, c),
            Op::LiftJ { .. } | Op::Hole { .. } => unreachable!("ops 3 and 12 are mapIdx.go"),
            Op::Drop { n } => drop(cx, x, n),
            Op::DropLift { n, m, c } => {
                let z = drop(cx, x, n);
                lift(cx, &z, m, c)
            }
            Op::AbsPre { n, c } => abs_pre(cx, n, c, x),
            Op::RepF { f } => apps::rep_f(cx, x, f),
            Op::LInst { ps, us } => linst(cx, ps, x, us),
            Op::FvType => expr::fvar_type_d(x),
            Op::InstLift { vs, d } => inst_lift(cx, x, vs, d),
            Op::Erase => apps::erase(cx, x),
        }
    }
}

/// `NpMap(op, n1, n2, n3, ea, la, xs, ys)`: `ys = xs.map f_op` (`docs/nested-public/contract.md`
/// §1.1). Op 3 is `mapIdx` as core's `go xs #[]`, at `(n3, ea) = (0, nil)`.
pub fn map(cx: &mut Cx, op: Op, xs: &[Expr]) -> Vec<Expr> {
    if let Op::LiftJ { n: hi } | Op::Hole { hi } = op {
        let hole = matches!(op, Op::Hole { .. });
        let xi: Vec<Id> = xs.iter().map(|x| cx.e(x)).collect();
        let mut ys = vec![];
        map_go(cx, hole, hi, &xi, xs, 0, &mut ys);
        return ys;
    }
    let rep = op.rep();
    let xi: Vec<Id> = xs.iter().map(|x| tr(cx, rep, x)).collect();
    let mut ys = vec![];
    map_list(cx, op, &xi, xs, &mut ys);
    ys
}

/// `NpMap(op, …, xs, ys)` for `op ≠ 3`, by `List.map`'s equations; pushes the images onto `ys`.
fn map_list(cx: &mut Cx, op: Op, xi: &[Id], xs: &[Expr], ys: &mut Vec<Expr>) {
    let [code, n1, n2, n3] = op.code();
    let (ea, la) = op.arrays(cx);
    let xsi = cx.ea(xi);
    let fixed = [("ea", ea), ("la", la), ("n1", n1), ("n2", n2), ("n3", n3)];
    match xs.split_first() {
        // `| [] => []`
        None => {
            let mut fields = fixed.to_vec();
            fields.extend([("op", code), ("xs", xsi), ("ys", xsi)]);
            cx.row("np-shift-map-nil", &fields);
        }
        // `| a :: as => f a :: map f as`
        Some((x, xt)) => {
            let y = op.apply(cx, x);
            let mut rest = vec![];
            map_list(cx, op, &xi[1..], xt, &mut rest);
            let yi = cx.e(&y);
            let yti: Vec<Id> = rest.iter().map(|y| cx.e(y)).collect();
            let xh = main::concat(cx, &[xi[0]], &xi[1..]);
            debug_assert_eq!(xh, xsi);
            let ysi = main::concat(cx, &[yi], &yti);
            let (nil, xhi, yhi) = (cx.ea(&[]), cx.ea(&[xi[0]]), cx.ea(&[yi]));
            let (xti, yt) = (cx.ea(&xi[1..]), cx.ea(&yti));
            let mut fields = fixed.to_vec();
            fields.extend([
                ("x", xi[0]),
                ("y", yi),
                ("nil", nil),
                ("xh", xhi),
                ("xs", xsi),
                ("xt", xti),
                ("yh", yhi),
                ("ys", ysi),
                ("yt", yt),
            ]);
            let rule = match op {
                Op::Inst1 { v, .. } => {
                    let ids: Vec<Id> = vec![cx.e(v)];
                    let vi = main::get(cx, &ids, 0);
                    fields.push(("v", vi));
                    "inst1"
                }
                Op::Lift { .. } => "lift",
                Op::LiftJ { .. } | Op::Hole { .. } => unreachable!(),
                Op::Drop { .. } => "drop",
                Op::DropLift { n, .. } => {
                    let z = expr::drop_vars(n, x);
                    fields.push(("z", cx.e(&z)));
                    "droplift"
                }
                Op::AbsPre { .. } => "abspre",
                Op::RepF { .. } => "repf",
                Op::LInst { .. } => "linst",
                // `fvarTypeD`, `| .fvar _ ty => ty` and `| e => e`
                Op::FvType if matches!(x, Expr::FVar(..)) => "fvtype-fvar",
                Op::FvType => "fvtype-other",
                Op::InstLift { .. } => "instlift",
                Op::Erase => "erase",
            };
            cx.row(&format!("np-shift-map-{rule}"), &fields);
            ys.push(y);
            ys.extend(rest);
        }
    }
}

/// `NpMap(3, n, 0, j, acc, [], xs, ys)`: `ys = go (fun j d => d.liftLooseBVars n j) (xs.drop j)
/// acc` (core `Init/Data/List/MapIdx.lean:55–60`), with `acc` the images pushed so far; with
/// `hole`, operation 12's `go (fun i ty => .fvar (n + i) ty)`.
fn map_go(
    cx: &mut Cx,
    hole: bool,
    n: Nat,
    xi: &[Id],
    xs: &[Expr],
    j: usize,
    acc: &mut Vec<Expr>,
) -> Id {
    let go = if hole { "hole-go" } else { "go" };
    let la = cx.la(&[]);
    let xsi = cx.ea(xi);
    let acci: Vec<Id> = acc.iter().map(|y| cx.e(y)).collect();
    let ea = cx.ea(&acci);
    let fixed = [("la", la), ("n1", n), ("n3", len(j)), ("xs", xsi)];
    if j >= xs.len() {
        // `| [], acc => acc.toList`
        let mut fields = fixed.to_vec();
        fields.push(("ea", ea));
        cx.row(&format!("np-shift-map-{go}-nil"), &fields);
        return ea;
    }
    // `| a :: as, acc => go as (acc.push (f acc.size a))`
    let x = main::get(cx, xi, j);
    // `f i a = a.liftLooseBVars n i` (op 3), `f i ty = .fvar (n + i) ty` (op 12)
    let y = if hole {
        expr::fvar(n + len(acc.len()), xs[j].clone())
    } else {
        lift(cx, &xs[j], n, len(acc.len()))
    };
    let yi = cx.e(&y);
    acc.push(y);
    let mut acc2 = acci.clone();
    acc2.push(yi);
    let ea2 = cx.ea(&acc2);
    let ys = map_go(cx, hole, n, xi, xs, j + 1, acc);
    let mut fields = fixed.to_vec();
    fields.extend([
        ("x", x),
        ("y", yi),
        ("ea", ea),
        ("ea_prime", ea2),
        ("ys", ys),
    ]);
    cx.row(&format!("np-shift-map-{go}-cons"), &fields);
    ys
}

/// `NpCloseT(ds, 0, i, body, out)`: `out = closeTelescope ds i body`
/// (`Positivity.lean:56`), or `closeLams` (`GenRec.lean:87`) when `lams`.
pub fn close(cx: &mut Cx, lams: bool, ds: &[Expr], i: Nat, body: &Expr) -> Expr {
    let ids: Vec<Id> = ds.iter().map(|d| cx.e(d)).collect();
    close_at(cx, lams, &ids, ds, 0, i, body)
}

/// closeAt lams i j (ds.drop j) body, the invariant of NestedTelescope.lean.
fn close_at(
    cx: &mut Cx,
    lams: bool,
    ids: &[Id],
    ds: &[Expr],
    j: usize,
    i: Nat,
    body: &Expr,
) -> Expr {
    let name = if lams { "closel" } else { "closet" };
    let (dsi, bi) = (cx.ea(ids), cx.e(body));
    let fixed = [("ds", dsi), ("body", bi), ("i", i), ("j", len(j))];
    let mut fields = fixed.to_vec();
    if j >= ds.len() {
        let out = range(cx, body, i, len(j), 0);
        fields.push(("out", cx.e(&out)));
        cx.row(&format!("np-shift-{name}-nil"), &fields);
        return out;
    }
    let dom = main::get(cx, ids, j);
    let inner = close_at(cx, lams, ids, ds, j + 1, i, body);
    let abs = range(cx, &ds[j], i, len(j), 0);
    let (ii, ai) = (cx.e(&inner), cx.e(&abs));
    let out = if lams {
        expr::lam(abs, inner)
    } else {
        expr::pi(abs, inner)
    };
    fields.extend([
        ("dom", dom),
        ("inner", ii),
        ("abs", ai),
        ("out", cx.e(&out)),
    ]);
    cx.row(&format!("np-shift-{name}-cons"), &fields);
    out
}

/// The original fold, for differential controls on small terms.
#[cfg(feature = "certificate-test-support")]
pub fn abs_pre_structural(cx: &mut Cx, n: Nat, c: Nat, e: &Expr) -> Expr {
    let ei = cx.e(e);
    if !cx.first("NpAbsPre", &[n, c, ei]) {
        return expr::abstract_prefix(n, c, e);
    }
    match n {
        // `| 0, _, e => e`
        0 => {
            cx.row("np-shift-abspre-zero", &[("e", ei), ("c", c)]);
            e.clone()
        }
        // `| k + 1, c, e => abstractPrefix k (c + 1) (e.abstract1 k c)`
        _ => {
            let e2 = abs1(cx, e, n - 1, c);
            let out = abs_pre_structural(cx, n - 1, add(c, 1), &e2);
            let (e2i, oi) = (cx.e(&e2), cx.e(&out));
            cx.row(
                "np-shift-abspre-step",
                &[("e", ei), ("e_prime", e2i), ("out", oi), ("c", c), ("n", n)],
            );
            out
        }
    }
}
