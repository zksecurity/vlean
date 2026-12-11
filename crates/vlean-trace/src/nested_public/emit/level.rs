//! The `level` rows (`docs/nested-public/level.json`): con-leche's level functions
//! (`Kernel/Level.lean`), structural disequality of levels and level lists (`Level.decEq`,
//! `List.hasDecEq`), `LConcat` and `Expr.lvlEq`.
//!
//! Each function emits one row per call of the function it ports, in the source's case order,
//! recursing as the source recurses, and returns the call's result. The result of every call of a
//! con-leche function is the mirror's (`vlean_conleche::level`), checked call by call: the case
//! taken and the premises read are the source's, the value is the mirror's. Judged levels are in
//! A2 ([`Cx::l`]); `LConcat`, `NpLSubst` and `NpLSubstA` take store ids, as their readers hold
//! them.

use vlean_conleche::expr::{self, Expr};
use vlean_conleche::level::{self, Level};
use vlean_conleche::Name;

use super::cx::Cx;
use super::sink::Id;

/// Whether this module emits the family's rows (rather than stating its facts).
pub const EMITS: bool = true;

/// The family's roots among the certificate's judgments: none, every level fact is read by
/// another family's row.
pub fn roots(_: &mut Cx) {}

/// The `Option Bool` code of `docs/nested-public/contract.md` §0: 0 none, 1 some false, 2 some
/// true.
pub fn code(x: Option<bool>) -> u64 {
    match x {
        None => 0,
        Some(false) => 1,
        Some(true) => 2,
    }
}

/// The offset of the `Int` encoding (`docs/nested-public/contract.md` §0): `diff` is stored as
/// `diff + 2^20`.
const BIAS: i64 = 1 << 20;

/// The encoding of the `Int` `diff`.
fn int(diff: i64) -> u64 {
    assert!(diff.abs() < BIAS, "diff {diff} outside the Int encoding");
    (diff + BIAS) as u64
}

/// The A2 index of the judged universe name `p`.
fn a2_index(cx: &Cx, p: Name) -> u64 {
    cx.a2()
        .iter()
        .position(|n| *n == p)
        .unwrap_or_else(|| panic!("the universe name {p} is not judged")) as u64
}

// `isEquiv` and `isEquivList`.

/// `ClEq(l, r, res)`: `isEquiv l r = res` (`Kernel/Level.lean:164–167`).
pub fn cl_eq(cx: &mut Cx, l: &Level, r: &Level) -> Option<bool> {
    let (li, ri) = (cx.l(l), cx.l(r));
    let res = if l == r {
        // `if l == r then pure true`.
        cx.row("np-level-eq-id", &[("l", li), ("r", ri)]);
        Some(true)
    } else {
        let (ls, rs) = (cl_simp(cx, l), cl_simp(cx, r));
        let (lsi, rsi) = (cx.l(&ls), cx.l(&rs));
        if ls == rs {
            // `else if simplify l = simplify r then pure true`.
            cx.row("np-level-eq-simp", &[("l", li), ("r", ri), ("s", lsi)]);
            Some(true)
        } else {
            cl_neq(cx, &ls, &rs);
            // `else if ← leq l r then leq r l else pure false`.
            let first = cl_leq_top(cx, l, r);
            let (rule, res) = match first {
                Some(true) => ("np-level-eq-leq-t", cl_leq_top(cx, r, l)),
                _ => ("np-level-eq-leq-f", first),
            };
            let fields = [
                ("l", li),
                ("r", ri),
                ("ls", lsi),
                ("rs", rsi),
                ("res", code(res)),
            ];
            cx.row(rule, &fields);
            res
        }
    };
    assert_eq!(res, level::is_equiv(l, r), "isEquiv {l:?} {r:?}");
    res
}

/// `ClEqL(us, vs, 0, res)`: `isEquivList us vs = res` (`Kernel/Level.lean:171–175`).
pub fn cl_eq_l(cx: &mut Cx, us: &[Level], vs: &[Level]) -> Option<bool> {
    let (ui, vi) = (cx.ls(us), cx.ls(vs));
    let res = eq_l_from(cx, us, vs, ui, vi, 0);
    assert_eq!(res, level::is_equiv_list(us, vs), "isEquivList");
    res
}

/// `ClEqL(us, vs, j, res)`: `isEquivList (us.drop j) (vs.drop j) = res`.
fn eq_l_from(cx: &mut Cx, us: &[Level], vs: &[Level], ui: Id, vi: Id, j: usize) -> Option<bool> {
    let key = [("us", ui), ("vs", vi), ("j", j as u64)];
    match (us.get(j), vs.get(j)) {
        // `| [], [] => some true`.
        (None, None) => {
            cx.row("np-level-eql-both-end", &key);
            Some(true)
        }
        // `| l :: ls, r :: rs => do if ← isEquiv l r then isEquivList ls rs else pure false`.
        (Some(a), Some(b)) => {
            let uids: Vec<Id> = us.iter().map(|u| cx.l(u)).collect();
            let vids: Vec<Id> = vs.iter().map(|v| cx.l(v)).collect();
            let ai = lget(cx, &uids, j);
            let bi = lget(cx, &vids, j);
            let head = cl_eq(cx, a, b);
            let (rule, res) = match head {
                Some(true) => ("np-level-eql-step-t", eq_l_from(cx, us, vs, ui, vi, j + 1)),
                _ => ("np-level-eql-step-stop", head),
            };
            let mut fields = key.to_vec();
            fields.extend([("a", ai), ("b", bi), ("res", code(res))]);
            cx.row(rule, &fields);
            res
        }
        // `| _, _ => some false`: `side` 0 when `us` ended, 1 when `vs` did.
        (a, _) => {
            let mut fields = key.to_vec();
            fields.push(("side", u64::from(a.is_some())));
            cx.row("np-level-eql-one-end", &fields);
            Some(false)
        }
    }
}

/// `LGet(xs, i) = xs[i]` on a level array: `lget-last` at the prefix ending in `xs[i]`, then one
/// `lget-prev` per later entry (`docs/rules.md:130–131`).
pub fn lget(cx: &mut Cx, xs: &[Id], i: usize) -> Id {
    let e = xs[i];
    let p = cx.la(&xs[..i]);
    let a = cx.la(&xs[..=i]);
    cx.row(
        "lget-last",
        &[("a", a), ("p", p), ("e", e), ("i", i as u64)],
    );
    for j in i + 1..xs.len() {
        let p = cx.la(&xs[..j]);
        let a = cx.la(&xs[..=j]);
        cx.row(
            "lget-prev",
            &[
                ("a", a),
                ("p", p),
                ("e", e),
                ("tail", xs[j]),
                ("i", i as u64),
            ],
        );
    }
    e
}

// `leq` and `leqCore`.

/// `ClLeqTop(l, r, res)`: `leq l r = leqCore defaultFuel (simplify l) (simplify r) 0`
/// (`Kernel/Level.lean:145–146`).
pub fn cl_leq_top(cx: &mut Cx, l: &Level, r: &Level) -> Option<bool> {
    let (ls, rs) = (cl_simp(cx, l), cl_simp(cx, r));
    let res = cl_leq(cx, level::DEFAULT_FUEL, &ls, &rs, 0);
    let fields = [
        ("l", cx.l(l)),
        ("r", cx.l(r)),
        ("ls", cx.l(&ls)),
        ("rs", cx.l(&rs)),
        ("res", code(res)),
    ];
    cx.row("np-level-leqtop", &fields);
    assert_eq!(res, level::leq(l, r), "leq {l:?} {r:?}");
    res
}

/// `ClLeq(f, l, r, diff, res)`: `leqCore f l r diff = res` (`Kernel/Level.lean:87–125`), one row
/// per call, the case of `leqCore`, `rest` or `imaxRules` that the call takes.
pub fn cl_leq(cx: &mut Cx, f: u64, l: &Level, r: &Level, diff: i64) -> Option<bool> {
    use Level::{IMax, Max, Param, Succ, Zero};
    let (li, ri, d) = (cx.l(l), cx.l(r), int(diff));
    // `| 0 => none`.
    if f == 0 {
        cx.row("np-level-leq-fuel0", &[("l", li), ("r", ri), ("diff", d)]);
        return None;
    }
    let fuel = f - 1;
    let mut fields = vec![("f", f), ("l", li), ("r", ri), ("diff", d)];
    let leq = |cx: &mut Cx, a: &Level, b: &Level, diff| cl_leq(cx, fuel, a, b, diff);
    let (rule, res): (&str, Option<bool>) = if *l == Zero && diff >= 0 {
        ("np-level-leq-ztrue", Some(true))
    } else if *r == Zero && diff < 0 {
        ("np-level-leq-zfalse", Some(false))
    } else {
        // `rest fuel l r diff`.
        match (l, r) {
            (Param(a), Param(x)) => {
                let res = Some(a == x && diff >= 0);
                fields.push(("res", code(res)));
                ("np-level-leq-pp", res)
            }
            (Param(_), Zero) => ("np-level-leq-pz", Some(false)),
            (Zero, Param(_)) => {
                let res = Some(diff >= 0);
                fields.push(("res", code(res)));
                ("np-level-leq-zp", res)
            }
            (Succ(s), _) => {
                let res = leq(cx, s, r, diff - 1);
                fields.push(("res", code(res)));
                ("np-level-leq-succl", res)
            }
            (_, Succ(s)) => {
                let res = leq(cx, l, s, diff + 1);
                fields.push(("res", code(res)));
                ("np-level-leq-succr", res)
            }
            (Max(a, b), _) => match leq(cx, a, r, diff) {
                Some(true) => {
                    let res = leq(cx, b, r, diff);
                    fields.push(("res", code(res)));
                    ("np-level-leq-maxl-t", res)
                }
                Some(false) => ("np-level-leq-maxl-f", Some(false)),
                None => ("np-level-leq-maxl-n", None),
            },
            (Param(_) | Zero, Max(x, y)) => {
                let p = matches!(l, Param(_));
                match leq(cx, l, x, diff) {
                    Some(true) => (
                        if p {
                            "np-level-leq-pmax-t"
                        } else {
                            "np-level-leq-zmax-t"
                        },
                        Some(true),
                    ),
                    Some(false) => {
                        let res = leq(cx, l, y, diff);
                        fields.push(("res", code(res)));
                        (
                            if p {
                                "np-level-leq-pmax-f"
                            } else {
                                "np-level-leq-zmax-f"
                            },
                            res,
                        )
                    }
                    None => (
                        if p {
                            "np-level-leq-pmax-n"
                        } else {
                            "np-level-leq-zmax-n"
                        },
                        None,
                    ),
                }
            }
            _ => {
                // `| _, _ => match l, r with | .imax a b, .imax x y => if a == x && b == y &&
                // diff ≥ 0 then some true else imaxRules … | _, _ => imaxRules …`.
                let w = match (l, r) {
                    (IMax(a, b), IMax(x, y)) => {
                        if a == x && b == y && diff >= 0 {
                            cx.row("np-level-leq-imaxeq", &fields);
                            let res = Some(true);
                            assert_eq!(res, level::leq_core(f, l, r, diff));
                            return res;
                        }
                        // The first conjunct that fails.
                        if a != x {
                            cl_neq(cx, a, x);
                            1
                        } else if b != y {
                            cl_neq(cx, b, y);
                            2
                        } else {
                            3
                        }
                    }
                    _ => 0,
                };
                fields.push(("w", w));
                imax_rules(cx, fuel, l, r, diff, &mut fields)
            }
        }
    };
    cx.row(rule, &fields);
    assert_eq!(
        res,
        level::leq_core(f, l, r, diff),
        "leqCore {f} {l:?} {r:?} {diff}"
    );
    res
}

/// `imaxRules fuel l r diff` (`Kernel/Level.lean:114–125`): the rule of the first case that
/// applies and the result, with its fields appended to `fields`.
fn imax_rules(
    cx: &mut Cx,
    fuel: u64,
    l: &Level,
    r: &Level,
    diff: i64,
    fields: &mut Vec<(&'static str, u64)>,
) -> (&'static str, Option<bool>) {
    use Level::{IMax, Max, Param};
    // `| .imax _ (.param p), _ => byCases fuel p l r diff`.
    if let IMax(_, b) = l {
        if let Param(p) = **b {
            let res = cl_by_cases(cx, fuel, p, l, r, diff);
            fields.push(("res", code(res)));
            return ("np-level-leq-ir-pl", res);
        }
    }
    // `| _, .imax _ (.param p) => byCases fuel p l r diff`.
    if let IMax(_, b) = r {
        if let Param(p) = **b {
            let res = cl_by_cases(cx, fuel, p, l, r, diff);
            fields.push(("res", code(res)));
            return ("np-level-leq-ir-pr", res);
        }
    }
    if let IMax(a, b) = l {
        // `| .imax a (.imax x y), _ => leqCore fuel (.max (.imax a y) (.imax x y)) r diff`.
        if let IMax(x, y) = &**b {
            let l2 = level::max(
                level::imax((**a).clone(), (**y).clone()),
                level::imax((**x).clone(), (**y).clone()),
            );
            let res = cl_leq(cx, fuel, &l2, r, diff);
            let l2 = cx.l(&l2);
            fields.extend([("res", code(res)), ("l2", l2)]);
            return ("np-level-leq-ir-ii", res);
        }
        // `| .imax a (.max x y), _ => leqCore fuel (simplify (.max (.imax a x) (.imax a y))) r
        // diff`.
        if let Max(x, y) = &**b {
            let m = level::max(
                level::imax((**a).clone(), (**x).clone()),
                level::imax((**a).clone(), (**y).clone()),
            );
            let ms = cl_simp(cx, &m);
            let res = cl_leq(cx, fuel, &ms, r, diff);
            let (m, ms) = (cx.l(&m), cx.l(&ms));
            fields.extend([("res", code(res)), ("m", m), ("ms", ms)]);
            return ("np-level-leq-ir-im", res);
        }
    }
    if let IMax(x, b) = r {
        // `| _, .imax x (.imax j k) => leqCore fuel l (.max (.imax x k) (.imax j k)) diff`.
        if let IMax(j, k) = &**b {
            let r2 = level::max(
                level::imax((**x).clone(), (**k).clone()),
                level::imax((**j).clone(), (**k).clone()),
            );
            let res = cl_leq(cx, fuel, l, &r2, diff);
            let r2 = cx.l(&r2);
            fields.extend([("res", code(res)), ("r2", r2)]);
            return ("np-level-leq-ir-rii", res);
        }
        // `| _, .imax x (.max j k) => leqCore fuel l (simplify (.max (.imax x j) (.imax x k)))
        // diff`.
        if let Max(j, k) = &**b {
            let m = level::max(
                level::imax((**x).clone(), (**j).clone()),
                level::imax((**x).clone(), (**k).clone()),
            );
            let ms = cl_simp(cx, &m);
            let res = cl_leq(cx, fuel, l, &ms, diff);
            let (m, ms) = (cx.l(&m), cx.l(&ms));
            fields.extend([("res", code(res)), ("m", m), ("ms", ms)]);
            return ("np-level-leq-ir-rim", res);
        }
    }
    // `| _, _ => none`.
    ("np-level-leq-ir-none", None)
}

/// `ClByCases(f, p, l, r, diff, res)`: `byCases f p l r diff = res` (`Kernel/Level.lean:128–135`);
/// both calls of `leqCore` run at `f`.
pub fn cl_by_cases(cx: &mut Cx, f: u64, p: Name, l: &Level, r: &Level, diff: i64) -> Option<bool> {
    let z = Level::Zero;
    let (l0, r0) = (l_subst1(cx, l, p, &z), l_subst1(cx, r, p, &z));
    let (ls0, rs0) = (cl_simp(cx, &l0), cl_simp(cx, &r0));
    let first = cl_leq(cx, f, &ls0, &rs0, diff);
    let mut fields = vec![
        ("f", f),
        ("p", a2_index(cx, p)),
        ("l", cx.l(l)),
        ("r", cx.l(r)),
        ("diff", int(diff)),
        ("res", 0),
        ("z", cx.l(&z)),
        ("l0", cx.l(&l0)),
        ("r0", cx.l(&r0)),
        ("ls0", cx.l(&ls0)),
        ("rs0", cx.l(&rs0)),
    ];
    let (rule, res) = if first == Some(true) {
        let sp = level::succ(level::param(p));
        let (l1, r1) = (l_subst1(cx, l, p, &sp), l_subst1(cx, r, p, &sp));
        let (ls1, rs1) = (cl_simp(cx, &l1), cl_simp(cx, &r1));
        let res = cl_leq(cx, f, &ls1, &rs1, diff);
        for (k, x) in [
            ("sp", &sp),
            ("l1", &l1),
            ("r1", &r1),
            ("ls1", &ls1),
            ("rs1", &rs1),
        ] {
            let id = cx.l(x);
            fields.push((k, id));
        }
        ("np-level-bc-second", res)
    } else {
        ("np-level-bc-first-stop", first)
    };
    fields[5].1 = code(res);
    cx.row(rule, &fields);
    assert_eq!(res, level::by_cases(f, p, l, r, diff), "byCases");
    res
}

// `simplify` and `combining`.

/// `ClSimp(l, out)`: `out = simplify l` (`Kernel/Level.lean:70–82`).
pub fn cl_simp(cx: &mut Cx, l: &Level) -> Level {
    use Level::{IMax, Max, Param, Succ, Zero};
    let li = cx.l(l);
    let out = match l {
        Zero => {
            cx.row("np-level-simp-zero", &[("l", li), ("out", li)]);
            Zero
        }
        Param(_) => {
            cx.row("np-level-simp-param", &[("l", li), ("out", li)]);
            l.clone()
        }
        Succ(a) => {
            let out = level::succ(cl_simp(cx, a));
            let oi = cx.l(&out);
            cx.row("np-level-simp-succ", &[("l", li), ("out", oi)]);
            out
        }
        Max(a, b) => {
            let (xs, ys) = (cl_simp(cx, a), cl_simp(cx, b));
            let out = cl_comb(cx, &xs, &ys);
            let fields = [
                ("l", li),
                ("xs", cx.l(&xs)),
                ("ys", cx.l(&ys)),
                ("out", cx.l(&out)),
            ];
            cx.row("np-level-simp-max", &fields);
            out
        }
        IMax(a, b) => {
            let (ls, rs) = (cl_simp(cx, a), cl_simp(cx, b));
            let (lsi, rsi) = (cx.l(&ls), cx.l(&rs));
            let mut fields = vec![("l", li), ("ls", lsi), ("rs", rsi)];
            // `if ls = .zero || ls = .succ .zero then rs else match rs with …`.
            let (rule, out) = if ls == Zero {
                ("np-level-simp-imax-z", rs)
            } else if ls == level::succ(Zero) {
                ("np-level-simp-imax-one", rs)
            } else {
                let (rule, out) = match rs {
                    Zero => ("np-level-simp-imax-rz", Zero),
                    Succ(_) => ("np-level-simp-imax-rsucc", cl_comb(cx, &ls, &rs)),
                    _ => ("np-level-simp-imax-keep", level::imax(ls, rs)),
                };
                let oi = cx.l(&out);
                fields.push(("out", oi));
                (rule, out)
            };
            cx.row(rule, &fields);
            out
        }
    };
    assert_eq!(out, level::simplify(l), "simplify {l:?}");
    out
}

/// `ClComb(a, b, out)`: `out = combining a b` (`Kernel/Level.lean:63–67`).
pub fn cl_comb(cx: &mut Cx, a: &Level, b: &Level) -> Level {
    use Level::{Succ, Zero};
    let (ai, bi) = (cx.l(a), cx.l(b));
    let out = match (a, b) {
        (Zero, _) => {
            cx.row("np-level-comb-zl", &[("a", ai), ("b", bi)]);
            b.clone()
        }
        (_, Zero) => {
            cx.row("np-level-comb-zr", &[("a", ai), ("b", bi)]);
            a.clone()
        }
        (Succ(x), Succ(y)) => {
            let out = level::succ(cl_comb(cx, x, y));
            let oi = cx.l(&out);
            cx.row("np-level-comb-succ", &[("a", ai), ("b", bi), ("out", oi)]);
            out
        }
        _ => {
            let out = level::max(a.clone(), b.clone());
            let oi = cx.l(&out);
            cx.row("np-level-comb-max", &[("a", ai), ("b", bi), ("out", oi)]);
            out
        }
    };
    assert_eq!(out, level::combining(a.clone(), b.clone()), "combining");
    out
}

// Substitution.

/// `NpLSubst1(l, p, v, out)`: `out = Level.subst [param p] [v] l` (`Kernel/Level.lean:33–42`), on
/// judged levels.
pub fn l_subst1(cx: &mut Cx, l: &Level, p: Name, v: &Level) -> Level {
    use Level::{IMax, Max, Param, Succ, Zero};
    let (li, pi, vi) = (cx.l(l), a2_index(cx, p), cx.l(v));
    let key = [("l", li), ("p", pi), ("v", vi)];
    let (rule, out) = match l {
        Zero => ("np-level-subst1-zero", Zero),
        Succ(a) => ("np-level-subst1-succ", level::succ(l_subst1(cx, a, p, v))),
        Max(a, b) => (
            "np-level-subst1-max",
            level::max(l_subst1(cx, a, p, v), l_subst1(cx, b, p, v)),
        ),
        IMax(a, b) => (
            "np-level-subst1-imax",
            level::imax(l_subst1(cx, a, p, v), l_subst1(cx, b, p, v)),
        ),
        Param(n) if *n == p => {
            cx.row("np-level-subst1-hit", &key);
            return v.clone();
        }
        Param(_) => ("np-level-subst1-keep", l.clone()),
    };
    let mut fields = key.to_vec();
    fields.push(("out", cx.l(&out)));
    cx.row(rule, &fields);
    assert_eq!(out, level::subst(&[p], std::slice::from_ref(v), l));
    out
}

/// `NpLSubst(l, us, out)`: `out = Level.subst ks us l` at the positional names `ks = [param 0, …]`
/// (`Kernel/Level.lean:33–42`): `l` names its universe parameters by their positions in `ps`, `us`
/// is an array of level ids. Returns the id of `out`.
pub fn l_subst(cx: &mut Cx, ps: &[Name], l: &Level, us: &[Id]) -> Id {
    use Level::{IMax, Max, Param, Succ, Zero};
    let (li, ui) = (cx.l_in(l, ps), cx.la(us));
    let (rule, out) = match l {
        Zero => ("np-level-subst-zero", li),
        Succ(a) => {
            let level = l_subst(cx, ps, a, us);
            (
                "np-level-subst-succ",
                cx.level_node(vlean_cert::LevelNode::Succ { level }),
            )
        }
        Max(a, b) => {
            let (left, right) = (l_subst(cx, ps, a, us), l_subst(cx, ps, b, us));
            (
                "np-level-subst-max",
                cx.level_node(vlean_cert::LevelNode::Max { left, right }),
            )
        }
        IMax(a, b) => {
            let (left, right) = (l_subst(cx, ps, a, us), l_subst(cx, ps, b, us));
            (
                "np-level-subst-imax",
                cx.level_node(vlean_cert::LevelNode::Imax { left, right }),
            )
        }
        Param(n) => {
            let i = ps.iter().position(|x| x == n).expect("a named parameter");
            if i < us.len() {
                ("np-level-subst-hit", lget(cx, us, i))
            } else {
                ("np-level-subst-keep", li)
            }
        }
    };
    cx.row(rule, &[("l", li), ("us", ui), ("out", out)]);
    out
}

/// `NpLSubstA(vs, us, out)`: `out = vs.map (Level.subst ks us)` (core `List.map`), `vs` as in
/// [`l_subst`]. Returns the id of `out`.
pub fn l_subst_a(cx: &mut Cx, ps: &[Name], vs: &[Level], us: &[Id]) -> Id {
    let out = subst_a_entries(cx, ps, vs, us);
    cx.la(&out)
}

/// [`l_subst_a`], returning the entries of `out`.
fn subst_a_entries(cx: &mut Cx, ps: &[Name], vs: &[Level], us: &[Id]) -> Vec<Id> {
    let ui = cx.la(us);
    let vids: Vec<Id> = vs.iter().map(|v| cx.l_in(v, ps)).collect();
    let vi = cx.la(&vids);
    let Some((a, rest)) = vs.split_first() else {
        // `| [] => []`.
        cx.row(
            "np-level-substa-nil",
            &[("vs", vi), ("us", ui), ("out", vi)],
        );
        return vec![];
    };
    // `| a :: as => f a :: map f as`.
    let a2 = l_subst(cx, ps, a, us);
    let rest2 = subst_a_entries(cx, ps, rest, us);
    let nil = cx.la(&[]);
    let (ai, single, rest_i) = (vids[0], cx.la(&vids[..1]), cx.la(&vids[1..]));
    lconcat(cx, &[ai], &vids[1..]);
    let (single2, rest2_i) = (cx.la(&[a2]), cx.la(&rest2));
    let out = lconcat(cx, &[a2], &rest2);
    cx.row(
        "np-level-substa-cons",
        &[
            ("vs", vi),
            ("us", ui),
            ("out", out),
            ("nil", nil),
            ("a", ai),
            ("single", single),
            ("rest", rest_i),
            ("a_prime", a2),
            ("single_prime", single2),
            ("rest_prime", rest2_i),
        ],
    );
    let mut entries = vec![a2];
    entries.extend(rest2);
    entries
}

/// `LConcat(a, b, out)`: `out = a ++ b` on level arrays, `lconcat-nil` at `b = nil`, then one
/// `lconcat-snoc` per entry of `b` (as `Concat`). Returns the id of `out`.
pub fn lconcat(cx: &mut Cx, a: &[Id], b: &[Id]) -> Id {
    let aa = cx.la(a);
    let nil = cx.la(&[]);
    cx.row("np-level-lconcat-nil", &[("a", aa), ("b", nil)]);
    let mut q = aa;
    for (j, &x) in b.iter().enumerate() {
        let bp = cx.la(&b[..j]);
        let bb = cx.la(&b[..=j]);
        let mut whole = a.to_vec();
        whole.extend_from_slice(&b[..=j]);
        let out = cx.la(&whole);
        cx.row(
            "np-level-lconcat-snoc",
            &[
                ("a", aa),
                ("b", bb),
                ("p", bp),
                ("q", q),
                ("out", out),
                ("x", x),
            ],
        );
        q = out;
    }
    q
}

// Structural disequality.

/// `ClNeq(l, r)`: `l ≠ r` structurally, by the `isFalse` case of `Level.decEq`
/// (`Kernel/Expr.lean:53–75`) that decides it.
pub fn cl_neq(cx: &mut Cx, l: &Level, r: &Level) {
    use Level::{IMax, Max, Param, Succ};
    assert_ne!(l, r, "ClNeq of equal levels");
    let rule = match (l, r) {
        (Param(_), Param(_)) => "np-level-neq-param",
        (Succ(a), Succ(x)) => {
            cl_neq(cx, a, x);
            "np-level-neq-succ"
        }
        (Max(a, b), Max(x, y)) | (IMax(a, b), IMax(x, y)) => {
            let max = matches!(l, Max(..));
            if a != x {
                cl_neq(cx, a, x);
                if max {
                    "np-level-neq-max-l"
                } else {
                    "np-level-neq-imax-l"
                }
            } else {
                cl_neq(cx, b, y);
                if max {
                    "np-level-neq-max-r"
                } else {
                    "np-level-neq-imax-r"
                }
            }
        }
        _ => "np-level-neq-kind",
    };
    let fields = [("l", cx.l(l)), ("r", cx.l(r))];
    cx.row(rule, &fields);
}

/// `NpLvNeqA(us, vs)`: `us ≠ vs` structurally, by the `isFalse` case of core `List.hasDecEq` that
/// decides it.
pub fn lv_neq_a(cx: &mut Cx, us: &[Level], vs: &[Level]) {
    assert_ne!(us, vs, "NpLvNeqA of equal lists");
    let (ui, vi) = (cx.ls(us), cx.ls(vs));
    let key = [("us", ui), ("vs", vi)];
    match (us.split_first(), vs.split_first()) {
        (None, _) => cx.row("np-level-lvneqa-nil-cons", &key),
        (_, None) => cx.row("np-level-lvneqa-cons-nil", &key),
        (Some((a, ru)), Some((b, rv))) => {
            let nil = cx.la(&[]);
            let (ai, bi) = (cx.l(a), cx.l(b));
            let (rui, rvi) = (cx.ls(ru), cx.ls(rv));
            let ru_ids: Vec<Id> = ru.iter().map(|x| cx.l(x)).collect();
            let rv_ids: Vec<Id> = rv.iter().map(|x| cx.l(x)).collect();
            lconcat(cx, &[ai], &ru_ids);
            lconcat(cx, &[bi], &rv_ids);
            let mut fields = key.to_vec();
            if a != b {
                cl_neq(cx, a, b);
                let (su, sv) = (cx.la(&[ai]), cx.la(&[bi]));
                fields.extend([
                    ("nil", nil),
                    ("a", ai),
                    ("b", bi),
                    ("su", su),
                    ("sv", sv),
                    ("ru", rui),
                    ("rv", rvi),
                ]);
                cx.row("np-level-lvneqa-head", &fields);
            } else {
                lv_neq_a(cx, ru, rv);
                let single = cx.la(&[ai]);
                fields.extend([
                    ("nil", nil),
                    ("a", ai),
                    ("single", single),
                    ("ru", rui),
                    ("rv", rvi),
                ]);
                cx.row("np-level-lvneqa-tail", &fields);
            }
        }
    }
}

// The rest of the family.

/// `ClNever(l, bit)`: `isNeverZero l = bit` (`Kernel/Level.lean:55–60`).
pub fn cl_never(cx: &mut Cx, l: &Level) -> bool {
    let bit = level::is_never_zero(l);
    let li = cx.l(l);
    cx.row("np-level-never", &[("l", li), ("bit", u64::from(bit))]);
    bit
}

/// `NpLvlEq(a, b)`: `Expr.lvlEq a b = true` (`Kernel/Inductives/IotaRead.lean:102–112`), on judged
/// terms, by the first disjunct that holds.
pub fn lvl_eq(cx: &mut Cx, a: &Expr, b: &Expr) {
    assert!(expr::lvl_eq(a, b), "NpLvlEq of terms that differ");
    let (ai, bi) = (cx.e(a), cx.e(b));
    let rule = if a == b {
        // `a == b ||`.
        "np-level-lvleq-id"
    } else {
        match (a, b) {
            (Expr::Sort(u), Expr::Sort(v)) => {
                assert_eq!(cl_eq(cx, u, v), Some(true));
                "np-level-lvleq-sort"
            }
            (Expr::Const(_, us), Expr::Const(_, vs)) => {
                assert_eq!(cl_eq_l(cx, us, vs), Some(true));
                "np-level-lvleq-const"
            }
            (Expr::App(f, x), Expr::App(g, y)) => {
                lvl_eq(cx, f, g);
                lvl_eq(cx, x, y);
                "np-level-lvleq-app"
            }
            (Expr::Lam(t, x), Expr::Lam(u, y)) => {
                lvl_eq(cx, t, u);
                lvl_eq(cx, x, y);
                "np-level-lvleq-lam"
            }
            (Expr::ForallE(t, x), Expr::ForallE(u, y)) => {
                lvl_eq(cx, t, u);
                lvl_eq(cx, x, y);
                "np-level-lvleq-pi"
            }
            (Expr::LetE(t, v, x), Expr::LetE(u, w, y)) => {
                lvl_eq(cx, t, u);
                lvl_eq(cx, v, w);
                lvl_eq(cx, x, y);
                "np-level-lvleq-let"
            }
            (Expr::Proj(_, _, x), Expr::Proj(_, _, y)) => {
                lvl_eq(cx, x, y);
                "np-level-lvleq-proj"
            }
            _ => unreachable!("lvlEq holds only by its arms"),
        }
    };
    cx.row(rule, &[("a", ai), ("b", bi)]);
}
