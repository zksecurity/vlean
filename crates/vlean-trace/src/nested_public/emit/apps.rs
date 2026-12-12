//! The `apps` rows (`docs/nested-public/apps.json`, `docs/nested-public/contract.md` §1.2):
//! free-variable and whole-application replacements, one row per case of con-leche's function,
//! recursing over the stored term. Every fact is derived once ([`Cx::first`]); each function
//! returns con-leche's result. Name lists (`names`) are arrays of constants, given as their terms.

use vlean_conleche::expr::{self, Expr};
use vlean_conleche::level::Level;
use vlean_conleche::positivity;
use vlean_conleche::{add, len, Name, Nat};

use super::cx::Cx;
use super::shift::{congruence, Rep};
use super::sink::Id;
use super::{level, main, tele};

/// Whether this module emits the family's rows (rather than stating its facts).
pub const EMITS: bool = true;

/// The family's roots among the certificate's judgments.
pub fn roots(_: &mut Cx) {}

/// The leaf kind of `e` as the rules name it, `None` for a compound term.
fn leaf(e: &Expr) -> Option<&'static str> {
    super::shift::leaf(e)
}

/// A row `rule` with the `fixed` fields and `e`.
fn same(cx: &mut Cx, rule: &str, fixed: &[(&str, u64)], e: Id) {
    let mut fields = fixed.to_vec();
    fields.push(("e", e));
    cx.row(rule, &fields);
}

/// The compound case `{prefix}-{app,lam,pi,let,proj}`: every child mapped by `walk`, no binder
/// shifting the map.
fn compound(
    cx: &mut Cx,
    prefix: &str,
    fixed: &[(&str, u64)],
    e: &Expr,
    walk: &mut dyn FnMut(&mut Cx, &Expr) -> Expr,
) -> Expr {
    congruence(
        cx,
        prefix,
        fixed,
        e,
        ("h", "body"),
        (Rep::Judged, Rep::Judged),
        &mut |cx, x, _| walk(cx, x),
    )
}

/// The name of the constant `e`.
fn const_name(e: &Expr) -> Name {
    match e {
        Expr::Const(n, _) => *n,
        _ => panic!("a name list entry that is not a constant"),
    }
}

/// `Member(c, block) = bit` of the main catalog (`ind-member-nil`, `ind-member-snoc`, `docs/rules.md`
/// §1) over the constants `block`; returns `bit`.
pub fn member(cx: &mut Cx, c: Name, block: &[Expr]) -> bool {
    let slot = cx.slot(c);
    let ids: Vec<Id> = block.iter().map(|x| cx.e(x)).collect();
    let nil = cx.ea(&[]);
    cx.row("ind-member-nil", &[("block", nil), ("c", slot)]);
    let mut bit = false;
    for j in 0..ids.len() {
        let t = const_name(&block[j]);
        let inner = bit;
        bit = bit || t == c;
        let (p, a, ts) = (cx.ea(&ids[..j]), cx.ea(&ids[..=j]), cx.slot(t));
        cx.row(
            "ind-member-snoc",
            &[
                ("entry", ids[j]),
                ("block", a),
                ("p", p),
                ("bit", u64::from(bit)),
                ("inner", u64::from(inner)),
                ("c", slot),
                ("t", ts),
            ],
        );
    }
    bit
}

/// `names.findIdx? (· == c) = some m`: the fields `entry` (`Get(names, m)`) and `pre`
/// (`NpTake(names, m)`, in which `c` is not a member).
fn find_idx(cx: &mut Cx, names: &[Expr], m: usize) -> (Id, Id) {
    let ids: Vec<Id> = names.iter().map(|x| cx.e(x)).collect();
    let entry = main::get(cx, &ids, m);
    let pre = tele::take(cx, &ids, len(m));
    assert!(!member(cx, const_name(&names[m]), &names[..m]));
    (entry, pre)
}

/// `NpRepF(e, f, out)`: `out = e.replaceFVars f'` with `f' i = f[i]` unless `i ≥ |f|` or `f[i]` is
/// `bvar 0` (`Kernel/Inductives/Positivity.lean:482`).
pub fn rep_f(cx: &mut Cx, e: &Expr, f: &[Expr]) -> Expr {
    let at = |i: Nat| -> Option<Expr> {
        let x = f.get(usize::try_from(i).ok()?)?;
        (*x != expr::bvar(0)).then(|| x.clone())
    };
    let out = expr::replace_fvars(&at, e);
    let (ei, fi) = (cx.e(e), cx.es(f));
    if !cx.first("NpRepF", &[ei, fi]) {
        return out;
    }
    let fixed = [("f", fi)];
    match e {
        // `| .fvar i ty => (f i).getD (.fvar i ty)`
        Expr::FVar(i, _) => match usize::try_from(*i).ok().filter(|k| *k < f.len()) {
            Some(k) => {
                let ids: Vec<Id> = f.iter().map(|x| cx.e(x)).collect();
                let x = main::get(cx, &ids, k);
                let rule = if f[k] == expr::bvar(0) {
                    "np-apps-repf-keep"
                } else {
                    "np-apps-repf-hit"
                };
                cx.row(rule, &[("e", ei), ("x", x), ("f", fi), ("i", *i)]);
            }
            None => cx.row("np-apps-repf-high", &[("e", ei), ("f", fi), ("i", *i)]),
        },
        // `| .bvar i`, `| .sort u`, `| .const n us`, `| .lit l`: the input
        _ if leaf(e).is_some() => same(
            cx,
            &format!("np-apps-repf-{}", leaf(e).unwrap()),
            &fixed,
            ei,
        ),
        _ => {
            compound(cx, "np-apps-repf", &fixed, e, &mut |cx, x| rep_f(cx, x, f));
        }
    }
    out
}

/// `NpErase(e, out)`: `out = e.eraseFVarTys` (`Kernel/Inductives/RecCheck.lean:134`), by the cases
/// of `replaceFVars`.
pub fn erase(cx: &mut Cx, e: &Expr) -> Expr {
    let out = expr::erase_fvar_tys(e);
    let ei = cx.e(e);
    if !cx.first("NpErase", &[ei]) {
        return out;
    }
    match e {
        // `| .fvar i ty => (f i).getD (.fvar i ty)`, `f i = some (.fvar i (.sort .zero))`
        Expr::FVar(i, _) => {
            let s = expr::sort0();
            let (oi, si, l) = (cx.e(&out), cx.e(&s), cx.l(&Level::Zero));
            cx.row(
                "np-apps-erase-fvar",
                &[("e", ei), ("out", oi), ("s", si), ("l", l), ("i", *i)],
            );
        }
        _ if leaf(e).is_some() => same(cx, &format!("np-apps-erase-{}", leaf(e).unwrap()), &[], ei),
        _ => {
            compound(cx, "np-apps-erase", &[], e, &mut |cx, x| erase(cx, x));
        }
    }
    out
}

/// `NpPhApp(e, b, n, ok, c, us)`: `phApp? b e n` (`Kernel/Inductives/Positivity.lean:530`), `none`
/// as `ok = c = us = 0`.
pub fn ph_app(cx: &mut Cx, e: &Expr, b: Nat, n: Nat) -> Option<(Name, Vec<Level>)> {
    let out = positivity::ph_app(b, e, n);
    let ei = cx.e(e);
    if !cx.first("NpPhApp", &[ei, b, n]) {
        return out;
    }
    match (e, n) {
        // `| .const c us, 0 => some (c, us)`
        (Expr::Const(c, us), 0) => {
            let (usi, slot) = (cx.ls(us), cx.slot(*c));
            cx.row(
                "np-apps-phapp-const",
                &[("e", ei), ("us", usi), ("c", slot), ("b", b)],
            );
        }
        (Expr::App(f, x), _) if n > 0 => {
            let (fi, xi, k) = (cx.e(f), cx.e(x), n - 1);
            match &**x {
                // `| .app f (.fvar j _), n + 1 => if j = b + n then phApp? b f n`
                Expr::FVar(j, _) if *j == add(b, k) => {
                    let inner = ph_app(cx, f, b, k);
                    let (ok, slot, usi) = match &inner {
                        Some((c, us)) => (1, cx.slot(*c), cx.ls(us)),
                        None => (0, 0, 0),
                    };
                    cx.row(
                        "np-apps-phapp-step",
                        &[
                            ("e", ei),
                            ("f", fi),
                            ("x", xi),
                            ("b", b),
                            ("c", slot),
                            ("k", k),
                            ("ok", ok),
                            ("us", usi),
                        ],
                    );
                }
                // `… else none`
                Expr::FVar(j, _) => cx.row(
                    "np-apps-phapp-badidx",
                    &[
                        ("e", ei),
                        ("f", fi),
                        ("x", xi),
                        ("b", b),
                        ("j", *j),
                        ("k", k),
                    ],
                ),
                // `| _, _ => none`: the argument is not a free variable
                _ => cx.row(
                    "np-apps-phapp-badkind",
                    &[("e", ei), ("f", fi), ("x", xi), ("b", b), ("k", k)],
                ),
            }
        }
        // `| _, _ => none`: an application at `0`
        (Expr::App(..), _) => cx.row("np-apps-phapp-zero", &[("e", ei), ("b", b)]),
        // `| _, _ => none`: a constant at `n + 1`
        (Expr::Const(..), _) => {
            cx.row("np-apps-phapp-constn", &[("e", ei), ("b", b), ("k", n - 1)])
        }
        // `| _, _ => none`: any other term
        _ => cx.row("np-apps-phapp-other", &[("e", ei), ("b", b), ("n", n)]),
    }
    out
}

/// `NpRepApps(e, names, us, b, n, out)`: `out = e.replaceApps (nestCanonSub names us n) b n`
/// (`Kernel/Inductives/Positivity.lean:545`, `nestCanonSub` `:565`), `names` the constants.
pub fn rep_apps(cx: &mut Cx, e: &Expr, names: &[Expr], us: &[Level], b: Nat, n: Nat) -> Expr {
    let ns: Vec<Name> = names.iter().map(const_name).collect();
    let sub = positivity::nest_canon_sub(&ns, us, n);
    let out = positivity::replace_apps(&sub, b, n, e);
    let (ei, namesi, usi) = (cx.e(e), cx.es(names), cx.ls(us));
    if !cx.first("NpRepApps", &[ei, namesi, usi, b, n]) {
        return out;
    }
    let fixed = [("names", namesi), ("us", usi), ("b", b), ("n", n)];
    match e {
        Expr::App(..) | Expr::Const(..) => {
            let shape = if matches!(e, Expr::App(..)) {
                "app"
            } else {
                "const"
            };
            let mut fields = fixed.to_vec();
            fields.push(("e", ei));
            // `appHole?`: `phApp? b e n`, then `nestCanonSub`
            let hole = match ph_app(cx, e, b, n) {
                None => "nophapp",
                Some((c, v)) => {
                    let slot = cx.slot(c);
                    fields.push(("c", slot));
                    if v != us {
                        // `v == us` fails
                        level::lv_neq_a(cx, &v, us);
                        fields.push(("v", cx.ls(&v)));
                        "levels"
                    } else if let Some(m) = ns.iter().position(|x| *x == c) {
                        // `names.findIdx? (· == c) = some m`: `fvar (n + m) (sort zero)`
                        let (entry, pre) = find_idx(cx, names, m);
                        let s = expr::sort0();
                        let (oi, si, l) = (cx.e(&out), cx.e(&s), cx.l(&Level::Zero));
                        fields.extend([
                            ("entry", entry),
                            ("pre", pre),
                            ("out", oi),
                            ("s", si),
                            ("l", l),
                            ("m", len(m)),
                        ]);
                        "hit"
                    } else {
                        // `findIdx? = none`
                        assert!(!member(cx, c, names));
                        "member"
                    }
                }
            };
            if hole != "hit" {
                if let Expr::App(h, a) = e {
                    let h2 = rep_apps(cx, h, names, us, b, n);
                    let a2 = rep_apps(cx, a, names, us, b, n);
                    let ids = [cx.e(h), cx.e(a), cx.e(&h2), cx.e(&a2), cx.e(&out)];
                    fields.extend([
                        ("h", ids[0]),
                        ("a", ids[1]),
                        ("h_prime", ids[2]),
                        ("a_prime", ids[3]),
                        ("out", ids[4]),
                    ]);
                }
            }
            cx.row(&format!("np-apps-repapps-{shape}-{hole}"), &fields);
        }
        // `| .bvar i`, `| .fvar i ty`, `| .sort u`, `| .lit l`: the input
        _ if leaf(e).is_some() => same(
            cx,
            &format!("np-apps-repapps-{}", leaf(e).unwrap()),
            &fixed,
            ei,
        ),
        // `| .lam t body`, `| .forallE t body`, `| .letE t v body`, `| .proj s i x`
        _ => {
            compound(cx, "np-apps-repapps", &fixed, e, &mut |cx, x| {
                rep_apps(cx, x, names, us, b, n)
            });
        }
    }
    out
}

/// `NpRepConst(e, names, us, holes, out)`: `out = targetAbs names us holes e`
/// (`Kernel/Inductives/RecCheck.lean:68`), `names` the constants.
pub fn rep_const(cx: &mut Cx, e: &Expr, names: &[Expr], us: &[Level], holes: &[Expr]) -> Expr {
    let ns: Vec<Name> = names.iter().map(const_name).collect();
    let out = vlean_conleche::classes::target_abs(&ns, us, holes, e);
    let (ei, namesi, usi, holesi) = (cx.e(e), cx.es(names), cx.ls(us), cx.es(holes));
    if !cx.first("NpRepConst", &[ei, namesi, usi, holesi]) {
        return out;
    }
    let fixed = [("names", namesi), ("us", usi), ("holes", holesi)];
    match e {
        // `| e@(.const n us) => if us == lvls then match names.findIdx? (· == n) with
        // | some t => holes.getD t e | none => e else e`
        Expr::Const(c, v) => {
            let mut fields = fixed.to_vec();
            fields.push(("e", ei));
            let rule = if v != us {
                level::lv_neq_a(cx, v, us);
                fields.push(("v", cx.ls(v)));
                "miss-levels"
            } else {
                fields.push(("c", cx.slot(*c)));
                match ns.iter().position(|x| x == c) {
                    Some(t) => {
                        let (entry, pre) = find_idx(cx, names, t);
                        fields.extend([("entry", entry), ("pre", pre), ("t", len(t))]);
                        if t < holes.len() {
                            let ids: Vec<Id> = holes.iter().map(|x| cx.e(x)).collect();
                            let oi = main::get(cx, &ids, t);
                            fields.push(("out", oi));
                            "hit"
                        } else {
                            "miss-range"
                        }
                    }
                    None => {
                        assert!(!member(cx, *c, names));
                        "miss-member"
                    }
                }
            };
            cx.row(&format!("np-apps-repconst-{rule}"), &fields);
        }
        _ if leaf(e).is_some() => same(
            cx,
            &format!("np-apps-repconst-{}", leaf(e).unwrap()),
            &fixed,
            ei,
        ),
        _ => {
            compound(cx, "np-apps-repconst", &fixed, e, &mut |cx, x| {
                rep_const(cx, x, names, us, holes)
            });
        }
    }
    out
}
