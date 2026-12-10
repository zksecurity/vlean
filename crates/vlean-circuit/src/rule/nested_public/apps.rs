//! The `apps` rules of the nested public certificate (`docs/nested-public/apps.md`): con-leche's
//! free-variable and whole-application replacements, one rule per case of the function (N2 §1.2).

use super::contract::{
    np_erase, np_lv_neq_a, np_ph_app, np_rep_apps, np_rep_const, np_rep_f, np_take, Fact,
};
use crate::air::{c, Bus, E};
use crate::rule::Rule;
use crate::store::*;

pub(super) fn build(r: &mut Rule<'_>, rule: &str) {
    let (relation, case) = rule
        .strip_prefix("np-apps-")
        .and_then(|rest| rest.split_once('-'))
        .unwrap_or_else(|| unreachable!("{rule} has no apps implementation"));
    match relation {
        "repf" => repf(r, case),
        "erase" => erase(r, case),
        "phapp" => phapp(r, case),
        "repapps" => repapps(r, case),
        "repconst" => repconst(r, case),
        _ => unreachable!("{rule} has no apps implementation"),
    }
}

/// The compound cases every replacement here shares (`.app`, `.lam`, `.forallE`, `.letE`,
/// `.proj`): `out` is `e`'s node with each child mapped by `fact` (no binder shifts the map).
fn compound<const N: usize>(r: &mut Rule<'_>, case: &str, fact: impl Fn(E, E) -> Fact<N>) {
    let (e, out) = (r.n("e"), r.n("out"));
    let kind = match case {
        "app" => APP,
        "lam" => LAM,
        "pi" => PI,
        "let" => LET,
        "proj" => PROJ,
        _ => unreachable!("{case} is not a compound case"),
    };
    let children: &[&str] = match kind {
        APP => &["h", "a"],
        LET => &["t", "x", "body"],
        PROJ => &["t"],
        _ => &["t", "body"],
    };
    let olds: Vec<E> = children.iter().map(|key| r.n(key)).collect();
    let news: Vec<E> = children
        .iter()
        .map(|key| r.n(&format!("{key}_prime")))
        .collect();
    if kind == PROJ {
        let [s, i, target] = r.ex(e.clone(), PROJ, &[]).fields;
        r.eq(target, olds[0].clone());
        r.ex(out.clone(), PROJ, &[s, i, news[0].clone()]);
    } else {
        r.ex(e.clone(), kind, &olds);
        r.ex(out.clone(), kind, &news);
    }
    for (old, new) in olds.into_iter().zip(news) {
        r.need_fact(fact(old, new));
    }
    r.give_fact(fact(e, out));
}

/// Constrain `x` to be `fvar(index, s)` with `s = sort l` and `l = zero`, all by record.
fn sort_zero_fvar(r: &mut Rule<'_>, x: E, index: E) {
    let (s, l) = (r.n("s"), r.n("l"));
    r.ex(x, FVAR, &[index, s.clone()]);
    r.ex(s, SORT, std::slice::from_ref(&l));
    r.lev(l, ZERO, &[]);
}

/// `Expr.replaceFVars f` (K17, con-leche `Kernel/Inductives/Positivity.lean:482`) at the array
/// `f`: `f i` is `f[i]`, none when `i ≥ |f|` or when `f[i]` is the sentinel `bvar 0` (N2 §1.2).
fn repf(r: &mut Rule<'_>, case: &str) {
    let f = r.n("f");
    let fact = |e, out| np_rep_f(e, f.clone(), out);
    let (e, out) = match case {
        // No free variable occurs in `e` (`fvb(e) = 0`), so every case returns its input: the
        // `.bvar`, `.sort`, `.const` and `.lit` cases, and any compound term by induction.
        "skip" => {
            let e = r.n("e");
            let node = expression(&mut r.s, &r.g, e.clone());
            r.eq(node.fvb, c(0));
            (e.clone(), e)
        }
        // `| .fvar i ty => (f i).getD (.fvar i ty)`, where `f i = some x`: `f[i]` is not the
        // sentinel.
        "hit" => {
            let [e, i, x] = ["e", "i", "x"].map(|key| r.n(key));
            r.ex(e.clone(), FVAR, std::slice::from_ref(&i));
            r.need(Bus::Get, [f.clone(), i, x.clone()]);
            let node = expression(&mut r.s, &r.g, x.clone());
            let bvar = r.s.is_zero(&r.g, node.kind - c(BVAR));
            let zero = r.s.is_zero(&r.g, node.fields[0].clone());
            let sentinel = r.s.and(bvar, zero);
            r.eq(sentinel, c(0));
            (e, x)
        }
        // The same case where `f i = none` because `f[i]` is the sentinel `bvar 0`.
        "keep" => {
            let [e, i, x] = ["e", "i", "x"].map(|key| r.n(key));
            r.ex(e.clone(), FVAR, std::slice::from_ref(&i));
            r.need(Bus::Get, [f.clone(), i, x.clone()]);
            r.ex(x, BVAR, &[c(0)]);
            (e.clone(), e)
        }
        // The same case where `f i = none` because `i ≥ |f|`.
        "high" => {
            let (e, i) = (r.n("e"), r.n("i"));
            r.ex(e.clone(), FVAR, std::slice::from_ref(&i));
            let [_, _, _, len, ..] = r.ea(f.clone());
            r.le(len, i);
            (e.clone(), e)
        }
        // `| .app a b`, `| .lam ty body`, `| .forallE ty body`, `| .letE ty v body`,
        // `| .proj s i e`: each child replaced.
        _ => return compound(r, case, fact),
    };
    r.give_fact(fact(e, out));
}

/// `Expr.eraseFVarTys e = e.replaceFVars fun i => some (.fvar i (.sort .zero))` (K18, con-leche
/// `Kernel/Inductives/RecCheck.lean:134`), by the cases of `replaceFVars`.
fn erase(r: &mut Rule<'_>, case: &str) {
    let e = r.n("e");
    let out = match case {
        // No free variable occurs in `e`, so `replaceFVars` returns its input.
        "skip" => {
            let node = expression(&mut r.s, &r.g, e.clone());
            r.eq(node.fvb, c(0));
            e.clone()
        }
        // `| .fvar i ty => (f i).getD (.fvar i ty)` with `f i = some (.fvar i (.sort .zero))`.
        "fvar" => {
            let (i, out) = (r.n("i"), r.n("out"));
            r.ex(e.clone(), FVAR, std::slice::from_ref(&i));
            sort_zero_fvar(r, out.clone(), i);
            out
        }
        _ => return compound(r, case, np_erase),
    };
    r.give_fact(np_erase(e, out));
}

/// `Expr.phApp? b e n` (K48, con-leche `Kernel/Inductives/Positivity.lean:530`). `none` is
/// `ok = 0` with `c = us = 0`.
fn phapp(r: &mut Rule<'_>, case: &str) {
    let (e, b) = (r.n("e"), r.n("b"));
    let none = [c(0), c(0), c(0)];
    let (n, [ok, slot, us]) = match case {
        // `| .const c us, 0 => some (c, us)`.
        "const" => {
            let (slot, us) = (r.n("c"), r.n("us"));
            r.ex(e.clone(), CONST, &[slot.clone(), us.clone()]);
            (c(0), [c(1), slot, us])
        }
        // `| .app f (.fvar j _), n + 1 => if j = b + n then phApp? b f n`.
        "step" => {
            let [k, f, x, ok, slot, us] = ["k", "f", "x", "ok", "c", "us"].map(|key| r.n(key));
            r.ex(e.clone(), APP, &[f.clone(), x.clone()]);
            r.ex(x, FVAR, &[b.clone() + k.clone()]);
            let result = [ok, slot, us];
            r.need_fact(np_ph_app(
                f,
                b.clone(),
                k.clone(),
                result[0].clone(),
                result[1].clone(),
                result[2].clone(),
            ));
            (k + c(1), result)
        }
        // `… else none`: `j ≠ b + n`.
        "badidx" => {
            let [k, f, x, j] = ["k", "f", "x", "j"].map(|key| r.n(key));
            r.ex(e.clone(), APP, &[f, x.clone()]);
            r.ex(x, FVAR, std::slice::from_ref(&j));
            let equal = r.s.is_zero(&r.g, j - b.clone() - k.clone());
            r.eq(equal, c(0));
            (k + c(1), none)
        }
        // `| _, _ => none`: an application at `n + 1` whose argument is not a free variable.
        "badkind" => {
            let [k, f, x] = ["k", "f", "x"].map(|key| r.n(key));
            r.ex(e.clone(), APP, &[f, x.clone()]);
            let node = expression(&mut r.s, &r.g, x);
            let fvar = r.s.is_zero(&r.g, node.kind - c(FVAR));
            r.eq(fvar, c(0));
            (k + c(1), none)
        }
        // `| _, _ => none`: an application at `0`.
        "zero" => {
            r.ex(e.clone(), APP, &[]);
            (c(0), none)
        }
        // `| _, _ => none`: a constant at `n + 1`.
        "constn" => {
            let k = r.n("k");
            r.ex(e.clone(), CONST, &[]);
            (k + c(1), none)
        }
        // `| _, _ => none`: neither a constant nor an application, at any `n`.
        "other" => {
            let n = r.n("n");
            let node = expression(&mut r.s, &r.g, e.clone());
            let constant = r.s.is_zero(&r.g, node.kind.clone() - c(CONST));
            r.eq(constant, c(0));
            let app = r.s.is_zero(&r.g, node.kind - c(APP));
            r.eq(app, c(0));
            (n, none)
        }
        _ => unreachable!("np-apps-phapp-{case} has no implementation"),
    };
    r.give_fact(np_ph_app(e, b, n, ok, slot, us));
}

/// `names.findIdx? (· == c) = some m`: `names[m]` is `const c _` and no entry before it is.
fn find_idx(r: &mut Rule<'_>, names: E, slot: E, m: E) {
    let (entry, pre) = (r.n("entry"), r.n("pre"));
    r.need(Bus::Get, [names.clone(), m.clone(), entry.clone()]);
    r.ex(entry, CONST, std::slice::from_ref(&slot));
    r.need_fact(np_take(names, m, pre.clone()));
    r.need(Bus::IndMember, [slot, pre, c(0)]);
}

/// The case of a term whose map returns its input.
fn identity(r: &mut Rule<'_>, case: &str) {
    let e = r.n("e");
    let node = expression(&mut r.s, &r.g, e);
    let kind = node.kind;
    match case {
        "bvar" => r.eq(kind, c(BVAR)),
        "fvar" => r.eq(kind, c(FVAR)),
        "sort" => r.eq(kind, c(SORT)),
        "lit" => {
            let literal = r.s.and(kind.clone() - c(NAT), kind - c(STR));
            r.eq(literal, c(0));
        }
        _ => unreachable!("{case} is not a leaf case"),
    }
}

/// `Expr.replaceApps (nestCanonSub names us n) b n e` (K49, con-leche
/// `Kernel/Inductives/Positivity.lean:545`; `nestCanonSub` K50 `:565`): `appHole?` reads
/// `phApp? b e n = some (c, v)`, then `nestCanonSub` gives `fvar (n + m) (sort zero)` when
/// `v == us` and `names.findIdx? (· == c) = some m`, and `none` otherwise.
fn repapps(r: &mut Rule<'_>, case: &str) {
    let [names, us, b, n] = ["names", "us", "b", "n"].map(|key| r.n(key));
    let fact = |e, out| np_rep_apps(e, names.clone(), us.clone(), b.clone(), n.clone(), out);
    let e = r.n("e");
    let (shape, hole) = case.split_once('-').unwrap_or((case, ""));
    let out = match (shape, hole) {
        // `| .app a x => (appHole? …).getD …` and `| .const c us => (appHole? …).getD …` where
        // the hole is `some`.
        ("app" | "const", "hit") => {
            let [slot, m, out] = ["c", "m", "out"].map(|key| r.n(key));
            r.ex(e.clone(), if shape == "app" { APP } else { CONST }, &[]);
            r.need_fact(np_ph_app(
                e.clone(),
                b.clone(),
                n.clone(),
                c(1),
                slot.clone(),
                us.clone(),
            ));
            find_idx(r, names.clone(), slot, m.clone());
            sort_zero_fvar(r, out.clone(), n.clone() + m);
            out
        }
        // The hole is `none`: `phApp? b e n = none`, or `v ≠ us` (structurally), or `c` is not
        // in `names`. The application is then rebuilt from its children's images and the
        // constant kept.
        ("app" | "const", _) => {
            let app = shape == "app";
            if app {
                let [h, a] = ["h", "a"].map(|key| r.n(key));
                r.ex(e.clone(), APP, &[h, a]);
            } else {
                r.ex(e.clone(), CONST, &[]);
            }
            match hole {
                "nophapp" => {
                    r.need_fact(np_ph_app(e.clone(), b.clone(), n.clone(), c(0), c(0), c(0)))
                }
                "levels" => {
                    let (slot, v) = (r.n("c"), r.n("v"));
                    r.need_fact(np_ph_app(
                        e.clone(),
                        b.clone(),
                        n.clone(),
                        c(1),
                        slot,
                        v.clone(),
                    ));
                    r.need_fact(np_lv_neq_a(v, us.clone()));
                }
                "member" => {
                    let slot = r.n("c");
                    r.need_fact(np_ph_app(
                        e.clone(),
                        b.clone(),
                        n.clone(),
                        c(1),
                        slot.clone(),
                        us.clone(),
                    ));
                    r.need(Bus::IndMember, [slot, names.clone(), c(0)]);
                }
                _ => unreachable!("np-apps-repapps-{case} has no implementation"),
            }
            if app {
                let [h, a, h2, a2, out] =
                    ["h", "a", "h_prime", "a_prime", "out"].map(|key| r.n(key));
                r.ex(out.clone(), APP, &[h2.clone(), a2.clone()]);
                r.need_fact(fact(h, h2));
                r.need_fact(fact(a, a2));
                out
            } else {
                e.clone()
            }
        }
        // `| .lam t body`, `| .forallE t body`, `| .letE t v body`, `| .proj s i x`.
        ("lam" | "pi" | "let" | "proj", _) => return compound(r, case, fact),
        // `| .bvar i`, `| .fvar i ty`, `| .sort u`, `| .lit l`: the term itself.
        _ => {
            identity(r, case);
            e.clone()
        }
    };
    r.give_fact(fact(e, out));
}

/// `targetAbs names lvls holes e` (K67, con-leche `Kernel/Inductives/RecCheck.lean:68`), with
/// `lvls` the bus's `us`.
fn repconst(r: &mut Rule<'_>, case: &str) {
    let [names, us, holes] = ["names", "us", "holes"].map(|key| r.n(key));
    let fact = |e, out| np_rep_const(e, names.clone(), us.clone(), holes.clone(), out);
    let e = r.n("e");
    let out = match case {
        // `| e@(.const n us) => if us == lvls then match names.findIdx? (· == n) with
        // | some t => holes.getD t e | none => e else e`: here `us == lvls` and `t` is found,
        // `t < |holes|`.
        "hit" | "miss-range" => {
            let [slot, t] = ["c", "t"].map(|key| r.n(key));
            r.ex(e.clone(), CONST, &[slot.clone(), us.clone()]);
            find_idx(r, names.clone(), slot, t.clone());
            let [_, _, _, len, ..] = r.ea(holes.clone());
            if case == "hit" {
                let out = r.n("out");
                r.lt(t.clone(), len);
                r.need(Bus::Get, [holes.clone(), t, out.clone()]);
                out
            } else {
                // `t ≥ |holes|`: `holes.getD t e = e`.
                r.le(len, t);
                e.clone()
            }
        }
        // `findIdx? = none`: `n` is not in `names`.
        "miss-member" => {
            let slot = r.n("c");
            r.ex(e.clone(), CONST, &[slot.clone(), us.clone()]);
            r.need(Bus::IndMember, [slot, names.clone(), c(0)]);
            e.clone()
        }
        // `us ≠ lvls` (structurally).
        "miss-levels" => {
            let v = r.n("v");
            let [_, levels, _] = r.ex(e.clone(), CONST, &[]).fields;
            r.eq(levels, v.clone());
            r.need_fact(np_lv_neq_a(v, us.clone()));
            e.clone()
        }
        "app" | "lam" | "pi" | "let" | "proj" => return compound(r, case, fact),
        // `| .bvar i`, `| .fvar i ty`, `| .sort u`, `| .lit l`: the term itself.
        _ => {
            identity(r, case);
            e.clone()
        }
    };
    r.give_fact(fact(e, out));
}
