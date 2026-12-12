//! The `occur` rows (`docs/nested-public/occur.json`, `docs/nested-public/contract.md` §1.3): one
//! row per case of the scans (`nestOcc`, `mentionsAny`, `hasLooseBVarB`, `depth`, `WScoped`,
//! `allLevelParamsDefined`, `looseBVarsBounded`, `hasFvar`, the list `any`/`all` chains) and per
//! false case of `Expr.decEq` (`NpNeq`), recursing over the judged term (A2) as the function
//! recurses. Every fact is derived once ([`Cx::first`]); each function returns con-leche's result
//! and checks it against the `vlean_conleche` mirror.

use vlean_conleche::expr::{self as ce, Expr, Literal};
use vlean_conleche::level::{self as cl, Level};
use vlean_conleche::{Name, Nat};

use super::cx::Cx;
use super::sink::Id;
use super::{apps, level as lv, main};

/// Whether this module emits the family's rows (rather than stating its facts).
pub const EMITS: bool = true;

/// The family's roots among the certificate's judgments.
pub fn roots(_: &mut Cx) {}

/// The constructor of `e` as the rules name it (`.lit` is either literal).
fn kind(e: &Expr) -> &'static str {
    match e {
        Expr::BVar(_) => "bvar",
        Expr::FVar(..) => "fvar",
        Expr::Sort(_) => "sort",
        Expr::Const(..) => "const",
        Expr::App(..) => "app",
        Expr::Lam(..) => "lam",
        Expr::ForallE(..) => "pi",
        Expr::LetE(..) => "let",
        Expr::Lit(_) => "lit",
        Expr::Proj(..) => "proj",
    }
}

/// The children of a compound term in field order, each with the binders added above it (the
/// body of `lam`, `pi` and `let` is under one); empty for a leaf.
fn children(e: &Expr) -> Vec<(&Expr, Nat)> {
    match e {
        Expr::App(f, a) => vec![(f, 0), (a, 0)],
        Expr::Lam(t, b) | Expr::ForallE(t, b) => vec![(t, 0), (b, 1)],
        Expr::LetE(t, v, b) => vec![(t, 0), (v, 0), (b, 1)],
        Expr::Proj(_, _, t) => vec![(t, 0)],
        _ => vec![],
    }
}

/// The names of a name list (an array of constants).
fn names_of(names: &[Expr]) -> Vec<Name> {
    names
        .iter()
        .map(|x| match x {
            Expr::Const(n, _) => *n,
            _ => panic!("a name list entry that is not a constant: {x:?}"),
        })
        .collect()
}

/// The child bit fields `b0, b1, …`.
const B: [&str; 3] = ["b0", "b1", "b2"];

/// The row `np-occur-{rel}-{case}` with `fixed`, the result `bit` when `Some`, and the child bits.
fn bits_row(cx: &mut Cx, rule: &str, fixed: &[(&str, u64)], bit: Option<bool>, kids: &[bool]) {
    let mut fields = fixed.to_vec();
    if let Some(bit) = bit {
        fields.push(("bit", u64::from(bit)));
    }
    for (k, b) in kids.iter().enumerate() {
        fields.push((B[k], u64::from(*b)));
    }
    cx.row(rule, &fields);
}

// Scans with a Bool.

/// `NpOcc(e, names, lo, hi, bit)`: `bit = e.nestOcc names lo hi`
/// (`Kernel/Inductives/Positivity.lean:259–270`), `names` constants.
pub fn occ(cx: &mut Cx, e: &Expr, names: &[Expr], lo: Nat, hi: Nat) -> bool {
    let ns = names_of(names);
    let bit = ce::nest_occ(&ns, lo, hi, e);
    let (ei, namesi) = (cx.e(e), cx.es(names));
    if !cx.first("NpOcc", &[ei, namesi, lo, hi]) {
        return bit;
    }
    let fixed = [("e", ei), ("names", namesi), ("lo", lo), ("hi", hi)];
    let rule = format!("np-occur-occ-{}", kind(e));
    let got = match e {
        // `| .bvar _ | .sort _ | .lit _ => false`
        Expr::BVar(_) | Expr::Sort(_) | Expr::Lit(_) => {
            bits_row(cx, &rule, &fixed, None, &[]);
            false
        }
        // `| .fvar i _ => lo ≤ i && i < hi`
        Expr::FVar(i, _) => {
            let b = lo <= *i && *i < hi;
            bits_row(cx, &rule, &fixed, Some(b), &[]);
            b
        }
        // `| .const c _ => names.contains c`
        Expr::Const(c, _) => {
            let b = apps::member(cx, *c, names);
            bits_row(cx, &rule, &fixed, Some(b), &[]);
            b
        }
        // the compound arms: `any` of the children
        _ => {
            let kids: Vec<bool> = children(e)
                .into_iter()
                .map(|(x, _)| occ(cx, x, names, lo, hi))
                .collect();
            let b = kids.contains(&true);
            bits_row(cx, &rule, &fixed, Some(b), &kids);
            b
        }
    };
    assert_eq!(got, bit, "NpOcc disagrees with nestOcc at {e:?}");
    bit
}

/// `NpOccAny(xs, names, lo, hi, j, bit)`: `bit = (xs.drop j).any (nestOcc names lo hi)`, by
/// core `List.any`: `end` at `j = |xs|`, `step` at entry `j` then `j + 1`.
pub fn occ_any(cx: &mut Cx, xs: &[Expr], names: &[Expr], lo: Nat, hi: Nat, j: usize) -> bool {
    let ns = names_of(names);
    let bit = xs[j..].iter().any(|x| ce::nest_occ(&ns, lo, hi, x));
    let ids: Vec<Id> = xs.iter().map(|x| cx.e(x)).collect();
    let (xsi, namesi) = (cx.ea(&ids), cx.es(names));
    if !cx.first("NpOccAny", &[xsi, namesi, lo, hi, j as u64]) {
        return bit;
    }
    let fixed = [
        ("xs", xsi),
        ("names", namesi),
        ("lo", lo),
        ("hi", hi),
        ("j", j as u64),
    ];
    if j == xs.len() {
        bits_row(cx, "np-occur-occany-end", &fixed, None, &[]);
        return bit;
    }
    let e = main::get(cx, &ids, j);
    let b0 = occ(cx, &xs[j], names, lo, hi);
    let b1 = occ_any(cx, xs, names, lo, hi, j + 1);
    let mut fields = fixed.to_vec();
    fields.push(("e", e));
    bits_row(
        cx,
        "np-occur-occany-step",
        &fields,
        Some(b0 || b1),
        &[b0, b1],
    );
    assert_eq!(b0 || b1, bit);
    bit
}

/// `NpMent(e, slots, bit)`: `bit = mentionsAny slots e` (`NestedPublicLayout.lean:64`, equal to
/// con-leche's `mentionsAnyConst`), `slots` constants.
pub fn ment(cx: &mut Cx, e: &Expr, slots: &[Expr]) -> bool {
    let ns = names_of(slots);
    let bit = ce::mentions_any_const(&ns, e);
    let (ei, slotsi) = (cx.e(e), cx.es(slots));
    if !cx.first("NpMent", &[ei, slotsi]) {
        return bit;
    }
    let fixed = [("e", ei), ("slots", slotsi)];
    let got = match e {
        // the `_ => false` arm: `bvar`, `sort`, `lit`
        Expr::BVar(_) | Expr::Sort(_) | Expr::Lit(_) => {
            bits_row(cx, "np-occur-ment-leaf", &fixed, None, &[]);
            false
        }
        // `| .const c _ => slots.contains c`
        Expr::Const(c, _) => {
            let b = apps::member(cx, *c, slots);
            bits_row(cx, "np-occur-ment-const", &fixed, Some(b), &[]);
            b
        }
        // `| .fvar _ t => mentionsAny slots t`
        Expr::FVar(_, t) => {
            let b = ment(cx, t, slots);
            bits_row(cx, "np-occur-ment-fvar", &fixed, Some(b), &[]);
            b
        }
        // `| .proj c _ t => slots.contains c || mentionsAny slots t`
        Expr::Proj(c, _, t) => {
            let b0 = apps::member(cx, *c, slots);
            let b1 = ment(cx, t, slots);
            bits_row(cx, "np-occur-ment-proj", &fixed, Some(b0 || b1), &[b0, b1]);
            b0 || b1
        }
        _ => {
            let kids: Vec<bool> = children(e)
                .into_iter()
                .map(|(x, _)| ment(cx, x, slots))
                .collect();
            let b = kids.contains(&true);
            let rule = format!("np-occur-ment-{}", kind(e));
            bits_row(cx, &rule, &fixed, Some(b), &kids);
            b
        }
    };
    assert_eq!(got, bit, "NpMent disagrees with mentionsAny at {e:?}");
    bit
}

/// `NpPiDomMent(e, slots, bit)`: `bit = piDomainsMention slots e` (`NestedPublicLayout.lean:72`,
/// the same recursion as con-leche's `Expr.piDomsMentionAny`).
pub fn pi_dom_ment(cx: &mut Cx, e: &Expr, slots: &[Expr]) -> bool {
    let bit = vlean_conleche::install::pi_doms_mention_any(&names_of(slots), e);
    let (ei, slotsi) = (cx.e(e), cx.es(slots));
    let fixed = [("e", ei), ("slots", slotsi)];
    let first = cx.first("NpPiDomMent", &[ei, slotsi]);
    let got = match e {
        // `| .pi a b => mentionsAny slots a || piDomainsMention slots b`
        Expr::ForallE(a, b) => {
            let b0 = ment(cx, a, slots);
            let b1 = pi_dom_ment(cx, b, slots);
            if first {
                bits_row(cx, "np-occur-pdm-pi", &fixed, Some(b0 || b1), &[b0, b1]);
            }
            b0 || b1
        }
        // `| _ => false`
        _ => {
            if first {
                bits_row(cx, "np-occur-pdm-other", &fixed, None, &[]);
            }
            false
        }
    };
    assert_eq!(
        got, bit,
        "NpPiDomMent disagrees with piDomainsMention at {e:?}"
    );
    bit
}

/// `NpPiDomsOcc(e, names, lo, hi, n, bit)`: `bit = e.piDomsOcc names lo hi n`
/// (`Kernel/Inductives/Positivity.lean:1000`).
pub fn pi_doms_occ(cx: &mut Cx, e: &Expr, names: &[Expr], lo: Nat, hi: Nat, n: Nat) -> bool {
    let bit = vlean_conleche::positivity::pi_doms_occ(&names_of(names), lo, hi, n, e);
    let (ei, namesi) = (cx.e(e), cx.es(names));
    if !cx.first("NpPiDomsOcc", &[ei, namesi, lo, hi, n]) {
        return bit;
    }
    let fixed = [("e", ei), ("names", namesi), ("lo", lo), ("hi", hi)];
    let mut with_n = fixed.to_vec();
    with_n.push(("n", n));
    let got = match (n, e) {
        // `| 0, _ => false`
        (0, _) => {
            bits_row(cx, "np-occur-pdo-zero", &fixed, None, &[]);
            false
        }
        // `| n + 1, .forallE d b => d.nestOcc names lo hi || b.piDomsOcc names lo hi n`
        (_, Expr::ForallE(d, b)) => {
            let b0 = occ(cx, d, names, lo, hi);
            let b1 = pi_doms_occ(cx, b, names, lo, hi, n - 1);
            bits_row(cx, "np-occur-pdo-pi", &with_n, Some(b0 || b1), &[b0, b1]);
            b0 || b1
        }
        // `| _, _ => false`
        _ => {
            bits_row(cx, "np-occur-pdo-short", &with_n, None, &[]);
            false
        }
    };
    assert_eq!(got, bit, "NpPiDomsOcc disagrees with piDomsOcc at {e:?}");
    bit
}

/// `NpBOcc(e, i, bit)`: `bit = hasLooseBVarB i e` (`Kernel/CoreDefs.lean:876–891`).
pub fn b_occ(cx: &mut Cx, e: &Expr, i: Nat) -> bool {
    let bit = ce::has_loose_bvar_b(i, e);
    let ei = cx.e(e);
    if !cx.first("NpBOcc", &[ei, i]) {
        return bit;
    }
    let fixed = [("e", ei), ("i", i)];
    // `if e.bvarB ≤ i then false else …`: the definition's own first test.
    if ce::bvar_b(e) <= i {
        bits_row(cx, "np-occur-bocc-skip", &fixed, None, &[]);
        assert!(!bit);
        return bit;
    }
    let rule = format!("np-occur-bocc-{}", kind(e));
    let got = match e {
        // `| .bvar j => i == j`
        Expr::BVar(j) => {
            let b = i == *j;
            bits_row(cx, &rule, &fixed, Some(b), &[]);
            b
        }
        Expr::FVar(..) | Expr::Sort(_) | Expr::Const(..) | Expr::Lit(_) => {
            bits_row(cx, &rule, &fixed, None, &[]);
            false
        }
        _ => {
            let kids: Vec<bool> = children(e)
                .into_iter()
                .map(|(x, under)| b_occ(cx, x, i + under))
                .collect();
            let b = kids.contains(&true);
            bits_row(cx, &rule, &fixed, Some(b), &kids);
            b
        }
    };
    assert_eq!(got, bit, "NpBOcc disagrees with hasLooseBVarB at {e:?}");
    bit
}

/// `NpDepth(e, n)`: `n = e.depth` (`Kernel/Inductives/Positivity.lean:319–325`).
pub fn depth(cx: &mut Cx, e: &Expr) -> Nat {
    let n = ce::depth(e);
    let ei = cx.e(e);
    if !cx.first("NpDepth", &[ei]) {
        return n;
    }
    let kids = children(e);
    if kids.is_empty() {
        // `| _ => 1`
        cx.row("np-occur-depth-leaf", &[("e", ei)]);
        return n;
    }
    let ds: Vec<Nat> = kids.into_iter().map(|(x, _)| depth(cx, x)).collect();
    let got = ds.iter().max().unwrap() + 1;
    assert_eq!(got, n, "NpDepth disagrees with depth at {e:?}");
    let names = ["n0", "n1", "n2"];
    let mut fields = vec![("e", ei), ("n", n)];
    fields.extend(ds.iter().enumerate().map(|(k, d)| (names[k], *d)));
    cx.row(&format!("np-occur-depth-{}", kind(e)), &fields);
    n
}

// Judgments without a Bool: a fact exists only where the function is true.

/// `NpWsc(e, d)`: `WScoped d e` (`Verify/Shift.lean:93–99`); `e` must be scoped.
pub fn wsc(cx: &mut Cx, e: &Expr, d: Nat) {
    assert!(
        ce::wscoped_b(d, e),
        "NpWsc of an unscoped term {e:?} at {d}"
    );
    let ei = cx.e(e);
    if !cx.first("NpWsc", &[ei, d]) {
        return;
    }
    match e {
        // `fvar : i < d → WScoped i ty → WScoped d (.fvar i ty)`
        Expr::FVar(i, ty) => wsc(cx, ty, *i),
        _ => {
            for (x, _) in children(e) {
                wsc(cx, x, d);
            }
        }
    }
    cx.row(&format!("np-occur-wsc-{}", kind(e)), &[("e", ei), ("d", d)]);
}

/// `NpWscA(xs, d, j)`: `WScoped d` for every entry of `xs.drop j`: `end` at `j = |xs|`, `step` at
/// entry `j` then `j + 1`.
pub fn wsc_a(cx: &mut Cx, xs: &[Expr], d: Nat, j: usize) {
    let ids: Vec<Id> = xs.iter().map(|x| cx.e(x)).collect();
    let xsi = cx.ea(&ids);
    if !cx.first("NpWscA", &[xsi, d, j as u64]) {
        return;
    }
    let fixed = [("xs", xsi), ("d", d), ("j", j as u64)];
    if j == xs.len() {
        cx.row("np-occur-wsca-end", &fixed);
        return;
    }
    let e = main::get(cx, &ids, j);
    wsc(cx, &xs[j], d);
    wsc_a(cx, xs, d, j + 1);
    let mut fields = fixed.to_vec();
    fields.push(("e", e));
    cx.row("np-occur-wsca-step", &fields);
}

/// `NpLpIn(e, lo, hi)`: `allLevelParamsDefined ps e` (`Kernel/Level.lean:254–265`) for the
/// positional range `ps = [lo, hi)` of the judged term `e` (A2); `e` must satisfy it.
pub fn lp_in(cx: &mut Cx, e: &Expr, lo: u64, hi: u64) {
    if lo == 0 {
        let ei = cx.e(e);
        assert!(cx.sink().expression(ei).lpb <= hi);
        if cx.first("NpLpIn", &[ei, lo, hi]) {
            cx.row("np-occur-lplow-bound", &[("e", ei), ("lo", lo), ("hi", hi)]);
        }
    } else {
        lp_in_structural(cx, e, lo, hi);
    }
}

/// Check the whole interval structurally when a lower bound is required.
pub fn lp_in_structural(cx: &mut Cx, e: &Expr, lo: u64, hi: u64) {
    let ps = cx.a2()[lo as usize..hi as usize].to_vec();
    assert!(
        ce::all_level_params_defined(&ps, e),
        "NpLpIn of {e:?} outside [{lo}, {hi})"
    );
    let ei = cx.e(e);
    if !cx.first("NpLpIn", &[ei, lo, hi]) {
        return;
    }
    match e {
        Expr::BVar(_) | Expr::Lit(_) => (),
        Expr::FVar(_, ty) => lp_in_structural(cx, ty, lo, hi),
        Expr::Sort(u) => lv_in(cx, u, lo, hi),
        Expr::Const(_, us) => lv_in_a(cx, us, lo, hi),
        _ => {
            for (x, _) in children(e) {
                lp_in_structural(cx, x, lo, hi);
            }
        }
    }
    let fields = [("e", ei), ("lo", lo), ("hi", hi)];
    cx.row(&format!("np-occur-lplow-{}", kind(e)), &fields);
}

/// `NpLvIn(l, lo, hi)`: `Level.allParamsDefined ps l` (`Kernel/Level.lean:45–49`) for `ps = [lo,
/// hi)`, judged level `l`.
pub fn lv_in(cx: &mut Cx, l: &Level, lo: u64, hi: u64) {
    let ps = cx.a2()[lo as usize..hi as usize].to_vec();
    assert!(
        cl::all_params_defined(&ps, l),
        "NpLvIn of {l:?} outside [{lo}, {hi})"
    );
    let li = cx.l(l);
    if !cx.first("NpLvIn", &[li, lo, hi]) {
        return;
    }
    let case = match l {
        Level::Zero => "zero",
        Level::Succ(a) => {
            lv_in(cx, a, lo, hi);
            "succ"
        }
        Level::Max(a, b) | Level::IMax(a, b) => {
            lv_in(cx, a, lo, hi);
            lv_in(cx, b, lo, hi);
            if matches!(l, Level::Max(..)) {
                "max"
            } else {
                "imax"
            }
        }
        Level::Param(_) => "param",
    };
    let fields = [("l", li), ("lo", lo), ("hi", hi)];
    cx.row(&format!("np-occur-lvlow-{case}"), &fields);
}

/// `NpLvInA(us, lo, hi)`: `us.all (Level.allParamsDefined ps)` by core `List.all`: `nil`, and
/// `cons` with `us = [a] ++ rest` (`LConcat`).
pub fn lv_in_a(cx: &mut Cx, us: &[Level], lo: u64, hi: u64) {
    let usi = cx.ls(us);
    if !cx.first("NpLvInA", &[usi, lo, hi]) {
        return;
    }
    let fixed = [("us", usi), ("lo", lo), ("hi", hi)];
    let Some((a, rest)) = us.split_first() else {
        cx.row("np-occur-lvlowa-nil", &fixed);
        return;
    };
    let ai = cx.l(a);
    let rest_ids: Vec<Id> = rest.iter().map(|x| cx.l(x)).collect();
    let (nil, single, resti) = (cx.la(&[]), cx.la(&[ai]), cx.la(&rest_ids));
    lv::lconcat(cx, &[ai], &rest_ids);
    lv_in(cx, a, lo, hi);
    lv_in_a(cx, rest, lo, hi);
    let mut fields = fixed.to_vec();
    fields.extend([("nil", nil), ("single", single), ("a", ai), ("rest", resti)]);
    cx.row("np-occur-lvlowa-cons", &fields);
}

/// `NpLBB(e, k)`: `e.looseBVarsBounded k = true` (`Kernel/ExprOps.lean:47–56`).
pub fn lbb(cx: &mut Cx, e: &Expr, k: u64) {
    assert!(
        ce::loose_bvars_bounded(k, e),
        "NpLBB of {e:?} at {k}: a loose bound variable"
    );
    let ei = cx.e(e);
    if !cx.first("NpLBB", &[ei, k]) {
        return;
    }
    cx.row("np-occur-lbb-bound", &[("e", ei), ("k", k)]);
}

/// `NpNoFv(e)`: `e.hasFvar = false` (`Kernel/ExprOps.lean:61–67`).
pub fn no_fv(cx: &mut Cx, e: &Expr) {
    assert!(!ce::has_fvar(e), "NpNoFv of {e:?}: a free variable");
    let ei = cx.e(e);
    if !cx.first("NpNoFv", &[ei]) {
        return;
    }
    cx.row("np-occur-nofv-bound", &[("e", ei)]);
}

/// `NpScopeA(xs, d, j)`: `(xs.drop j).all (fun x => x.bvarB == 0 && x.fvarB ≤ d)`, by core
/// `List.all`: `nil` at `j = |xs|`, `cons` at entry `j` then `j + 1`.
pub fn scope_a(cx: &mut Cx, xs: &[Expr], d: Nat, j: usize) {
    let ids: Vec<Id> = xs.iter().map(|x| cx.e(x)).collect();
    let xsi = cx.ea(&ids);
    if !cx.first("NpScopeA", &[xsi, d, j as u64]) {
        return;
    }
    let fixed = [("xs", xsi), ("d", d), ("j", j as u64)];
    if j == xs.len() {
        cx.row("np-occur-scopea-nil", &fixed);
        return;
    }
    let x = &xs[j];
    assert!(
        ce::bvar_b(x) == 0 && ce::fvar_b(x) <= d,
        "NpScopeA: the entry {x:?} is out of scope {d}"
    );
    let xi = main::get(cx, &ids, j);
    scope_a(cx, xs, d, j + 1);
    let mut fields = fixed.to_vec();
    fields.push(("x", xi));
    cx.row("np-occur-scopea-cons", &fields);
}

// Structural disequality.

/// `NpNeq(x, y)`: `(x == y) = false`, by the false case of `Expr.decEq` (`Kernel/Expr.lean:884`)
/// or `Literal.decEq` (`:144`) that decides it: the first field, in constructor order, that
/// differs. The terms must differ.
pub fn neq(cx: &mut Cx, x: &Expr, y: &Expr) {
    assert_ne!(x, y, "NpNeq at structurally equal terms");
    let (xi, yi) = (cx.e(x), cx.e(y));
    if !cx.first("NpNeq", &[xi, yi]) {
        return;
    }
    use Expr::*;
    let case = match (x, y) {
        (BVar(_), BVar(_)) => "bvar",
        (FVar(i, _), FVar(j, _)) if i != j => "fvar-level",
        (FVar(_, t), FVar(_, u)) => {
            neq(cx, t, u);
            "fvar-type"
        }
        (Sort(l), Sort(m)) => {
            lv::cl_neq(cx, l, m);
            "sort"
        }
        (Const(a, _), Const(b, _)) if a != b => "const-slot",
        (Const(_, us), Const(_, vs)) => {
            lv::lv_neq_a(cx, us, vs);
            "const-levels"
        }
        (App(f, a), App(g, b)) => pair(cx, (f, a), (g, b), "app-f", "app-a"),
        (Lam(t, b), Lam(u, c)) => pair(cx, (t, b), (u, c), "lam-d", "lam-b"),
        (ForallE(t, b), ForallE(u, c)) => pair(cx, (t, b), (u, c), "pi-d", "pi-b"),
        (LetE(t, v, b), LetE(u, w, c)) => {
            if t != u {
                neq(cx, t, u);
                "let-t"
            } else if v != w {
                neq(cx, v, w);
                "let-v"
            } else {
                neq(cx, b, c);
                "let-b"
            }
        }
        (Lit(Literal::NatVal(_)), Lit(Literal::NatVal(_))) => "nat",
        (Lit(Literal::StrVal(_)), Lit(Literal::StrVal(_))) => "str",
        (Lit(_), Lit(_)) => "lit-kind",
        (Proj(s, _, _), Proj(r, _, _)) if s != r => "proj-slot",
        (Proj(_, i, _), Proj(_, j, _)) if i != j => "proj-idx",
        (Proj(_, _, t), Proj(_, _, u)) => {
            neq(cx, t, u);
            "proj-e"
        }
        _ => "kind",
    };
    cx.row(&format!("np-occur-neq-{case}"), &[("x", xi), ("y", yi)]);
}

/// The two-field cases of [`neq`]: the first field differs (`first`), else the second (`second`).
fn pair(
    cx: &mut Cx,
    (a0, a1): (&Expr, &Expr),
    (b0, b1): (&Expr, &Expr),
    first: &'static str,
    second: &'static str,
) -> &'static str {
    if a0 != b0 {
        neq(cx, a0, b0);
        first
    } else {
        neq(cx, a1, b1);
        second
    }
}

/// Structural derivation retained for differential controls.
#[cfg(feature = "certificate-test-support")]
pub fn lbb_structural(cx: &mut Cx, e: &Expr, k: u64) {
    assert!(
        ce::loose_bvars_bounded(k, e),
        "NpLBB of {e:?} at {k}: a loose bound variable"
    );
    let ei = cx.e(e);
    if !cx.first("NpLBB", &[ei, k]) {
        return;
    }
    for (x, under) in children(e) {
        lbb_structural(cx, x, k + under);
    }
    cx.row(&format!("np-occur-lbb-{}", kind(e)), &[("e", ei), ("k", k)]);
}

/// Structural derivation retained for differential controls.
#[cfg(feature = "certificate-test-support")]
pub fn no_fv_structural(cx: &mut Cx, e: &Expr) {
    assert!(!ce::has_fvar(e), "NpNoFv of {e:?}: a free variable");
    let ei = cx.e(e);
    if !cx.first("NpNoFv", &[ei]) {
        return;
    }
    for (x, _) in children(e) {
        no_fv_structural(cx, x);
    }
    cx.row(&format!("np-occur-nofv-{}", kind(e)), &[("e", ei)]);
}
