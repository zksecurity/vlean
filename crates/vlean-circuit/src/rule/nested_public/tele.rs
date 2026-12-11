//! The `tele` rules of the nested public certificate (`docs/nested-public/tele.md`): list prefixes
//! and suffixes and the telescope functions of con-leche, one rule per case of the function
//! (`docs/nested-public/contract.md` §1.4). A list `a :: as` is the array `Concat([a], as)`
//! (`docs/nested-public/contract.md` §0).

use super::contract::{
    np_bvar_seq, np_drop_l, np_fvar_seq, np_inst1, np_inst_pis, np_open, np_pi_all,
    np_pi_doms_with, np_strip, np_strip_l, np_take,
};
use crate::air::{c, Bus, E};
use crate::rule::Rule;
use crate::store::*;

pub(super) fn build(r: &mut Rule<'_>, rule: &str) {
    match rule {
        "np-tele-take-zero" => take_zero(r),
        "np-tele-take-nil" => take_nil(r),
        "np-tele-take-cons" => take_cons(r),
        "np-tele-dropl-zero" => drop_zero(r),
        "np-tele-dropl-nil" => drop_nil(r),
        "np-tele-dropl-cons" => drop_cons(r),
        "np-tele-strip-zero" => strip_zero(r, false),
        "np-tele-strip-step" => strip_step(r, false),
        "np-tele-stripl-zero" => strip_zero(r, true),
        "np-tele-stripl-step" => strip_step(r, true),
        "np-tele-piall-step" => piall_step(r),
        "np-tele-piall-stop" => piall_stop(r),
        "np-tele-open-zero" => open_zero(r),
        "np-tele-open-step" => open_step(r),
        "np-tele-instpis-nil" => instpis_nil(r),
        "np-tele-instpis-step" => instpis_step(r),
        "np-tele-pdw-nil" => pdw_nil(r),
        "np-tele-pdw-step" => pdw_step(r),
        "np-tele-bvarseq-nil" | "np-tele-fvarseq-nil" => seq_nil(r, rule),
        "np-tele-bvarseq-snoc" => bvarseq_snoc(r),
        "np-tele-fvarseq-snoc" => fvarseq_snoc(r),
        _ => unreachable!("{rule} has no tele implementation"),
    }
}

/// Constrain the array `a` to be `[]`.
pub(super) fn nil(r: &mut Rule<'_>, a: E) {
    let [snoc, ..] = r.ea(a);
    r.eq(snoc, c(0));
}

/// Constrain `out = x :: tail`, that is `single = [x]` (over the empty array `nil`) and
/// `Concat(single, tail) = out`.
pub(super) fn cons(r: &mut Rule<'_>, nil_: E, single: E, x: E, tail: E, out: E) {
    nil(r, nil_.clone());
    r.array(false, single.clone(), nil_, x);
    r.need(Bus::Concat, [single, tail, out]);
}

/// `List.take` (Lean core `Init/Data/List/Basic.lean:903`): `| 0, _ => []`.
fn take_zero(r: &mut Rule<'_>) {
    let (xs, p) = (r.n("xs"), r.n("p"));
    nil(r, p.clone());
    r.give_fact(np_take(xs, c(0), p));
}

/// `List.take`: `| _+1, [] => []`.
fn take_nil(r: &mut Rule<'_>) {
    let [xs, n, p] = ["xs", "n", "p"].map(|key| r.n(key));
    nil(r, xs.clone());
    nil(r, p.clone());
    r.give_fact(np_take(xs, n + c(1), p));
}

/// `List.take`: `| n+1, a::as => a :: take n as`.
fn take_cons(r: &mut Rule<'_>) {
    let [xs, n, a, nil_, single, tail, q, p] =
        ["xs", "n", "a", "nil", "single", "tail", "q", "p"].map(|key| r.n(key));
    cons(
        r,
        nil_.clone(),
        single.clone(),
        a.clone(),
        tail.clone(),
        xs.clone(),
    );
    r.need_fact(np_take(tail, n.clone(), q.clone()));
    cons(r, nil_, single, a, q, p.clone());
    r.give_fact(np_take(xs, n + c(1), p));
}

/// `List.drop` (Lean core `Init/Data/List/Basic.lean:926`): `| 0, as => as`.
fn drop_zero(r: &mut Rule<'_>) {
    let xs = r.n("xs");
    r.give_fact(np_drop_l(xs.clone(), c(0), xs));
}

/// `List.drop`: `| _+1, [] => []`.
fn drop_nil(r: &mut Rule<'_>) {
    let [xs, n, ys] = ["xs", "n", "ys"].map(|key| r.n(key));
    nil(r, xs.clone());
    nil(r, ys.clone());
    r.give_fact(np_drop_l(xs, n + c(1), ys));
}

/// `List.drop`: `| n+1, _::as => drop n as`.
fn drop_cons(r: &mut Rule<'_>) {
    let [xs, n, a, nil_, single, tail, ys] =
        ["xs", "n", "a", "nil", "single", "tail", "ys"].map(|key| r.n(key));
    cons(r, nil_, single, a, tail.clone(), xs.clone());
    r.need_fact(np_drop_l(tail, n.clone(), ys.clone()));
    r.give_fact(np_drop_l(xs, n + c(1), ys));
}

/// `stripPis` (K10, con-leche `Kernel/ExprOps.lean:881`), and `stripLams` (`:873`) when `lams`:
/// `| 0, e => some ([], e)`.
fn strip_zero(r: &mut Rule<'_>, lams: bool) {
    let (e, ds) = (r.n("e"), r.n("ds"));
    nil(r, ds.clone());
    let fact = if lams { np_strip_l } else { np_strip };
    r.give_fact(fact(e.clone(), c(0), ds, e));
}

/// `stripPis`: `| k + 1, .forallE ty b => (stripPis k b).map fun (bs, e) => (ty :: bs, e)`, and
/// `stripLams`: `| k + 1, .lam ty b => (stripLams k b).map fun (bs, e) => (ty :: bs, e)`.
fn strip_step(r: &mut Rule<'_>, lams: bool) {
    let [e, k, ty, b, bs, body, nil_, single, ds] =
        ["e", "k", "ty", "b", "bs", "body", "nil", "single", "ds"].map(|key| r.n(key));
    r.ex(
        e.clone(),
        if lams { LAM } else { PI },
        &[ty.clone(), b.clone()],
    );
    let fact = if lams { np_strip_l } else { np_strip };
    r.need_fact(fact(b, k.clone(), bs.clone(), body.clone()));
    cons(r, nil_, single, ty, bs, ds.clone());
    r.give_fact(fact(e, k + c(1), ds, body));
}

/// `Expr.piBinders` (K11, con-leche `Kernel/Inductives/FieldTele.lean:47`):
/// `| .forallE ty b => let (bs, e) := piBinders b; (ty :: bs, e)`.
fn piall_step(r: &mut Rule<'_>) {
    let [e, ty, b, k, bs, res, nil_, single, ds] =
        ["e", "ty", "b", "k", "bs", "res", "nil", "single", "ds"].map(|key| r.n(key));
    r.ex(e.clone(), PI, &[ty.clone(), b.clone()]);
    r.need_fact(np_pi_all(b, k.clone(), bs.clone(), res.clone()));
    cons(r, nil_, single, ty, bs, ds.clone());
    r.give_fact(np_pi_all(e, k + c(1), ds, res));
}

/// `Expr.piBinders`: `| e => ([], e)`, where `e` is not a `.forallE`.
fn piall_stop(r: &mut Rule<'_>) {
    let (e, ds) = (r.n("e"), r.n("ds"));
    let node = expression(&mut r.s, &r.g, e.clone());
    let is_pi = r.s.is_zero(&r.g, node.kind - c(PI));
    r.eq(is_pi, c(0));
    nil(r, ds.clone());
    r.give_fact(np_pi_all(e.clone(), c(0), ds, e));
}

/// `openPisAtFvars` (K9, con-leche `Kernel/CoreDefs.lean:849`): `| 0, e, _ => some ([], e)`.
fn open_zero(r: &mut Rule<'_>) {
    let [e, i, fvs] = ["e", "i", "fvs"].map(|key| r.n(key));
    nil(r, fvs.clone());
    r.give_fact(np_open(e.clone(), c(0), i, fvs, e));
}

/// `openPisAtFvars`: `| n + 1, .forallE dom body, i => let fv : Expr := .fvar i dom;
/// match openPisAtFvars n (body.instantiate1 fv) (i + 1) with | some (fvs, e) => some (fv :: fvs,
/// e) | none => none`. The `none` result gives no fact (the bus holds only `some`).
fn open_step(r: &mut Rule<'_>) {
    let [e, k, i, dom, b, fv, b2, rest, body, nil_, single, fvs] = [
        "e", "k", "i", "dom", "b", "fv", "b_prime", "rest", "body", "nil", "single", "fvs",
    ]
    .map(|key| r.n(key));
    r.ex(e.clone(), PI, &[dom.clone(), b.clone()]);
    r.ex(fv.clone(), FVAR, &[i.clone(), dom]);
    r.need_fact(np_inst1(b, fv.clone(), c(0), b2.clone()));
    r.need_fact(np_open(
        b2,
        k.clone(),
        i.clone() + c(1),
        rest.clone(),
        body.clone(),
    ));
    cons(r, nil_, single, fv, rest, fvs.clone());
    r.give_fact(np_open(e, k + c(1), i, fvs, body));
}

/// `instPisWith` (K27, con-leche `Kernel/Inductives/Positivity.lean:274`):
/// `| [], e => some e`.
fn instpis_nil(r: &mut Rule<'_>) {
    let (xs, e) = (r.n("xs"), r.n("e"));
    nil(r, xs.clone());
    r.give_fact(np_inst_pis(xs, e.clone(), e));
}

/// `instPisWith`: `| a :: as, .forallE _ body => instPisWith as (body.instantiate1 a)`. The case
/// `| _ :: _, _ => none` gives no fact (the bus holds only `some`).
fn instpis_step(r: &mut Rule<'_>) {
    let [xs, a, tail, nil_, single, e, b, b2, out] = [
        "xs", "a", "tail", "nil", "single", "e", "b", "b_prime", "out",
    ]
    .map(|key| r.n(key));
    cons(r, nil_, single, a.clone(), tail.clone(), xs.clone());
    let [_, body, _] = r.ex(e.clone(), PI, &[]).fields;
    r.eq(body, b.clone());
    r.need_fact(np_inst1(b, a, c(0), b2.clone()));
    r.need_fact(np_inst_pis(tail, b2, out.clone()));
    r.give_fact(np_inst_pis(xs, e, out));
}

/// `targetPiDomsWith` (K28, con-leche `Kernel/Inductives/RecCheck.lean:412`):
/// `| [], _ => some []`. The bus's `rest` is the term the list runs out on: here `e` itself.
fn pdw_nil(r: &mut Rule<'_>) {
    let [xs, e, ds] = ["xs", "e", "ds"].map(|key| r.n(key));
    nil(r, xs.clone());
    nil(r, ds.clone());
    r.give_fact(np_pi_doms_with(xs, e.clone(), ds, e));
}

/// `targetPiDomsWith`: `| x :: xs, .forallE d b => (d :: ·) <$> targetPiDomsWith xs
/// (b.instantiate1 x)`. The case `| _ :: _, _ => none` gives no fact (the bus holds only `some`).
fn pdw_step(r: &mut Rule<'_>) {
    let [xs, x, tail, nil_, single, e, d, b, b2, ws, rest, dsingle, ds] = [
        "xs", "x", "tail", "nil", "single", "e", "d", "b", "b_prime", "ws", "rest", "d_single",
        "ds",
    ]
    .map(|key| r.n(key));
    cons(r, nil_.clone(), single, x.clone(), tail.clone(), xs.clone());
    r.ex(e.clone(), PI, &[d.clone(), b.clone()]);
    r.need_fact(np_inst1(b, x, c(0), b2.clone()));
    r.need_fact(np_pi_doms_with(tail, b2, ws.clone(), rest.clone()));
    cons(r, nil_, dsingle, d, ws, ds.clone());
    r.give_fact(np_pi_doms_with(xs, e, ds, rest));
}

/// `NpBvarSeq(xs, top)` and `NpFvarSeq(xs, base)` (`docs/nested-public/contract.md` §1.4) at `xs =
/// []`: the empty prefix of a `(List.range n).map` list, checked element by element (§0, "Core list
/// combinators"). The bound-variable lists are con-leche's `structPsAt` (`StructParts.lean:40–41`)
/// and `RecRule.iotaParams` (`Kernel/Inductives/IotaRead.lean:63`); the free-variable
/// lists are `nestPhs` (`Positivity.lean:560`) and `cfvs` (`NestedPublicGenerator.lean:161`).
fn seq_nil(r: &mut Rule<'_>, rule: &str) {
    let xs = r.n("xs");
    nil(r, xs.clone());
    if rule == "np-tele-bvarseq-nil" {
        r.give_fact(np_bvar_seq(xs, r.n("top")));
    } else {
        r.give_fact(np_fvar_seq(xs, r.n("base")));
    }
}

/// `NpBvarSeq(xs, top)`, `xs = [bvar(top-1), …, bvar(top-|xs|)]` (`docs/nested-public/contract.md`
/// §1.4): the last entry of `xs = snoc(p, x)` is `bvar(top - |xs|)`, with `|xs| ≤ top`; entry
/// `k` of `structPsAt o nP` (`StructParts.lean:40–41`) is `bvar (o + nP - 1 - k)`.
fn bvarseq_snoc(r: &mut Rule<'_>) {
    let [xs, p, x, top] = ["xs", "p", "x", "top"].map(|key| r.n(key));
    let len = r.array(false, xs.clone(), p.clone(), x.clone());
    r.le(len.clone(), top.clone());
    r.ex(x, BVAR, &[top.clone() - len]);
    r.need_fact(np_bvar_seq(p, top.clone()));
    r.give_fact(np_bvar_seq(xs, top));
}

/// `NpFvarSeq(xs, base)`, `xs = [fvar(base, sort zero), …, fvar(base+|xs|-1, sort zero)]`
/// (`docs/nested-public/contract.md` §1.4): the last entry of `xs = snoc(p, x)` is, by record,
/// `fvar(base + |xs| - 1, s)` with `s = sort l` and `l = zero`, the entry of `nestPhs`
/// (`Positivity.lean:560`) or `cfvs` (`NestedPublicGenerator.lean:161`) at that index.
fn fvarseq_snoc(r: &mut Rule<'_>) {
    let [xs, p, x, base, s, l] = ["xs", "p", "x", "base", "s", "l"].map(|key| r.n(key));
    let len = r.array(false, xs.clone(), p.clone(), x.clone());
    r.ex(x, FVAR, &[base.clone() + len - c(1), s.clone()]);
    r.ex(s, SORT, std::slice::from_ref(&l));
    r.lev(l, ZERO, &[]);
    r.need_fact(np_fvar_seq(p, base.clone()));
    r.give_fact(np_fvar_seq(xs, base));
}
