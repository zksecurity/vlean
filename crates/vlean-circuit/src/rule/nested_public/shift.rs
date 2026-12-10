//! The `shift` rules of the nested public certificate (`docs/nested-public/shift.md`): con-leche's
//! bound-variable operations, one rule per case of the function (N2 §1.1).

use super::contract::np_inst1;
use crate::air::c;
use crate::rule::Rule;
use crate::store::*;

pub(super) fn build(r: &mut Rule<'_>, rule: &str) {
    match rule {
        "np-shift-inst1-skip" | "np-shift-inst1-eq" | "np-shift-inst1-gt" => inst1_leaf(r, rule),
        "np-shift-inst1-app" => inst1_app(r),
        "np-shift-inst1-lam" => inst1_binder(r, LAM),
        "np-shift-inst1-pi" => inst1_binder(r, PI),
        "np-shift-inst1-let" => inst1_let(r),
        "np-shift-inst1-proj" => inst1_proj(r),
        _ => unreachable!("{rule} has no shift implementation"),
    }
}

/// `Expr.instantiate1 e v d` (K1, con-leche `Kernel/ExprOps.lean:28–40`) on a term whose result
/// is not built from children.
fn inst1_leaf(r: &mut Rule<'_>, rule: &str) {
    let (e, v, d) = (r.n("e"), r.n("v"), r.n("d"));
    let out = match rule {
        // No `bvar j` with `j >= d` occurs in `e` (`lbr(e) <= d`), so every case of
        // `instantiate1` returns its input: the `fvar`, `sort`, `const` and `lit` cases, `bvar i`
        // with `i < d`, and any compound term by induction.
        "np-shift-inst1-skip" => {
            let node = expression(&mut r.s, &r.g, e.clone());
            r.le(node.lbr, d.clone());
            e.clone()
        }
        // `| .bvar i => if i = d then v`.
        "np-shift-inst1-eq" => {
            r.ex(e.clone(), BVAR, std::slice::from_ref(&d));
            v.clone()
        }
        // `… else if i > d then .bvar (i - 1)`.
        _ => {
            let (i, out) = (r.n("i"), r.n("out"));
            r.ex(e.clone(), BVAR, std::slice::from_ref(&i));
            r.lt(d.clone(), i.clone());
            r.ex(out.clone(), BVAR, &[i - c(1)]);
            out
        }
    };
    r.give_fact(np_inst1(e, v, d, out));
}

/// `| .app f a => .app (instantiate1 f v d) (instantiate1 a v d)`.
fn inst1_app(r: &mut Rule<'_>) {
    let [e, v, d, f, a, f2, a2, out] =
        ["e", "v", "d", "f", "a", "f_prime", "a_prime", "out"].map(|key| r.n(key));
    r.ex(e.clone(), APP, &[f.clone(), a.clone()]);
    r.ex(out.clone(), APP, &[f2.clone(), a2.clone()]);
    r.need_fact(np_inst1(f, v.clone(), d.clone(), f2));
    r.need_fact(np_inst1(a, v.clone(), d.clone(), a2));
    r.give_fact(np_inst1(e, v, d, out));
}

/// `| .lam ty body => .lam (instantiate1 ty v d) (instantiate1 body v (d + 1))`, and the same
/// for `.forallE` (`kind = PI`).
fn inst1_binder(r: &mut Rule<'_>, kind: u32) {
    let [e, v, d, t, b, t2, b2, out] =
        ["e", "v", "d", "t", "b", "t_prime", "b_prime", "out"].map(|key| r.n(key));
    r.ex(e.clone(), kind, &[t.clone(), b.clone()]);
    r.ex(out.clone(), kind, &[t2.clone(), b2.clone()]);
    r.need_fact(np_inst1(t, v.clone(), d.clone(), t2));
    r.need_fact(np_inst1(b, v.clone(), d.clone() + c(1), b2));
    r.give_fact(np_inst1(e, v, d, out));
}

/// `| .letE ty val body => .letE (instantiate1 ty v d) (instantiate1 val v d)
/// (instantiate1 body v (d + 1))`.
fn inst1_let(r: &mut Rule<'_>) {
    let [e, v, d, t, x, b, t2, x2, b2, out] = [
        "e", "v", "d", "t", "x", "b", "t_prime", "x_prime", "b_prime", "out",
    ]
    .map(|key| r.n(key));
    r.ex(e.clone(), LET, &[t.clone(), x.clone(), b.clone()]);
    r.ex(out.clone(), LET, &[t2.clone(), x2.clone(), b2.clone()]);
    r.need_fact(np_inst1(t, v.clone(), d.clone(), t2));
    r.need_fact(np_inst1(x, v.clone(), d.clone(), x2));
    r.need_fact(np_inst1(b, v.clone(), d.clone() + c(1), b2));
    r.give_fact(np_inst1(e, v, d, out));
}

/// `| .proj s i e => .proj s i (instantiate1 e v d)`.
fn inst1_proj(r: &mut Rule<'_>) {
    let [e, v, d, t, t2, out] = ["e", "v", "d", "t", "t_prime", "out"].map(|key| r.n(key));
    let [s, i, target] = r.ex(e.clone(), PROJ, &[]).fields;
    r.eq(target, t.clone());
    r.ex(out.clone(), PROJ, &[s, i, t2.clone()]);
    r.need_fact(np_inst1(t, v.clone(), d.clone(), t2));
    r.give_fact(np_inst1(e, v, d, out));
}
