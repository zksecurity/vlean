//! The `occur` rules of the nested public certificate (`docs/nested-public/occur.md`): scans of a
//! term and structural disequality (N2 §1.3).

use super::contract::{cl_neq, np_lv_neq_a, np_neq};
use crate::air::{c, Bus, E};
use crate::rule::Rule;
use crate::store::*;

pub(super) fn build(r: &mut Rule<'_>, rule: &str) {
    match rule {
        "np-occur-neq-bvar" => neq_bvar(r),
        "np-occur-neq-fvar-level" => neq_fvar_level(r),
        "np-occur-neq-fvar-type" => neq_fvar_type(r),
        "np-occur-neq-sort" => neq_sort(r),
        "np-occur-neq-const-slot" => neq_const_slot(r),
        "np-occur-neq-const-levels" => neq_const_levels(r),
        "np-occur-neq-app-f" => neq_binary_first(r, APP),
        "np-occur-neq-app-a" => neq_binary_second(r, APP),
        "np-occur-neq-lam-d" => neq_binary_first(r, LAM),
        "np-occur-neq-lam-b" => neq_binary_second(r, LAM),
        "np-occur-neq-pi-d" => neq_binary_first(r, PI),
        "np-occur-neq-pi-b" => neq_binary_second(r, PI),
        "np-occur-neq-let-t" => neq_let_t(r),
        "np-occur-neq-let-v" => neq_let_v(r),
        "np-occur-neq-let-b" => neq_let_b(r),
        "np-occur-neq-nat" => neq_literal(r, NAT),
        "np-occur-neq-str" => neq_literal(r, STR),
        "np-occur-neq-lit-kind" => neq_lit_kind(r),
        "np-occur-neq-proj-slot" => neq_proj_slot(r),
        "np-occur-neq-proj-idx" => neq_proj_idx(r),
        "np-occur-neq-proj-e" => neq_proj_e(r),
        "np-occur-neq-kind" => neq_kind(r),
        _ => unreachable!("{rule} has no occur implementation"),
    }
}

/// `a ≠ b` for two field values (naturals, slot ids, kinds).
fn differ(r: &mut Rule<'_>, a: E, b: E) {
    let same = r.s.is_zero(&r.g, a - b);
    r.eq(same, c(0));
}

/// The two compared terms `x`, `y` of an `NpNeq` row.
fn pair(r: &mut Rule<'_>) -> (E, E) {
    (r.n("x"), r.n("y"))
}

/// The fields of `x` and of `y`, both of kind `kind`.
fn both(r: &mut Rule<'_>, kind: u32) -> ([E; 3], [E; 3]) {
    let (x, y) = pair(r);
    let left = r.ex(x, kind, &[]).fields;
    let right = r.ex(y, kind, &[]).fields;
    (left, right)
}

fn conclude(r: &mut Rule<'_>) {
    let (x, y) = pair(r);
    r.give_fact(np_neq(x, y));
}

/// con-leche `Expr.decEq` (`Kernel/Expr.lean:884`), `| .bvar x0, .bvar y0 => if h0 : x0 = y0 …
/// else isFalse`.
fn neq_bvar(r: &mut Rule<'_>) {
    let ([i, ..], [j, ..]) = both(r, BVAR);
    differ(r, i, j);
    conclude(r);
}

/// `Expr.decEq`, `| .fvar x0 x1, .fvar y0 y1 => if h0 : x0 = y0 then … else isFalse`.
fn neq_fvar_level(r: &mut Rule<'_>) {
    let ([i, ..], [j, ..]) = both(r, FVAR);
    differ(r, i, j);
    conclude(r);
}

/// `Expr.decEq`, `| .fvar x0 x1, .fvar y0 y1 => if h0 : x0 = y0 then match decEq x1 y1 with
/// | isFalse h => isFalse …`.
fn neq_fvar_type(r: &mut Rule<'_>) {
    let ([i, t, _], [j, u, _]) = both(r, FVAR);
    r.eq(i, j);
    r.need_fact(np_neq(t, u));
    conclude(r);
}

/// `Expr.decEq`, `| .sort x0, .sort y0 => if h0 : x0 = y0 … else isFalse`; the levels differ
/// structurally (`ClNeq`).
fn neq_sort(r: &mut Rule<'_>) {
    let ([l, ..], [m, ..]) = both(r, SORT);
    r.need_fact(cl_neq(l, m));
    conclude(r);
}

/// `Expr.decEq`, `| .const x0 x1, .const y0 y1 => if h0 : x0 = y0 then … else isFalse`; names
/// compare as slot ids.
fn neq_const_slot(r: &mut Rule<'_>) {
    let ([s, ..], [t, ..]) = both(r, CONST);
    differ(r, s, t);
    conclude(r);
}

/// `Expr.decEq`, `| .const x0 x1, .const y0 y1 => if h0 : x0 = y0 then if h1 : x1 = y1 then …
/// else isFalse`; the level lists differ structurally (`NpLvNeqA`).
fn neq_const_levels(r: &mut Rule<'_>) {
    let ([s, us, _], [t, vs, _]) = both(r, CONST);
    r.eq(s, t);
    r.need_fact(np_lv_neq_a(us, vs));
    conclude(r);
}

/// `Expr.decEq`, `| .app x0 x1, .app y0 y1 => match decEq x0 y0 with | isFalse h => isFalse …`,
/// and the same for `.lam` and `.forallE` (`kind = LAM, PI`).
fn neq_binary_first(r: &mut Rule<'_>, kind: u32) {
    let ([a, ..], [b, ..]) = both(r, kind);
    r.need_fact(np_neq(a, b));
    conclude(r);
}

/// `Expr.decEq`, `| .app x0 x1, .app y0 y1 => match decEq x0 y0 with … | isTrue h0 => match
/// decEq x1 y1 with | isFalse h => isFalse …`, and the same for `.lam` and `.forallE`.
fn neq_binary_second(r: &mut Rule<'_>, kind: u32) {
    let ([a0, a1, _], [b0, b1, _]) = both(r, kind);
    r.eq(a0, b0);
    r.need_fact(np_neq(a1, b1));
    conclude(r);
}

/// `Expr.decEq`, `| .letE x0 x1 x2, .letE y0 y1 y2 => match decEq x0 y0 with | isFalse h =>
/// isFalse …`.
fn neq_let_t(r: &mut Rule<'_>) {
    let ([a, ..], [b, ..]) = both(r, LET);
    r.need_fact(np_neq(a, b));
    conclude(r);
}

/// `Expr.decEq`, `.letE`: `| isTrue h0 => match decEq x1 y1 with | isFalse h => isFalse …`.
fn neq_let_v(r: &mut Rule<'_>) {
    let ([a0, a1, _], [b0, b1, _]) = both(r, LET);
    r.eq(a0, b0);
    r.need_fact(np_neq(a1, b1));
    conclude(r);
}

/// `Expr.decEq`, `.letE`: `| isTrue h1 => match decEq x2 y2 with | isFalse h => isFalse …`.
fn neq_let_b(r: &mut Rule<'_>) {
    let ([a0, a1, a2], [b0, b1, b2]) = both(r, LET);
    r.eq(a0, b0);
    r.eq(a1, b1);
    r.need_fact(np_neq(a2, b2));
    conclude(r);
}

/// `Expr.decEq`, `| .lit x0, .lit y0 => if h0 : x0 = y0 … else isFalse`, through
/// `Literal.decEq` (`Kernel/Expr.lean:144`): `| .natVal n, .natVal m => if h : n = m … else
/// isFalse` (`kind = NAT`) and `| .strVal s, .strVal t => …` (`kind = STR`). The payloads are
/// compared by the validated literal digests of `ExprHash` (`literal.rs` `literal_hash`), never
/// by the unconstrained `LiteralCommit` witness of the store row.
fn neq_literal(r: &mut Rule<'_>, kind: u32) {
    let (x, y) = pair(r);
    both(r, kind);
    let left: [E; 8] = r.s.record(Bus::ExprHash, x, &r.g);
    let right: [E; 8] = r.s.record(Bus::ExprHash, y, &r.g);
    let same = r.s.digest_equal(&r.g, &left, &right);
    r.eq(same, c(0));
    conclude(r);
}

/// Whether `kind` is a literal kind (`NAT` or `STR`), on the row's gate.
fn is_literal(r: &mut Rule<'_>, kind: E) -> E {
    let nat = r.s.is_zero(&r.g, kind.clone() - c(NAT));
    let string = r.s.is_zero(&r.g, kind - c(STR));
    nat + string
}

/// `Literal.decEq`, `| .natVal _, .strVal _ | .strVal _, .natVal _ => isFalse`: both terms are
/// literals of different kinds.
fn neq_lit_kind(r: &mut Rule<'_>) {
    let (x, y) = pair(r);
    let kx = expression(&mut r.s, &r.g, x).kind;
    let ky = expression(&mut r.s, &r.g, y).kind;
    let (lx, ly) = (is_literal(r, kx.clone()), is_literal(r, ky.clone()));
    r.eq(lx, c(1));
    r.eq(ly, c(1));
    differ(r, kx, ky);
    conclude(r);
}

/// `Expr.decEq`, `| .proj x0 x1 x2, .proj y0 y1 y2 => if h0 : x0 = y0 then … else isFalse`.
fn neq_proj_slot(r: &mut Rule<'_>) {
    let ([s, ..], [t, ..]) = both(r, PROJ);
    differ(r, s, t);
    conclude(r);
}

/// `Expr.decEq`, `.proj`: `if h0 : x0 = y0 then if h1 : x1 = y1 then … else isFalse`.
fn neq_proj_idx(r: &mut Rule<'_>) {
    let ([s, i, _], [t, j, _]) = both(r, PROJ);
    r.eq(s, t);
    differ(r, i, j);
    conclude(r);
}

/// `Expr.decEq`, `.proj`: `if h1 : x1 = y1 then match decEq x2 y2 with | isFalse h => isFalse …`.
fn neq_proj_e(r: &mut Rule<'_>) {
    let ([s, i, a], [t, j, b]) = both(r, PROJ);
    r.eq(s, t);
    r.eq(i, j);
    r.need_fact(np_neq(a, b));
    conclude(r);
}

/// `Expr.decEq`, the final alternatives `| .bvar .., .fvar .. | …`: different constructors. Two
/// literals have one constructor `.lit` and are compared by `Literal.decEq` instead.
fn neq_kind(r: &mut Rule<'_>) {
    let (x, y) = pair(r);
    let kx = expression(&mut r.s, &r.g, x).kind;
    let ky = expression(&mut r.s, &r.g, y).kind;
    let (lx, ly) = (is_literal(r, kx.clone()), is_literal(r, ky.clone()));
    let both_literal = r.s.and(lx, ly);
    r.eq(both_literal, c(0));
    differ(r, kx, ky);
    conclude(r);
}
