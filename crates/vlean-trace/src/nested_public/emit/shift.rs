//! The `shift` rows (`docs/nested-public/shift.json`). Not emitted yet: every function states its
//! fact (see the how-to of [`super`]); the result is con-leche's function, computed here.

use vlean_conleche::expr::{self, Expr};
use vlean_conleche::level::Level;
use vlean_conleche::{Name, Nat};

use super::cx::Cx;

/// Whether this module emits the family's rows (rather than stating its facts).
pub const EMITS: bool = false;

/// The family's roots among the certificate's judgments.
pub fn roots(_: &mut Cx) {}

/// `NpInst1(e, v, d, out)`: `out = e.instantiate1 v d` (judged terms).
pub fn inst1(cx: &mut Cx, e: &Expr, v: &Expr, d: Nat) -> Expr {
    let out = expr::instantiate1(e, v, d);
    let ids = [cx.e(e), cx.e(v), d, cx.e(&out)];
    cx.assume("NpInst1", &ids);
    out
}

/// `NpInstL(e, vs, d, out)`: `out = e.instantiateList vs d` (judged terms).
pub fn inst_l(cx: &mut Cx, e: &Expr, vs: &[Expr], d: Nat) -> Expr {
    let out = expr::instantiate_list(e, vs, d);
    let ids = [cx.e(e), cx.es(vs), d, cx.e(&out)];
    cx.assume("NpInstL", &ids);
    out
}

/// `NpAbs1(e, i, k, out)`: `out = e.abstract1 i k` (judged terms).
pub fn abs1(cx: &mut Cx, e: &Expr, i: Nat, k: Nat) -> Expr {
    let out = expr::abstract1(e, i, k);
    let ids = [cx.e(e), i, k, cx.e(&out)];
    cx.assume("NpAbs1", &ids);
    out
}

/// `NpLInst(raw, us, out)`: `out = instantiateLevelParams ps us (encode ps raw)`, for a view
/// entry's term `e` over its universe names `ps` (stored raw) and judged levels `us`.
pub fn linst(cx: &mut Cx, ps: &[Name], e: &Expr, us: &[Level]) -> Expr {
    let out = expr::instantiate_level_params(ps, us, e);
    let ids = [cx.e_in(e, ps), cx.ls(us), cx.e(&out)];
    cx.assume("NpLInst", &ids);
    out
}
