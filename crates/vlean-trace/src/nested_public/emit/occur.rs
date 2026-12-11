//! The `occur` rows (`docs/nested-public/occur.json`). Not emitted yet: every function states its
//! fact (see the how-to of [`super`]).

use vlean_conleche::expr::Expr;

use super::cx::Cx;

/// Whether this module emits the family's rows (rather than stating its facts).
pub const EMITS: bool = false;

/// The family's roots among the certificate's judgments.
pub fn roots(_: &mut Cx) {}

/// `NpLpIn(e, lo, hi)`: `allLevelParamsDefined ps e` for the positional range `ps = [lo, hi)`
/// (judged term `e`).
pub fn lp_in(cx: &mut Cx, e: &Expr, lo: u64, hi: u64) {
    let ids = [cx.e(e), lo, hi];
    cx.assume("NpLpIn", &ids);
}

/// `NpLBB(e, k)`: `e.looseBVarsBounded k = true` (judged term `e`).
pub fn lbb(cx: &mut Cx, e: &Expr, k: u64) {
    assert!(vlean_conleche::expr::loose_bvars_bounded(k, e));
    let ids = [cx.e(e), k];
    cx.assume("NpLBB", &ids);
}
