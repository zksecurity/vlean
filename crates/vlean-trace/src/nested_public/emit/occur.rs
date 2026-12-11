//! The `occur` rows (`docs/nested-public/occur.json`). Not emitted yet: every function states its
//! fact (see the how-to of [`super`]).

use vlean_conleche::expr::Expr;

use super::cx::Cx;

/// Whether this module emits the family's rows (rather than stating its facts).
pub const EMITS: bool = false;

/// The family's roots among the certificate's judgments.
pub fn roots(_: &mut Cx) {}

/// `NpLpLow(e, lo)`: every universe parameter of the judged term `e` has raw index `≥ lo`.
pub fn lp_low(cx: &mut Cx, e: &Expr, lo: u64) {
    let ids = [cx.e(e), lo];
    cx.assume("NpLpLow", &ids);
}
