//! The `level` rows (`docs/nested-public/level.json`). Not emitted yet: every function states its
//! fact (see the how-to of [`super`]); the result is con-leche's function, computed here.

use vlean_conleche::level::{self, Level};

use super::cx::Cx;

/// Whether this module emits the family's rows (rather than stating its facts).
pub const EMITS: bool = false;

/// The family's roots among the certificate's judgments.
pub fn roots(_: &mut Cx) {}

/// The `Option Bool` code of N2 §0: 0 none, 1 some false, 2 some true.
pub fn code(x: Option<bool>) -> u64 {
    match x {
        None => 0,
        Some(false) => 1,
        Some(true) => 2,
    }
}

/// `ClEq(l, r, res)`: `isEquiv l r = res` (judged levels).
pub fn cl_eq(cx: &mut Cx, l: &Level, r: &Level) -> Option<bool> {
    let res = level::is_equiv(l, r);
    let ids = [cx.l(l), cx.l(r), code(res)];
    cx.assume("ClEq", &ids);
    res
}
