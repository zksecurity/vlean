//! Facts of the `occur` family that the `shift`, `tele` and `apps` rows read, stated by hand until
//! that family emits (see the how-to of [`super`]). Each function computes the fact with
//! con-leche's function and states it with [`Cx::assume`]; when the owning family emits, its own
//! function replaces the one here at every call.

use vlean_conleche::expr::Expr;

use super::cx::Cx;

/// `NpNeq(x, y)`: the judged terms `x` and `y` differ structurally.
pub fn neq(cx: &mut Cx, x: &Expr, y: &Expr) {
    assert!(x != y, "NpNeq at equal terms");
    let ids = [cx.e(x), cx.e(y)];
    cx.assume("NpNeq", &ids);
}
