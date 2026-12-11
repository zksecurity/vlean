//! Facts of the `level` and `occur` families that the `shift`, `tele` and `apps` rows read, stated
//! by hand until those families emit (see the how-to of [`super`]). Each function computes the
//! fact with con-leche's function and states it with [`Cx::assume`]; when the owning family emits,
//! its own function replaces the one here at every call.

use vlean_conleche::expr::Expr;
use vlean_conleche::level::{self, Level};
use vlean_conleche::Name;

use super::cx::Cx;

/// `NpLSubst(l, us, out)`: `out = Level.subst ps us l`, for a view entry's level `l` over its
/// universe names `ps` (stored raw) and judged levels `us`.
pub fn lsubst(cx: &mut Cx, ps: &[Name], l: &Level, us: &[Level]) -> Level {
    let out = level::subst(ps, us, l);
    let ids = [cx.l_in(l, ps), cx.ls(us), cx.l(&out)];
    cx.assume("NpLSubst", &ids);
    out
}

/// `NpLSubstA(vs, us, out)`: `out = vs.map (Level.subst ps us)`, `vs` raw over `ps`, `us` judged.
pub fn lsubst_a(cx: &mut Cx, ps: &[Name], vs: &[Level], us: &[Level]) -> Vec<Level> {
    let out: Vec<Level> = vs.iter().map(|v| level::subst(ps, us, v)).collect();
    let vi: Vec<_> = vs.iter().map(|v| cx.l_in(v, ps)).collect();
    let ids = [cx.la(&vi), cx.ls(us), cx.ls(&out)];
    cx.assume("NpLSubstA", &ids);
    out
}

/// `NpLvNeqA(us, vs)`: the judged level lists `us` and `vs` differ structurally.
pub fn lv_neq_a(cx: &mut Cx, us: &[Level], vs: &[Level]) {
    assert!(us != vs, "NpLvNeqA at equal level lists");
    let ids = [cx.ls(us), cx.ls(vs)];
    cx.assume("NpLvNeqA", &ids);
}

/// `NpNeq(x, y)`: the judged terms `x` and `y` differ structurally.
pub fn neq(cx: &mut Cx, x: &Expr, y: &Expr) {
    assert!(x != y, "NpNeq at equal terms");
    let ids = [cx.e(x), cx.e(y)];
    cx.assume("NpNeq", &ids);
}
