//! The `view` rows (`docs/nested-public/view.json`). Not emitted yet: every function states its
//! fact (see the how-to of [`super`]). An entry's fact is stated at the lowest view level that
//! resolves it (N2 §1.7: a reader at `view(b)` reads any `lvl ≤ view(b)`).

use vlean_conleche::env::{ConstantInfo, ConstantVal};
use vlean_conleche::expr::Expr;
use vlean_conleche::{len, Name};

use super::cx::Cx;

/// Whether this module emits the family's rows (rather than stating its facts).
pub const EMITS: bool = false;

/// The family's roots among the certificate's judgments.
pub fn roots(_: &mut Cx) {}

/// `NpViewAny(K, lvl, c, arity, type)` for the entry of `c`: its level and its record.
pub fn any(cx: &mut Cx, c: Name) -> (u64, ConstantInfo) {
    let (lvl, ci) = cx.entry(c);
    let arity = len(ci.to_constant_val().level_params.len());
    let (key, slot, ty) = (cx.key, cx.slot(c), cx.entry_type(&ci));
    cx.assume("NpViewAny", &[key[0], key[1], lvl, slot, arity, ty]);
    (lvl, ci)
}

/// `NpViewDefn(K, lvl, c, arity, type, value)` for the definition `c`: its level, its constant
/// and its value (over the constant's universe names).
pub fn defn(cx: &mut Cx, c: Name) -> (u64, ConstantVal, Expr) {
    let (lvl, ci) = cx.entry(c);
    let ConstantInfo::DefnInfo(cv, value, _) = ci.clone() else {
        panic!("the constant {c} is not a definition in its view");
    };
    let arity = len(cv.level_params.len());
    let (key, slot, ty) = (cx.key, cx.slot(c), cx.entry_type(&ci));
    let v = cx.e_in(&value, &cv.level_params);
    cx.assume("NpViewDefn", &[key[0], key[1], lvl, slot, arity, ty, v]);
    (lvl, cv, value)
}

/// `NpStage(K, s, c, fam)`: `c` is a family (`fam = 1`) or a stuck constant (`fam = 0`) at stage
/// `s`.
pub fn stage(cx: &mut Cx, s: u64, c: Name, fam: u64) {
    let (key, slot) = (cx.key, cx.slot(c));
    cx.assume("NpStage", &[key[0], key[1], s, slot, fam]);
}

/// `NpLit(K, str, slot)`: literal support for nat (`str = 0`) or string (`str = 1`) at `slot`.
pub fn lit(cx: &mut Cx, str_: u64, c: Name) {
    let (key, slot) = (cx.key, cx.slot(c));
    cx.assume("NpLit", &[key[0], key[1], str_, slot]);
}
