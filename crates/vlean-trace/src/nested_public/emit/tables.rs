//! The `tables` rows (`docs/nested-public/tables.json`). Not emitted yet; see the how-to of
//! [`super`].

use vlean_conleche::expr::Expr;
use vlean_conleche::judgment::readings::ResolvesAt;

use super::cx::Cx;

/// Whether this module emits the family's rows (rather than stating its facts).
pub const EMITS: bool = false;

/// The family's roots among the certificate's judgments.
pub fn roots(_: &mut Cx) {}

/// `NpRes(K, lvl, e)`: `ResolvesAt source view(lvl) e` (J-RES).
pub fn res(cx: &mut Cx, lvl: u64, e: &Expr, _: &ResolvesAt) {
    let (k, ei) = (cx.key, cx.e(e));
    cx.assume("NpRes", &[k[0], k[1], lvl, ei]);
}
