//! The `header` rows (`docs/nested-public/header.json`). Not emitted yet: every function states
//! its fact (see the how-to of [`super`]), with values computed from the witness.

use vlean_conleche::classes::ClassSlot;
use vlean_conleche::layout::shape;
use vlean_conleche::len;

use super::cx::Cx;

/// Whether this module emits the family's rows (rather than stating its facts).
pub const EMITS: bool = false;

/// The family's roots among the certificate's judgments.
pub fn roots(_: &mut Cx) {}

/// `NpHdr(K, q, nu, nP, L, k, nRecs, nAux, nSlots, nCls, nMinors, nRulesTot, nTbls, recPrefix,
/// sort, isProp, recursive)`: the 16 fields after `K` (N2 §1.6, `np-header-hdr`).
pub fn hdr(cx: &mut Cx) -> [u64; 16] {
    let x = cx.x;
    let b = &x.p.original;
    let sh = shape(&x.p, &x.w.sort);
    let k = len(b.members.len());
    let n_aux = len(x.p.auxiliary.len());
    let n_recs = k + n_aux;
    let n_rules_tot: u64 = x.p.recursors().iter().map(|r| len(r.rules.len())).sum();
    let n_minors = len(x
        .w
        .read
        .slots
        .iter()
        .filter(|s| matches!(s, ClassSlot::Minor(..)))
        .count());
    let sort = cx.l(&x.w.sort);
    let h = [
        cx.q,
        b.num_universes,
        b.num_params,
        cx.large(),
        k,
        n_recs,
        n_aux,
        len(x.w.read.slots.len()),
        len(x.w.classes.len()),
        n_minors,
        n_rules_tot,
        len(x.w.tables.len()),
        b.num_params + n_recs + n_rules_tot,
        sort,
        u64::from(sh.is_prop),
        u64::from(b.recursive),
    ];
    let mut values = cx.key.to_vec();
    values.extend_from_slice(&h);
    cx.assume("NpHdr", &values);
    h
}
