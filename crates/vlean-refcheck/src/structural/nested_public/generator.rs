//! Replay of the `generator` rules of the nested public certificate (`docs/nested-public/generator.md`):
//! con-leche's recursor generator (`Kernel/Inductives/GenRec.lean`) and the generator input
//! `pubGenWithData` of the relaxed certificate.

use vlean_cert::RuleInstance;

use super::NpFact;
use crate::structural::Structural;
use crate::{natural, number, require, Error, Result, Stores};

/// The fact a `generator` row concludes.
pub(super) fn conclusion(row: &RuleInstance) -> Option<NpFact> {
    let n = |name| number(&row.fields, name);
    let (b, f) = (n("block"), n("first"));
    Some(match row.rule.as_str() {
        "np-generator-scan-nil" => NpFact::NpMinorScan(b, f, n("c"), n("ctor"), 0, 0, 0),
        "np-generator-scan-hit" => {
            NpFact::NpMinorScan(b, f, n("c"), n("ctor"), n("s") + 1, n("hits") + 1, n("s"))
        }
        "np-generator-scan-miss" | "np-generator-scan-motive" => {
            NpFact::NpMinorScan(b, f, n("c"), n("ctor"), n("s") + 1, n("hits"), n("at"))
        }
        "np-generator-minorslot" => NpFact::NpMinorSlot(b, f, n("c"), n("ctor"), n("s")),
        "np-generator-ihscan-nil" => NpFact::NpIhScan(b, f, n("s"), n("i"), 0, 0, 0),
        "np-generator-ihscan-hit" => {
            NpFact::NpIhScan(b, f, n("s"), n("i"), n("l") + 1, n("hits") + 1, n("cls"))
        }
        "np-generator-ihscan-miss" => {
            NpFact::NpIhScan(b, f, n("s"), n("i"), n("l") + 1, n("hits"), n("t"))
        }
        _ => return None,
    })
}

/// Check an unranked `generator` row: the case of the con-leche function that the rule names.
pub(super) fn validate(s: &Structural, row: &RuleInstance, _stores: &Stores<'_>) -> Result<()> {
    let rule = row.rule.as_str();
    match rule {
        "np-generator-scan-nil" | "np-generator-ihscan-nil" => Ok(()),
        _ if rule.starts_with("np-generator-scan-") => scan(s, row),
        "np-generator-minorslot" => {
            let n = |name| number(&row.fields, name);
            let h = hdr(s, row)?;
            s.np(NpFact::NpMinorScan(
                n("block"),
                n("first"),
                n("c"),
                n("ctor"),
                h[N_SLOTS],
                1,
                n("s"),
            ))
        }
        "np-generator-ihscan-hit" | "np-generator-ihscan-miss" => ihscan(s, row),
        _ => Err(Error(format!("unsupported generator rule {rule}"))),
    }
}

/// Positions in the header returned by [`hdr`].
const N_SLOTS: usize = 7;

/// The header fields of a row (`hdr_*`), in `NpHdr` order, read as the premise `NpHdr(K, …)`.
fn hdr(s: &Structural, row: &RuleInstance) -> Result<[u64; 16]> {
    let h = [
        "q",
        "nu",
        "n_p",
        "large",
        "k",
        "n_recs",
        "n_aux",
        "n_slots",
        "n_cls",
        "n_minors",
        "n_rules_tot",
        "n_tbls",
        "rec_prefix",
        "sort",
        "is_prop",
        "recursive",
    ]
    .map(|name| number(&row.fields, &format!("hdr_{name}")));
    let [q, nu, n_p, large, k, n_recs, n_aux, n_slots, n_cls, n_minors, n_rules_tot, n_tbls, rec_prefix, sort, is_prop, recursive] =
        h;
    let n = |name| number(&row.fields, name);
    s.np(NpFact::NpHdr(
        n("block"),
        n("first"),
        q,
        nu,
        n_p,
        large,
        k,
        n_recs,
        n_aux,
        n_slots,
        n_cls,
        n_minors,
        n_rules_tot,
        n_tbls,
        rec_prefix,
        sort,
        is_prop,
        recursive,
    ))?;
    Ok(h)
}

/// The slot entry `NpSlot(K, s, motive, …, cls, ctor, nIhs)` with its other fields read from the
/// row's fields `{p}ind`, `{p}lvls`, `{p}ds`, `{p}n_ihs`; returns `nIhs`.
fn slot_entry(
    s: &Structural,
    row: &RuleInstance,
    p: &str,
    [slot, motive, cls, ctor]: [u64; 4],
) -> Result<u64> {
    let n = |name: &str| number(&row.fields, &format!("{p}{name}"));
    let fact = NpFact::NpSlot(
        number(&row.fields, "block"),
        number(&row.fields, "first"),
        slot,
        motive,
        n("ind"),
        n("lvls"),
        n("ds"),
        cls,
        ctor,
        n("n_ihs"),
    );
    s.np(fact)?;
    Ok(n("n_ihs"))
}

/// `classMinorSlot`'s `filterMap` (`GenRec.lean:221–224`) at slot `s`.
fn scan(s: &Structural, row: &RuleInstance) -> Result<()> {
    let n = |name| number(&row.fields, name);
    let (b, f, cls, ctor, slot) = (n("block"), n("first"), n("c"), n("ctor"), n("s"));
    s.np(NpFact::NpMinorScan(
        b,
        f,
        cls,
        ctor,
        slot,
        n("hits"),
        n("at"),
    ))?;
    match row.rule.as_str() {
        "np-generator-scan-hit" => slot_entry(s, row, "", [slot, 0, cls, ctor]).map(drop),
        "np-generator-scan-miss" => {
            let (cls2, ctor2) = (n("cls"), n("sctor"));
            slot_entry(s, row, "", [slot, 0, cls2, ctor2])?;
            require(
                !(cls2 == cls && ctor2 == ctor),
                "np-generator-scan-miss at a matching minor premise",
            )
        }
        _ => slot_entry(s, row, "", [slot, 1, n("cls"), n("sctor")]).map(drop),
    }
}

/// `classFieldsOf`'s `ihs.filter (·.1 == i)` (`GenRec.lean:243`) at IH `l` of slot `s`.
fn ihscan(s: &Structural, row: &RuleInstance) -> Result<()> {
    let n = |name| number(&row.fields, name);
    let (b, f, slot, i, l) = (n("block"), n("first"), n("s"), n("i"), n("l"));
    s.np(NpFact::NpIhScan(b, f, slot, i, l, n("hits"), n("t")))?;
    s.np(NpFact::NpIh(b, f, slot, l, n("field"), n("cls")))?;
    natural(l + 1)?;
    if row.rule == "np-generator-ihscan-hit" {
        require(n("field") == i, "np-generator-ihscan-hit at another field")
    } else {
        require(n("field") != i, "np-generator-ihscan-miss at the field")
    }
}
