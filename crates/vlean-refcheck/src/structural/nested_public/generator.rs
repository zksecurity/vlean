//! Replay of the `generator` rules of the nested public certificate (`docs/nested-public/generator.md`):
//! con-leche's recursor generator (`Kernel/Inductives/GenRec.lean`) and the generator input
//! `pubGenWithData` of the relaxed certificate.

use vlean_cert::{ExprNode, RuleInstance};

use super::NpFact;
use crate::structural::{Fact, Structural};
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
        "np-generator-scan-miss-cls"
        | "np-generator-scan-miss-ctor"
        | "np-generator-scan-motive" => {
            NpFact::NpMinorScan(b, f, n("c"), n("ctor"), n("s") + 1, n("hits"), n("at"))
        }
        "np-generator-minorslot" => NpFact::NpMinorSlot(b, f, n("c"), n("ctor"), n("s")),
        "np-generator-ihscan-nil" => NpFact::NpIhScan(b, f, n("s"), n("i"), n("n_ihs"), 0, 0),
        "np-generator-ihscan-hit" => {
            NpFact::NpIhScan(b, f, n("s"), n("i"), n("l"), n("hits") + 1, n("cls"))
        }
        "np-generator-ihscan-miss" => {
            NpFact::NpIhScan(b, f, n("s"), n("i"), n("l"), n("hits"), n("t"))
        }
        "np-generator-fields-nil" | "np-generator-fields-ord" | "np-generator-fields-rec" => {
            NpFact::NpFieldsOf(b, f, n("c"), n("j"), n("s"), n("fvs"), n("i"))
        }
        "np-generator-formerty-member" | "np-generator-formerty-outside" => {
            NpFact::NpFormerTy(b, f, n("c"))
        }
        "np-generator-ctor-member" | "np-generator-ctor-outside" => {
            NpFact::NpCtorGen(b, f, n("c"), n("j"))
        }
        "np-generator-ctorgenall-nil" => NpFact::NpCtorGenAll(b, f, n("c"), n("n_ctors")),
        "np-generator-ctorgenall-cons" => NpFact::NpCtorGenAll(b, f, n("c"), n("j")),
        _ => return None,
    })
}

/// Check an unranked `generator` row: the case of the con-leche function that the rule names.
pub(super) fn validate(s: &Structural, row: &RuleInstance, stores: &Stores<'_>) -> Result<()> {
    let rule = row.rule.as_str();
    match rule {
        "np-generator-scan-nil" => Ok(()),
        "np-generator-ihscan-nil" => {
            let n = |name| number(&row.fields, name);
            slot_entry(s, row, "", [n("s"), 0, n("cls"), n("sctor")]).map(drop)
        }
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
        "np-generator-fields-nil" => {
            let n = |name| number(&row.fields, name);
            require(
                stores.expression_arrays.get(n("fvs"))?.len <= n("i"),
                "np-generator-fields-nil before the end of the fields",
            )
        }
        "np-generator-fields-ord" | "np-generator-fields-rec" => fields_of(s, row, stores),
        "np-generator-formerty-member" | "np-generator-formerty-outside" => {
            formerty(s, row, stores)
        }
        "np-generator-ctor-member" | "np-generator-ctor-outside" => ctor(s, row),
        "np-generator-ctorgenall-nil" => cls_entry(s, row, number(&row.fields, "member")).map(drop),
        "np-generator-ctorgenall-cons" => {
            let n = |name| number(&row.fields, name);
            let (b, f, cls, j) = (n("block"), n("first"), n("c"), n("j"));
            s.np(NpFact::NpCtorGen(b, f, cls, j))?;
            s.np(NpFact::NpCtorGenAll(b, f, cls, natural(j + 1)?))
        }
        _ => Err(Error(format!("unsupported generator rule {rule}"))),
    }
}

/// Positions in the header returned by [`hdr`].
const N_P: usize = 2;
const K: usize = 4;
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
        "np-generator-scan-miss-cls" => {
            slot_entry(s, row, "", [slot, 0, n("cls"), n("sctor")])?;
            require(n("cls") != cls, "np-generator-scan-miss-cls at the class")
        }
        "np-generator-scan-miss-ctor" => {
            slot_entry(s, row, "", [slot, 0, cls, n("sctor")])?;
            require(
                n("sctor") != ctor,
                "np-generator-scan-miss-ctor at the constructor",
            )
        }
        _ => slot_entry(s, row, "", [slot, 1, n("cls"), n("sctor")]).map(drop),
    }
}

/// `classFieldsOf`'s `ihs.filter (·.1 == i)` (`GenRec.lean:243`) at `a :: l = ihs.drop l`.
fn ihscan(s: &Structural, row: &RuleInstance) -> Result<()> {
    let n = |name| number(&row.fields, name);
    let (b, f, slot, i, l) = (n("block"), n("first"), n("s"), n("i"), n("l"));
    s.np(NpFact::NpIh(b, f, slot, l, n("field"), n("cls")))?;
    s.np(NpFact::NpIhScan(
        b,
        f,
        slot,
        i,
        natural(l + 1)?,
        n("hits"),
        n("t"),
    ))?;
    if row.rule == "np-generator-ihscan-hit" {
        require(n("field") == i, "np-generator-ihscan-hit at another field")
    } else {
        require(n("field") != i, "np-generator-ihscan-miss at the field")
    }
}

/// `classFieldsOf` (`GenRec.lean:241–250`) at field `i`: `w = f.fvarTypeD` for the opened `f`, the
/// `match w.nestOcc p.memberNames 0 0, ihs.filter (·.1 == i)` case the rule names.
fn fields_of(s: &Structural, row: &RuleInstance, stores: &Stores<'_>) -> Result<()> {
    let n = |name| number(&row.fields, name);
    let (b, f, cls, j, slot, fvs, i) = (
        n("block"),
        n("first"),
        n("c"),
        n("j"),
        n("s"),
        n("fvs"),
        n("i"),
    );
    s.premise(Fact::Get(fvs, i, n("f")))?;
    let w = n("w");
    require(
        stores.expressions.get(n("f"))?.node
            == ExprNode::Fvar {
                level: n("fidx"),
                ty: w,
            },
        "np-generator-fields: the field is not an opened variable of type w",
    )?;
    if row.rule == "np-generator-fields-ord" {
        s.np(NpFact::NpOcc(w, b, 0, 0, 0))?;
        s.np(NpFact::NpIhScan(b, f, slot, i, 0, 0, 0))?;
        s.np(NpFact::NpKind(b, f, cls, j, i, 0, n("kt"), n("ktele")))?;
    } else {
        let (t, tele) = (n("t"), n("tele"));
        s.np(NpFact::NpOcc(w, b, 0, 0, 1))?;
        s.np(NpFact::NpIhScan(b, f, slot, i, 0, 1, t))?;
        s.np(NpFact::NpPiAll(w, tele, n("pds"), n("pres")))?;
        s.np(NpFact::NpKind(b, f, cls, j, i, 1, t, tele))?;
    }
    s.np(NpFact::NpFieldsOf(b, f, cls, j, slot, fvs, natural(i + 1)?))
}

/// The class entry `NpCls(K, c, …, member, …)` read from the row's class fields; returns
/// `[ind, lvls, ds, nPc, nIdx, nCtors, formerTy]`.
fn cls_entry(s: &Structural, row: &RuleInstance, member: u64) -> Result<[u64; 7]> {
    let n = |name| number(&row.fields, name);
    let f = ["ind", "lvls", "ds", "n_pc", "n_idx", "n_ctors", "former_ty"].map(n);
    let [ind, lvls, ds, n_pc, n_idx, n_ctors, former_ty] = f;
    s.np(NpFact::NpCls(
        n("block"),
        n("first"),
        n("c"),
        ind,
        lvls,
        ds,
        n_pc,
        n_idx,
        member,
        n_ctors,
        former_ty,
    ))?;
    Ok(f)
}

/// The class's `member` (`t + 1` for a member rule, else 0).
fn member(row: &RuleInstance) -> Result<u64> {
    if row.rule.ends_with("-member") {
        natural(number(&row.fields, "t") + 1)
    } else {
        Ok(0)
    }
}

/// `pubFormerTy` (`NestedPublicGenerator.lean:57–61`).
fn formerty(s: &Structural, row: &RuleInstance, stores: &Stores<'_>) -> Result<()> {
    let n = |name| number(&row.fields, name);
    let (b, f) = (n("block"), n("first"));
    let [ind, lvls, _, _, _, _, former_ty] = cls_entry(s, row, member(row)?)?;
    if row.rule == "np-generator-formerty-member" {
        s.np(NpFact::NpMem(
            b,
            f,
            n("t"),
            n("mslot"),
            n("m_n_idx"),
            n("m_n_ctors"),
            n("mtype"),
            former_ty,
        ))
    } else {
        let vtype = n("vtype");
        s.np(NpFact::NpViewInd(
            b,
            f,
            0,
            ind,
            n("arity"),
            vtype,
            n("nparams"),
            n("v_n_idx"),
            n("all"),
            n("ctors"),
        ))?;
        s.np(NpFact::NpPiAll(vtype, n("pn"), n("pds"), n("pres")))?;
        require(
            matches!(
                stores.expressions.get(n("pres"))?.node,
                ExprNode::Sort { .. }
            ),
            "np-generator-formerty-outside: the former is definition-headed",
        )?;
        s.np(NpFact::NpLInst(vtype, lvls, former_ty))
    }
}

/// `pubCtorWith` (`NestedPublicWalkedGenerator.lean:23–30`).
fn ctor(s: &Structural, row: &RuleInstance) -> Result<()> {
    let n = |name| number(&row.fields, name);
    let (b, f, cls, j) = (n("block"), n("first"), n("c"), n("j"));
    let [_, lvls, ds, _, _, _, _] = cls_entry(s, row, member(row)?)?;
    let (slot, n_f, ty_d, ty_n, ms) = (n("slot"), n("n_f"), n("ty_d"), n("ty_n"), n("s"));
    s.np(NpFact::NpGenCtor(b, f, cls, j, slot, n_f, ty_d, ty_n, ms))?;
    let at = if row.rule == "np-generator-ctor-member" {
        s.np(NpFact::NpCtorE(
            b,
            f,
            n("t"),
            j,
            slot,
            n_f,
            n("ce_type"),
            n("ce_type_r"),
        ))?;
        n("ce_type_r")
    } else {
        let vtype = n("vtype");
        s.np(NpFact::NpViewCtor(
            b,
            f,
            0,
            slot,
            n("arity"),
            vtype,
            n("v_np"),
            n("v_nf"),
            n("parent"),
        ))?;
        s.np(NpFact::NpLInst(vtype, lvls, n("at")))?;
        n("at")
    };
    s.np(NpFact::NpInstPis(ds, at, ty_d))?;
    s.np(NpFact::NpMinorSlot(b, f, cls, slot, ms))?;
    let h = hdr(s, row)?;
    s.np(NpFact::NpOpen(
        ty_n,
        n_f,
        natural(h[N_P] + h[K])?,
        n("fvs"),
        n("body"),
    ))?;
    s.np(NpFact::NpFieldsOf(b, f, cls, j, ms, n("fvs"), 0))
}
