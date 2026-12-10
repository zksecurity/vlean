//! Replay of the `header` rules of the nested public certificate (`docs/nested-public/header.md`).
//!
//! The replay checks each row's own constraints and the facts it reads that some row concludes
//! here. A row gives several facts (the entry, chain tokens, `np-header-hdr`'s `NpHdrA` and
//! `NpGenHdr`, `np-header-aux`'s `NpAuxRule(K, a, 0)`), but a family concludes one fact per row,
//! so reads of the others are the circuit's only, as is the provide-once count of the tokens
//! (contract issue, header-view).

use vlean_cert::{ArrayNode, ExprNode, LevelNode, RuleInstance, SlotKind};

use super::NpFact;
use crate::structural::{Fact, Structural};
use crate::{number, require, Error, Result, Stores};

/// The `NpHdr` fact of a row's key and header fields.
pub(crate) fn hdr_fact(row: &RuleInstance) -> NpFact {
    let n = |name| number(&row.fields, name);
    NpFact::NpHdr(
        n("block"),
        n("first"),
        n("q"),
        n("nu"),
        n("np"),
        n("large"),
        n("k"),
        n("nrecs"),
        n("naux"),
        n("nslots"),
        n("ncls"),
        n("nminors"),
        n("nrulestot"),
        n("ntbls"),
        n("recprefix"),
        n("sort"),
        n("isprop"),
        n("recursive"),
    )
}

/// The fact a `header` row concludes.
pub(super) fn conclusion(row: &RuleInstance) -> Option<NpFact> {
    let n = |name| number(&row.fields, name);
    let (b, f) = (n("block"), n("first"));
    Some(match row.rule.as_str() {
        "np-header-hdr" => hdr_fact(row),
        "np-header-mem" => NpFact::NpMem(
            b,
            f,
            n("t"),
            n("slot"),
            n("nidx"),
            n("nctors"),
            n("type"),
            n("typer"),
        ),
        "np-header-ctor" => NpFact::NpCtorE(
            b,
            f,
            n("t"),
            n("j"),
            n("slot"),
            n("nf"),
            n("type"),
            n("typer"),
        ),
        "np-header-rec-orig" | "np-header-rec-aux" => NpFact::NpRecE(
            b,
            f,
            n("r"),
            n("slot"),
            n("nidx"),
            n("tgt"),
            n("nrules"),
            n("type"),
            n("cls"),
            n("gty"),
        ),
        "np-header-rule-orig" | "np-header-rule-aux" => {
            NpFact::NpRuleE(b, f, n("r"), n("j"), n("ctor"), n("nf"), n("rhs"), n("gen"))
        }
        "np-header-slot-motive" => NpFact::NpSlot(
            b,
            f,
            n("s"),
            1,
            n("ind"),
            n("lvls"),
            n("ds"),
            n("cls"),
            n("ctor"),
            0,
        ),
        "np-header-slot-minor" => NpFact::NpSlot(
            b,
            f,
            n("s"),
            0,
            n("ind"),
            n("lvls"),
            n("ds"),
            n("cls"),
            n("ctor"),
            n("nihs"),
        ),
        "np-header-ih" => NpFact::NpIh(b, f, n("s"), n("l"), n("field"), n("cls")),
        "np-header-cls" => NpFact::NpCls(
            b,
            f,
            n("c"),
            n("ind"),
            n("lvls"),
            n("ds"),
            n("npc"),
            n("nidx"),
            n("member"),
            n("nctors"),
            n("formerty"),
        ),
        "np-header-clsctor" => NpFact::NpClsCtor(b, f, n("c"), n("j"), n("slot"), n("nf")),
        "np-header-genctor" => NpFact::NpGenCtor(
            b,
            f,
            n("c"),
            n("j"),
            n("slot"),
            n("nf"),
            n("tyd"),
            n("tyn"),
            n("s"),
        ),
        "np-header-kind" => {
            NpFact::NpKind(b, f, n("c"), n("j"), n("i"), n("code"), n("t"), n("tele"))
        }
        "np-header-tbl" => NpFact::NpTbl(b, f, n("t"), n("member"), n("ctor"), n("nfields")),
        "np-header-tblbody" => NpFact::NpTblBody(b, f, n("t"), n("i"), n("body")),
        "np-header-aux" => NpFact::NpAux(b, f, n("a"), n("m"), n("gnp"), n("gnctors")),
        "np-header-auxrule" => NpFact::NpAuxRule(b, f, n("a"), n("j").checked_add(1)?),
        _ => return None,
    })
}

/// `len(a)` of an expression array.
fn len(stores: &Stores<'_>, a: u64) -> Result<u64> {
    Ok(stores.expression_arrays.get(a)?.len)
}

/// `len(a)` of a level array.
fn llen(stores: &Stores<'_>, a: u64) -> Result<u64> {
    Ok(stores.level_arrays.get(a)?.len)
}

/// `x = const(slot, [])` with the empty level array `lnil`.
fn name_of(stores: &Stores<'_>, x: u64, slot: u64, lnil: u64) -> Result<bool> {
    Ok(stores.level_arrays.get(lnil)?.node == ArrayNode::Nil
        && stores.expressions.get(x)?.node == ExprNode::Const { slot, levels: lnil })
}

/// Check an unranked `header` row.
pub(super) fn validate(s: &Structural, row: &RuleInstance, stores: &Stores<'_>) -> Result<()> {
    let n = |name| number(&row.fields, name);
    let rule = row.rule.as_str();
    let check = |ok: bool, what: &str| require(ok, &format!("{rule}: {what}"));
    let expr = |name| stores.expressions.get(n(name)).map(|e| &e.node);
    let (b, f) = (n("block"), n("first"));
    if rule != "np-header-hdr" && row.fields.contains_key("recprefix") {
        s.np(hdr_fact(row))?;
    }
    match rule {
        "np-header-hdr" => {
            let [np, k, nu, large] = ["np", "k", "nu", "large"].map(n);
            s.np(NpFact::NpAnchor(b, f, n("q")))?;
            check(
                n("recprefix") == np + n("nrecs") + n("nrulestot"),
                "recPrefix is not nP + nRecs + nRulesTot",
            )?;
            check(n("nrecs") == k + n("naux"), "nRecs is not k + nAux")?;
            check(
                k >= 1 && n("naux") >= 1,
                "no original member or no auxiliary",
            )?;
            s.np(NpFact::NpFvarSeq(n("phs"), 0))?;
            s.np(NpFact::NpFvarSeq(n("chs"), np))?;
            check(
                len(stores, n("phs"))? == np
                    && len(stores, n("chs"))? == k
                    && len(stores, n("params"))? == np
                    && len(stores, n("holes"))? == k
                    && len(stores, n("tholes"))? == k
                    && len(stores, n("memberapps"))? == k
                    && len(stores, n("recs"))? == n("nrecs"),
                "array length",
            )?;
            s.premise(Fact::LevelParams(n("idlv"), 0))?;
            s.premise(Fact::LevelParams(n("shlv"), large))?;
            s.premise(Fact::LevelParams(n("reclv"), 0))?;
            check(
                llen(stores, n("idlv"))? == nu
                    && llen(stores, n("shlv"))? == nu
                    && llen(stores, n("reclv"))? == nu + large,
                "level array length",
            )?;
            let elim = match large {
                0 => LevelNode::Zero,
                1 => LevelNode::Param { index: 0 },
                _ => return Err(Error(format!("{rule}: large is not a bit"))),
            };
            check(stores.levels.get(n("elim"))?.node == elim, "elim")?;
            check(
                stores.levels.get(n("zero"))?.node == LevelNode::Zero,
                "zero",
            )?;
            s.np(NpFact::ClEq(n("sort"), n("zero"), n("eqres")))?;
            check(
                n("isprop") == u64::from(n("eqres") == 2),
                "isProp is not isEquiv sort zero == some true",
            )?;
            if large == 1 {
                s.np(NpFact::ClNever(n("sort"), 1))?;
            }
            check(
                len(stores, n("pre"))? == np + n("nslots")
                    && len(stores, n("pvars"))? == np + n("nslots"),
                "pre or pvars length",
            )?;
            s.np(NpFact::NpTake(n("pvars"), np, n("params")))
        }
        "np-header-close" => Ok(()),
        "np-header-mem" => {
            let [t, slot, ty, typer, x, th, app, head] =
                ["t", "slot", "type", "typer", "x", "th", "app", "head"].map(n);
            s.premise(Fact::Get(b, t, x))?;
            check(name_of(stores, x, slot, n("lnil"))?, "block entry")?;
            let record = stores.slots.get(slot)?;
            check(
                record.kind == SlotKind::Inductive && record.ty == ty && record.u == n("nu"),
                "member slot",
            )?;
            s.np(NpFact::NpLInst(ty, n("shlv"), typer))?;
            s.premise(Fact::Get(n("tholes"), t, th))?;
            check(
                *expr("th")?
                    == ExprNode::Fvar {
                        level: n("np") + t,
                        ty: typer,
                    },
                "target hole",
            )?;
            s.premise(Fact::Get(n("memberapps"), t, app))?;
            check(
                *expr("head")?
                    == ExprNode::Const {
                        slot,
                        levels: n("shlv"),
                    },
                "member application head",
            )?;
            s.premise(Fact::Apps(head, n("params"), app))
        }
        "np-header-ctor" => {
            let [t, j, slot, ty] = ["t", "j", "slot", "type"].map(n);
            s.np(NpFact::NpMem(
                b,
                f,
                t,
                n("mslot"),
                n("mnidx"),
                n("mnctors"),
                n("mtype"),
                n("mtyper"),
            ))?;
            s.premise(Fact::CtorOf(slot, n("mslot"), j))?;
            let record = stores.slots.get(slot)?;
            check(
                record.role.admission_rank().unwrap_or(0) == n("q")
                    && record.u == n("nu")
                    && record.ty == ty,
                "constructor slot",
            )?;
            s.np(NpFact::NpLInst(ty, n("shlv"), n("typer")))
        }
        "np-header-rec-orig" | "np-header-rec-aux" => {
            let [r, slot, k] = ["r", "slot", "k"].map(n);
            s.premise(Fact::Get(n("recs"), r, n("x")))?;
            check(name_of(stores, n("x"), slot, n("lnil"))?, "recursor entry")?;
            let record = stores.slots.get(slot)?;
            check(
                record.u == n("nu") + n("large") && record.ty == n("type"),
                "recursor slot",
            )?;
            check(n("cls") < n("ncls"), "recursor class")?;
            if rule == "np-header-rec-orig" {
                check(r < k && n("tgt") == r, "original recursor target")?;
                s.np(NpFact::NpMem(
                    b,
                    f,
                    r,
                    n("mslot"),
                    n("nidx"),
                    n("nrules"),
                    n("mtype"),
                    n("mtyper"),
                ))
            } else {
                check(k <= r && n("tgt") == k, "auxiliary recursor target")
            }
        }
        "np-header-rule-orig" | "np-header-rule-aux" => {
            let rhs = stores.expressions.get(n("rhs"))?;
            check(
                rhs.lbr == 0 && rhs.fvb == 0 && rhs.lpb <= n("nu") + n("large"),
                "rule rhs is not Syntax at nu + L",
            )?;
            if rule == "np-header-rule-orig" {
                check(n("r") < n("k"), "original rule of an auxiliary")?;
                s.np(NpFact::NpCtorE(
                    b,
                    f,
                    n("r"),
                    n("j"),
                    n("ctor"),
                    n("nf"),
                    n("ctype"),
                    n("ctyper"),
                ))
            } else {
                check(n("k") <= n("r"), "auxiliary rule of an original")
            }
        }
        "np-header-slot-motive" | "np-header-slot-minor" => {
            if rule == "np-header-slot-motive" {
                check(n("cls") == n("a1"), "motive class ordinal")?;
            }
            let v = n("v");
            s.premise(Fact::Get(n("pvars"), n("np") + n("s"), v))?;
            check(
                *expr("v")?
                    == ExprNode::Fvar {
                        level: n("np") + n("s"),
                        ty: n("vty"),
                    }
                    && *expr("vty")? == ExprNode::Sort { level: n("vlv") }
                    && stores.levels.get(n("vlv"))?.node == LevelNode::Zero,
                "slot variable",
            )
        }
        "np-header-cls" => check(n("member") < n("k") + 1, "class member"),
        "np-header-genctor" => s.np(NpFact::NpClsCtor(b, f, n("c"), n("j"), n("slot"), n("nf"))),
        "np-header-ih" | "np-header-clsctor" | "np-header-kind" | "np-header-tbl"
        | "np-header-tblbody" => Ok(()),
        _ => Err(Error(format!("unsupported header rule {rule}"))),
    }
}
