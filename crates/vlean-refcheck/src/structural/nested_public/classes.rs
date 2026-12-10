//! Replay of the `classes` rules of the nested public certificate (`docs/nested-public/classes.md`):
//! con-leche's class reader (`Kernel/Inductives/ClassRead.lean`) and the class checks C20–C24.

use vlean_cert::{ArrayNode, ExprNode, Id, RuleInstance};

use super::NpFact;
use crate::structural::{Fact, Structural};
use crate::{natural, number, require, Error, Result, Stores};

/// The fact a `classes` row concludes.
pub(super) fn conclusion(row: &RuleInstance) -> Option<NpFact> {
    let n = |name| number(&row.fields, name);
    Some(match row.rule.as_str() {
        "np-classes-findn-miss-end" | "np-classes-findn-hit" => {
            NpFact::NpFindN(n("xs"), n("v"), n("j"), n("j"))
        }
        "np-classes-findn-step" => NpFact::NpFindN(n("xs"), n("v"), n("j"), n("idx")),
        "np-classes-crih-nil"
        | "np-classes-crih-hit"
        | "np-classes-crih-skip-head"
        | "np-classes-crih-skip-motive"
        | "np-classes-crih-skip-noargs"
        | "np-classes-crih-skip-lasthead"
        | "np-classes-crih-skip-below" => NpFact::NpCRIh(
            n("block"),
            n("first"),
            n("mp"),
            n("d"),
            n("fvs"),
            n("q"),
            n("s"),
            n("l"),
        ),
        "np-classes-crminor" => {
            NpFact::NpCRMinor(n("block"), n("first"), n("mp"), n("d"), n("dom"), n("s"))
        }
        "np-classes-npc-member" => NpFact::NpNPc(n("block"), n("first"), n("i"), n("hdr_n_p")),
        "np-classes-npc-ind" => NpFact::NpNPc(n("block"), n("first"), n("i"), n("nparams")),
        "np-classes-npc-other-kind" | "np-classes-npc-other-block" => {
            NpFact::NpNPc(n("block"), n("first"), n("i"), 0)
        }
        "np-classes-crslots-nil" => {
            NpFact::NpCRSlots(n("block"), n("first"), 0, n("mp"), n("d"), n("e"), n("s"))
        }
        "np-classes-crslots-motive" | "np-classes-crslots-minor" => NpFact::NpCRSlots(
            n("block"),
            n("first"),
            n("n"),
            n("mp"),
            n("d"),
            n("e"),
            n("s"),
        ),
        "np-classes-crrecall-nil" => NpFact::NpCRRecAll(n("block"), n("first"), 0),
        "np-classes-crrecall-step" => NpFact::NpCRRecAll(n("block"), n("first"), n("r") + 1),
        "np-classes-cread" => NpFact::NpCRead(n("block"), n("first")),
        "np-classes-memscan-nil" => NpFact::NpMemScan(n("block"), n("first"), n("t"), 0, 0),
        "np-classes-memscan-hit" => {
            NpFact::NpMemScan(n("block"), n("first"), n("t"), n("c") + 1, n("hits") + 1)
        }
        "np-classes-memscan-miss" => {
            NpFact::NpMemScan(n("block"), n("first"), n("t"), n("c") + 1, n("hits"))
        }
        "np-classes-memscanall-nil" => NpFact::NpMemScanAll(n("block"), n("first"), 0),
        "np-classes-memscanall-step" => NpFact::NpMemScanAll(n("block"), n("first"), n("t") + 1),
        _ => return None,
    })
}

/// The index of `bvar i`, or an error.
pub(crate) fn bvar_index(stores: &Stores<'_>, e: Id, rule: &str) -> Result<u64> {
    match stores.expressions.get(e)?.node {
        ExprNode::Bvar { index } => Ok(index),
        _ => Err(Error(format!("{rule}: {e} is not a bound variable"))),
    }
}

/// Check an unranked `classes` row: the case of the con-leche function that the rule names.
pub(super) fn validate(s: &Structural, row: &RuleInstance, stores: &Stores<'_>) -> Result<()> {
    let n = |name| number(&row.fields, name);
    let rule = row.rule.as_str();
    match rule {
        // `List.findIdx?`: `| [] => none`.
        "np-classes-findn-miss-end" => require(
            stores.expression_arrays.get(n("xs"))?.len == n("j"),
            "np-classes-findn-miss-end before the end of the list",
        ),
        // `| a :: l => if p a then some 0 else (findIdx? p l).map succ`.
        "np-classes-findn-hit" | "np-classes-findn-step" => {
            let (xs, v, j, x) = (n("xs"), n("v"), n("j"), n("x"));
            s.premise(Fact::Get(xs, j, x))?;
            let w = bvar_index(stores, x, rule)?;
            if rule == "np-classes-findn-hit" {
                return require(w == v, "np-classes-findn-hit at another value");
            }
            require(w != v, "np-classes-findn-step at a hit")?;
            s.np(NpFact::NpFindN(xs, v, natural(j + 1)?, n("idx")))
        }
        _ if rule.starts_with("np-classes-crih-") => crih(s, row, stores),
        "np-classes-crminor" => crminor(s, row, stores),
        _ if rule.starts_with("np-classes-npc-") => npc(s, row, stores),
        _ if rule.starts_with("np-classes-crslots-") => crslots(s, row, stores),
        _ if rule.starts_with("np-classes-memscan") => memscan(s, row),
        "np-classes-crrecall-nil" | "np-classes-crrecall-step" | "np-classes-cread" => {
            cread(s, row, stores)
        }
        _ => Err(Error(format!("unsupported classes rule {rule}"))),
    }
}

/// Positions in the header returned by [`hdr`].
pub(crate) const N_P: usize = 2;
pub(crate) const N_RECS: usize = 5;
pub(crate) const N_SLOTS: usize = 7;
pub(crate) const N_CLS: usize = 8;
pub(crate) const REC_PREFIX: usize = 12;

/// The header fields of a row (`hdr_*`), in `NpHdr` order, read as the premise `NpHdr(K, …)`.
pub(crate) fn hdr(s: &Structural, row: &RuleInstance) -> Result<[u64; 16]> {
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
    s.np(NpFact::NpHdr(
        number(&row.fields, "block"),
        number(&row.fields, "first"),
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

/// The index of `fvar i`, if `e` is one.
pub(crate) fn fvar_index(stores: &Stores<'_>, e: Id) -> Result<Option<u64>> {
    Ok(match stores.expressions.get(e)?.node {
        ExprNode::Fvar { level, .. } => Some(level),
        _ => None,
    })
}

/// `classReadMinor`'s IH filterMap (`ClassRead.lean:92–104`) at binder `q`.
fn crih(s: &Structural, row: &RuleInstance, stores: &Stores<'_>) -> Result<()> {
    let n = |name| number(&row.fields, name);
    let rule = row.rule.as_str();
    let (block, first) = (n("block"), n("first"));
    let [mp, d, fvs, q, slot, l] = ["mp", "d", "fvs", "q", "s", "l"].map(n);
    let fail = |what: &str| Err(Error(format!("{rule}: {what}")));
    if rule == "np-classes-crih-nil" {
        require(
            stores.expression_arrays.get(fvs)?.len == q,
            "np-classes-crih-nil before the last binder",
        )?;
        let [motive, ind, lvls, ds, cls, ctor] =
            ["motive", "ind", "lvls", "ds", "cls", "ctor"].map(n);
        return s.np(NpFact::NpSlot(
            block, first, slot, motive, ind, lvls, ds, cls, ctor, l,
        ));
    }
    let [fv, ty, res, h, args] = ["fv", "ty", "res", "h", "args"].map(n);
    s.premise(Fact::Get(fvs, q, fv))?;
    match stores.expressions.get(fv)?.node {
        ExprNode::Fvar { ty: annotation, .. } if annotation == ty => {}
        _ => return fail("the binder's type is not its annotation"),
    }
    s.np(NpFact::NpPiAll(ty, n("pn"), n("pds"), res))?;
    s.premise(Fact::Spine(res, h, args))?;
    let skip = NpFact::NpCRIh(block, first, mp, d, fvs, natural(q + 1)?, slot, l);
    let Some(p) = fvar_index(stores, h)? else {
        require(
            rule == "np-classes-crih-skip-head",
            &format!("{rule}: the head is not a free variable"),
        )?;
        return s.np(skip);
    };
    if rule == "np-classes-crih-skip-head" {
        return fail("the head is a free variable");
    }
    let n_p = hdr(s, row)?[N_P];
    let motives = stores.expression_arrays.get(mp)?.len;
    if rule == "np-classes-crih-skip-motive" {
        match n("low") {
            1 => require(
                p < n_p,
                "np-classes-crih-skip-motive: not below the parameters",
            )?,
            0 => {
                require(
                    n_p <= p,
                    "np-classes-crih-skip-motive: below the parameters",
                )?;
                s.np(NpFact::NpFindN(mp, p - n_p, 0, motives))?;
            }
            _ => return fail("low is not a bit"),
        }
        return s.np(skip);
    }
    let t = n("t");
    require(
        n_p <= p,
        &format!("{rule}: the head is below the parameters"),
    )?;
    s.np(NpFact::NpFindN(mp, p - n_p, 0, t))?;
    require(t < motives, &format!("{rule}: the head is not a motive"))?;
    let a = match stores.expression_arrays.get(args)?.node {
        ArrayNode::Nil if rule == "np-classes-crih-skip-noargs" => return s.np(skip),
        ArrayNode::Snoc { entry, .. } if rule != "np-classes-crih-skip-noargs" => entry,
        _ => return fail("the argument list does not match the rule"),
    };
    let (h2, args2) = (n("h2"), n("args2"));
    s.premise(Fact::Spine(a, h2, args2))?;
    let Some(f) = fvar_index(stores, h2)? else {
        require(
            rule == "np-classes-crih-skip-lasthead",
            &format!("{rule}: the last argument's head is not a free variable"),
        )?;
        return s.np(skip);
    };
    match rule {
        "np-classes-crih-skip-lasthead" => fail("the last argument's head is a free variable"),
        "np-classes-crih-skip-below" => {
            require(f < d, "np-classes-crih-skip-below at or above d")?;
            s.np(skip)
        }
        _ => {
            require(d <= f, "np-classes-crih-hit below d")?;
            s.np(NpFact::NpIh(block, first, slot, l, f - d, t))?;
            s.np(NpFact::NpCRIh(
                block,
                first,
                mp,
                d,
                fvs,
                natural(q + 1)?,
                slot,
                natural(l + 1)?,
            ))
        }
    }
}

/// `classReadMinor` (`ClassRead.lean:83–106`).
fn crminor(s: &Structural, row: &RuleInstance, stores: &Stores<'_>) -> Result<()> {
    let n = |name| number(&row.fields, name);
    let rule = row.rule.as_str();
    let (block, first) = (n("block"), n("first"));
    let [mp, d, dom, slot, count, pds, res, fvs, concl, h, args, cls, h2, args2] = [
        "mp", "d", "dom", "s", "n", "pds", "res", "fvs", "concl", "h", "args", "c", "h2", "args2",
    ]
    .map(n);
    let fail = |what: &str| Err(Error(format!("{rule}: {what}")));
    s.np(NpFact::NpPiAll(dom, count, pds, res))?;
    s.np(NpFact::NpOpen(dom, count, d, fvs, concl))?;
    s.premise(Fact::Spine(concl, h, args))?;
    let Some(p) = fvar_index(stores, h)? else {
        return fail("the conclusion's head is not a free variable");
    };
    let n_p = hdr(s, row)?[N_P];
    require(
        n_p <= p,
        "np-classes-crminor: the head is below the parameters",
    )?;
    s.np(NpFact::NpFindN(mp, p - n_p, 0, cls))?;
    require(
        cls < stores.expression_arrays.get(mp)?.len,
        "np-classes-crminor: the head is not a motive",
    )?;
    let ArrayNode::Snoc { entry: last, .. } = stores.expression_arrays.get(args)?.node else {
        return fail("the conclusion has no argument");
    };
    s.premise(Fact::Spine(last, h2, args2))?;
    let ExprNode::Const { slot: ctor, .. } = stores.expressions.get(h2)?.node else {
        return fail("the last argument's head is not a constant");
    };
    let [ind, lvls, ds, n_ihs] = ["ind", "lvls", "ds", "n_ihs"].map(n);
    s.np(NpFact::NpSlot(
        block, first, slot, 0, ind, lvls, ds, cls, ctor, n_ihs,
    ))?;
    s.np(NpFact::NpCRIh(block, first, mp, d, fvs, 0, slot, 0))
}

/// `classNPcOf` (`GenRec.lean:490–494`).
fn npc(s: &Structural, row: &RuleInstance, stores: &Stores<'_>) -> Result<()> {
    let n = |name| number(&row.fields, name);
    let rule = row.rule.as_str();
    let (block, first, i) = (n("block"), n("first"), n("i"));
    let member = u64::from(rule == "np-classes-npc-member");
    s.premise(Fact::Member(i, block, member))?;
    match rule {
        "np-classes-npc-member" => hdr(s, row).map(|_| ()),
        "np-classes-npc-ind" => s.np(NpFact::NpViewInd(
            block,
            first,
            0,
            i,
            n("arity"),
            n("ty"),
            n("nparams"),
            n("n_idx"),
            n("all"),
            n("ctors"),
        )),
        "np-classes-npc-other-kind" => s.np(NpFact::NpViewNot(block, first, i, 0)),
        _ => require(
            stores.slots.get(i)?.role.admission_rank().unwrap_or(0) >= first,
            "np-classes-npc-other-block before the block",
        ),
    }
}

/// `classReadSlots` (`ClassRead.lean:111–125`).
fn crslots(s: &Structural, row: &RuleInstance, stores: &Stores<'_>) -> Result<()> {
    let n = |name| number(&row.fields, name);
    let rule = row.rule.as_str();
    let (block, first) = (n("block"), n("first"));
    let [mp, d, e, slot] = ["mp", "d", "e", "s"].map(n);
    let fail = |what: &str| Err(Error(format!("{rule}: {what}")));
    if rule == "np-classes-crslots-nil" {
        let h = hdr(s, row)?;
        return require(
            slot == h[N_SLOTS],
            "np-classes-crslots-nil before the last slot",
        );
    }
    let [count, dom, body, res, fv, body2] = ["n", "dom", "body", "res", "fv", "body2"].map(n);
    require(count > 0, &format!("{rule} with no slot left"))?;
    if stores.expressions.get(e)?.node != (ExprNode::Pi { domain: dom, body }) {
        return fail("the term is not the binder");
    }
    s.np(NpFact::NpPiAll(dom, n("m"), n("bs"), res))?;
    let sort = matches!(stores.expressions.get(res)?.node, ExprNode::Sort { .. });
    let mp2 = if rule == "np-classes-crslots-motive" {
        require(
            sort,
            "np-classes-crslots-motive: the binder does not end in a sort",
        )?;
        let ArrayNode::Snoc { entry: mdom, .. } = stores.expression_arrays.get(n("bs"))?.node
        else {
            return fail("the motive has no binder");
        };
        let (h, args) = (n("h"), n("args"));
        s.premise(Fact::Spine(mdom, h, args))?;
        let ExprNode::Const { slot: ind, levels } = stores.expressions.get(h)?.node else {
            return fail("the major's head is not a constant");
        };
        let (npc, ds) = (n("npc"), n("ds"));
        s.np(NpFact::NpNPc(block, first, ind, npc))?;
        s.np(NpFact::NpTake(args, npc, ds))?;
        let motives = stores.expression_arrays.get(mp)?.len;
        s.np(NpFact::NpSlot(
            block,
            first,
            slot,
            1,
            ind,
            levels,
            ds,
            motives,
            n("ctor"),
            n("n_ihs"),
        ))?;
        let n_p = hdr(s, row)?[N_P];
        require(n_p <= d, "np-classes-crslots-motive below the parameters")?;
        let (mp2, x) = (n("mp2"), n("x"));
        let node = &stores.expression_arrays.get(mp2)?.node;
        if *node
            != (ArrayNode::Snoc {
                prefix: mp,
                entry: x,
            })
        {
            return fail("the motive positions do not grow by the motive");
        }
        require(
            bvar_index(stores, x, rule)? == d - n_p,
            "np-classes-crslots-motive: the motive's position is not d - nP",
        )?;
        mp2
    } else {
        require(!sort, "np-classes-crslots-minor: the binder ends in a sort")?;
        s.np(NpFact::NpCRMinor(block, first, mp, d, dom, slot))?;
        mp
    };
    if stores.expressions.get(fv)?.node != (ExprNode::Fvar { level: d, ty: dom }) {
        return fail("the opened variable is not fvar d dom");
    }
    s.np(NpFact::NpInst1(body, fv, 0, body2))?;
    s.np(NpFact::NpCRSlots(
        block,
        first,
        count - 1,
        mp2,
        natural(d + 1)?,
        body2,
        natural(slot + 1)?,
    ))
}

/// `classRead` (`ClassRead.lean:129–143`) and its `recs.mapM`.
fn cread(s: &Structural, row: &RuleInstance, stores: &Stores<'_>) -> Result<()> {
    let n = |name| number(&row.fields, name);
    let (block, first) = (n("block"), n("first"));
    match row.rule.as_str() {
        "np-classes-crrecall-nil" => Ok(()),
        "np-classes-crrecall-step" => {
            s.np(NpFact::NpCRRecAll(block, first, n("r")))?;
            s.np(NpFact::NpCRRec(block, first, n("r")))
        }
        _ => {
            let h = hdr(s, row)?;
            let (ty, fvs, body, nil) = (n("ty"), n("fvs"), n("body"), n("nil"));
            s.np(NpFact::NpRecE(
                block,
                first,
                0,
                n("rslot"),
                n("r_n_idx"),
                n("tgt"),
                n("n_rules"),
                ty,
                n("cls"),
                n("gty"),
            ))?;
            s.np(NpFact::NpOpen(ty, h[N_P], 0, fvs, body))?;
            require(
                stores.expression_arrays.get(nil)?.node == ArrayNode::Nil,
                "np-classes-cread: the motive positions do not start empty",
            )?;
            require(
                h[N_P] <= h[REC_PREFIX],
                "np-classes-cread: the prefix is shorter than the parameters",
            )?;
            s.np(NpFact::NpCRSlots(
                block,
                first,
                h[REC_PREFIX] - h[N_P],
                nil,
                h[N_P],
                body,
                0,
            ))?;
            s.np(NpFact::NpCRRecAll(block, first, h[N_RECS]))
        }
    }
}

/// The class table entry `NpCls(K, c, …)` of a row's class fields, with `member` given.
pub(crate) fn cls_entry(s: &Structural, row: &RuleInstance, cls: u64, member: u64) -> Result<()> {
    let n = |name| number(&row.fields, name);
    s.np(NpFact::NpCls(
        n("block"),
        n("first"),
        cls,
        n("ind"),
        n("lvls"),
        n("ds"),
        n("n_pc"),
        n("n_idx"),
        member,
        n("n_ctors"),
        n("former_ty"),
    ))
}

/// C24 memberClasses (`NestedPublicRelaxedCertificate.lean:235–236`): the member count per
/// member and over the members.
fn memscan(s: &Structural, row: &RuleInstance) -> Result<()> {
    let n = |name| number(&row.fields, name);
    let (block, first) = (n("block"), n("first"));
    if row.rule.ends_with("-nil") {
        return Ok(());
    }
    let t = n("t");
    match row.rule.as_str() {
        "np-classes-memscan-hit" | "np-classes-memscan-miss" => {
            let (cls, hits) = (n("c"), n("hits"));
            s.np(NpFact::NpMemScan(block, first, t, cls, hits))?;
            if row.rule == "np-classes-memscan-hit" {
                return cls_entry(s, row, cls, t + 1);
            }
            require(
                n("member") != t + 1,
                "np-classes-memscan-miss at the member",
            )?;
            cls_entry(s, row, cls, n("member"))
        }
        _ => {
            let h = hdr(s, row)?;
            s.np(NpFact::NpMemScanAll(block, first, t))?;
            s.np(NpFact::NpMemScan(block, first, t, h[N_CLS], 1))
        }
    }
}
