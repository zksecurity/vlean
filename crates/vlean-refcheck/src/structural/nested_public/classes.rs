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
        | "np-classes-crih-skip-motive-low"
        | "np-classes-crih-skip-motive-miss"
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
        "np-classes-npc-other-kind" => NpFact::NpNPc(n("block"), n("first"), n("i"), 0),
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
        "np-classes-crrecall-nil" => NpFact::NpCRRecAll(n("block"), n("first"), n("hdr_n_recs")),
        "np-classes-crrecall-step" => NpFact::NpCRRecAll(n("block"), n("first"), n("r")),
        "np-classes-cread" => NpFact::NpCRead(n("block"), n("first")),
        "np-classes-memscan-nil" => {
            NpFact::NpMemScan(n("block"), n("first"), n("t"), n("hdr_n_cls"), 0)
        }
        "np-classes-memscan-hit" => {
            NpFact::NpMemScan(n("block"), n("first"), n("t"), n("c"), n("hits") + 1)
        }
        "np-classes-memscan-miss" => {
            NpFact::NpMemScan(n("block"), n("first"), n("t"), n("c"), n("hits"))
        }
        "np-classes-memscanall-nil" => NpFact::NpMemScanAll(n("block"), n("first"), n("hdr_k")),
        "np-classes-memscanall-step" => NpFact::NpMemScanAll(n("block"), n("first"), n("t")),
        "np-classes-motpos-nil" => NpFact::NpMotPos(n("block"), n("first"), 0, n("mp")),
        "np-classes-motpos-motive" => {
            NpFact::NpMotPos(n("block"), n("first"), n("s") + 1, n("mp2"))
        }
        "np-classes-motpos-minor" => NpFact::NpMotPos(n("block"), n("first"), n("s") + 1, n("mp")),
        "np-classes-reccls" => NpFact::NpCRRec(n("block"), n("first"), n("r")),
        "np-classes-key" => NpFact::NpKeyOk(n("block"), n("first"), n("c")),
        "np-classes-major-member" | "np-classes-major-outside" => {
            NpFact::NpMajor(n("block"), n("first"), n("c"))
        }
        "np-classes-clsctors-nil" => {
            NpFact::NpClsCtors(n("block"), n("first"), n("c"), n("n_ctors"))
        }
        "np-classes-clsctors-member" | "np-classes-clsctors-outside" => {
            NpFact::NpClsCtors(n("block"), n("first"), n("c"), n("j"))
        }
        "np-classes-pins-member" | "np-classes-pins-outside" => {
            NpFact::NpPins(n("block"), n("first"), n("c"))
        }
        "np-classes-pinsds-nil" | "np-classes-pinsds-step" => {
            NpFact::NpPinsDs(n("block"), n("first"), n("c"), n("j"))
        }
        "np-classes-classes-step-nil" => {
            NpFact::NpClassesStep(n("block"), n("first"), n("hdr_n_cls"))
        }
        "np-classes-classes-step-step" => NpFact::NpClassesStep(n("block"), n("first"), n("c")),
        "np-classes-classes-done" => NpFact::NpClasses(n("block"), n("first")),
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
        _ if rule.starts_with("np-classes-npc-") => npc(s, row),
        _ if rule.starts_with("np-classes-crslots-") => crslots(s, row, stores),
        _ if rule.starts_with("np-classes-memscan") => memscan(s, row),
        "np-classes-crrecall-nil" | "np-classes-crrecall-step" | "np-classes-cread" => {
            cread(s, row, stores)
        }
        _ if rule.starts_with("np-classes-motpos-") => motpos(s, row, stores),
        "np-classes-reccls" => reccls(s, row, stores),
        "np-classes-key" | "np-classes-major-member" | "np-classes-major-outside" => {
            major(s, row, stores)
        }
        _ if rule.starts_with("np-classes-clsctors-") => clsctors(s, row, stores),
        _ if rule.starts_with("np-classes-pins") => pins(s, row, stores),
        _ if rule.starts_with("np-classes-classes-") => classes(s, row, stores),
        _ => Err(Error(format!("unsupported classes rule {rule}"))),
    }
}

/// Positions in the header returned by [`hdr`].
pub(crate) const N_P: usize = 2;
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
    if rule == "np-classes-crih-skip-motive-miss" {
        require(
            n_p <= p,
            "np-classes-crih-skip-motive-miss: below the parameters",
        )?;
        s.np(NpFact::NpFindN(mp, p - n_p, 0, motives))?;
        return s.np(skip);
    }
    if rule == "np-classes-crih-skip-motive-low" {
        require(
            p < n_p,
            "np-classes-crih-skip-motive-low: not below the parameters",
        )?;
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
fn npc(s: &Structural, row: &RuleInstance) -> Result<()> {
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
        _ => s.np(NpFact::NpViewNot(block, first, i, 0)),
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
        "np-classes-crrecall-nil" => hdr(s, row).map(|_| ()),
        "np-classes-crrecall-step" => {
            s.np(NpFact::NpCRRec(block, first, n("r")))?;
            s.np(NpFact::NpCRRecAll(block, first, natural(n("r") + 1)?))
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
            s.np(NpFact::NpCRRecAll(block, first, 0))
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
        return hdr(s, row).map(|_| ());
    }
    let t = n("t");
    match row.rule.as_str() {
        "np-classes-memscan-hit" | "np-classes-memscan-miss" => {
            let (cls, hits) = (n("c"), n("hits"));
            s.np(NpFact::NpMemScan(block, first, t, natural(cls + 1)?, hits))?;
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
            s.np(NpFact::NpMemScan(block, first, t, 0, 1))?;
            s.np(NpFact::NpMemScanAll(block, first, natural(t + 1)?))
        }
    }
}

/// `motPos` of `classRead` (`ClassRead.lean:134–135`) over the slots below `s`.
fn motpos(s: &Structural, row: &RuleInstance, stores: &Stores<'_>) -> Result<()> {
    let n = |name| number(&row.fields, name);
    let rule = row.rule.as_str();
    let (block, first, mp) = (n("block"), n("first"), n("mp"));
    if rule == "np-classes-motpos-nil" {
        return require(
            stores.expression_arrays.get(mp)?.node == ArrayNode::Nil,
            "np-classes-motpos-nil: the positions do not start empty",
        );
    }
    let slot = n("s");
    s.np(NpFact::NpMotPos(block, first, slot, mp))?;
    let motive = u64::from(rule == "np-classes-motpos-motive");
    let [ind, lvls, ds, cls, ctor, n_ihs] = ["ind", "lvls", "ds", "cls", "ctor", "n_ihs"].map(n);
    s.np(NpFact::NpSlot(
        block, first, slot, motive, ind, lvls, ds, cls, ctor, n_ihs,
    ))?;
    if motive == 0 {
        return Ok(());
    }
    let (mp2, x) = (n("mp2"), n("x"));
    if stores.expression_arrays.get(mp2)?.node
        != (ArrayNode::Snoc {
            prefix: mp,
            entry: x,
        })
    {
        return Err(Error(format!("{rule}: the positions do not grow by one")));
    }
    require(
        bvar_index(stores, x, rule)? == slot,
        "np-classes-motpos-motive: the position is not the slot's",
    )
}

/// `classRead`'s `recCls` entry of recursor `r` (`ClassRead.lean:136–139`).
fn reccls(s: &Structural, row: &RuleInstance, stores: &Stores<'_>) -> Result<()> {
    let n = |name| number(&row.fields, name);
    let (block, first) = (n("block"), n("first"));
    let h = hdr(s, row)?;
    let [rec, r_n_idx, ty, cls, fvs, concl, head, args, mp] = [
        "r", "r_n_idx", "ty", "cls", "fvs", "concl", "head", "args", "mp",
    ]
    .map(n);
    s.np(NpFact::NpRecE(
        block,
        first,
        rec,
        n("rslot"),
        r_n_idx,
        n("tgt"),
        n("n_rules"),
        ty,
        cls,
        n("gty"),
    ))?;
    s.np(NpFact::NpOpen(
        ty,
        natural(h[REC_PREFIX] + r_n_idx + 1)?,
        0,
        fvs,
        concl,
    ))?;
    s.premise(Fact::Spine(concl, head, args))?;
    let Some(p) = fvar_index(stores, head)? else {
        return Err(Error(
            "np-classes-reccls: the conclusion's head is not a free variable".into(),
        ));
    };
    s.np(NpFact::NpMotPos(block, first, h[N_SLOTS], mp))?;
    require(
        h[N_P] <= p,
        "np-classes-reccls: the head is below the parameters",
    )?;
    s.np(NpFact::NpFindN(mp, p - h[N_P], 0, cls))?;
    require(
        cls < stores.expression_arrays.get(mp)?.len,
        "np-classes-reccls: the head is not a motive",
    )
}

/// The header arrays `NpHdrA(K, …)` of a row (`hdra_*`), read as a premise.
pub(crate) fn hdra(s: &Structural, row: &RuleInstance) -> Result<[u64; 12]> {
    let a = [
        "params",
        "holes",
        "t_holes",
        "phs",
        "chs",
        "id_lv",
        "sh_lv",
        "rec_lv",
        "elim",
        "names",
        "recs",
        "member_apps",
    ]
    .map(|name| number(&row.fields, &format!("hdra_{name}")));
    let [params, holes, t_holes, phs, chs, id_lv, sh_lv, rec_lv, elim, names, recs, member_apps] =
        a;
    s.np(NpFact::NpHdrA(
        number(&row.fields, "block"),
        number(&row.fields, "first"),
        params,
        holes,
        t_holes,
        phs,
        chs,
        id_lv,
        sh_lv,
        rec_lv,
        elim,
        names,
        recs,
        member_apps,
    ))?;
    Ok(a)
}

/// C21 classScopes and C23a `MajorLiteral` (`NestedPublicGenerator.lean:72–97`) at class `c`,
/// on the key `classKeyCanon w.params w.read.classes[c]`.
fn major(s: &Structural, row: &RuleInstance, stores: &Stores<'_>) -> Result<()> {
    let n = |name| number(&row.fields, name);
    let rule = row.rule.as_str();
    let (block, first, cls) = (n("block"), n("first"), n("c"));
    let a = hdra(s, row)?;
    let h = hdr(s, row)?;
    let (params, n_p) = (a[0], h[N_P]);
    let [ind, lvls, ds, dsc] = ["ind", "lvls", "ds", "dsc"].map(n);
    s.np(NpFact::NpSlot(
        block,
        first,
        n("s"),
        1,
        ind,
        lvls,
        ds,
        cls,
        n("ctor"),
        n("n_ihs"),
    ))?;
    // Op 7 reads no level array: the map is read at the row's empty one
    // (`docs/nested-public/contract.md` §1.1, `NpMap`'s ignored arrays).
    let lnil = n("lnil");
    require(
        stores.level_arrays.get(lnil)?.node == ArrayNode::Nil,
        &format!("{rule}: lnil is not the empty level array"),
    )?;
    s.np(NpFact::NpMap(7, 0, 0, 0, params, lnil, ds, dsc))?;
    let scoped = |xs: Id| s.np(NpFact::NpScopeA(xs, n_p, 0));
    let entry = |ds: Id, n_pc: u64, n_idx: u64, member: u64, n_ctors: u64| {
        s.np(NpFact::NpCls(
            block,
            first,
            cls,
            ind,
            lvls,
            ds,
            n_pc,
            n_idx,
            member,
            n_ctors,
            n("former_ty"),
        ))
    };
    match rule {
        "np-classes-key" => scoped(dsc),
        "np-classes-major-member" => {
            let [t, m_n_idx, m_n_ctors, pt, pre] =
                ["t", "m_n_idx", "m_n_ctors", "pt", "pre"].map(n);
            s.np(NpFact::NpTake(block, t, pre))?;
            s.premise(Fact::Member(ind, pre, 0))?;
            s.np(NpFact::NpMem(
                block,
                first,
                t,
                ind,
                m_n_idx,
                m_n_ctors,
                n("m_type"),
                n("m_type_r"),
            ))?;
            require(
                lvls == a[6],
                "np-classes-major-member: the levels are not the block's",
            )?;
            s.np(NpFact::NpTake(dsc, n_p, pt))?;
            s.np(NpFact::NpTake(params, n_p, pt))?;
            entry(pt, n_p, m_n_idx, natural(t + 1)?, m_n_ctors)
        }
        _ => {
            let [np, cs, dst, vty, pres, ty0, ty, n_idx, ires] = [
                "np", "cs", "dst", "vty", "pres", "ty0", "ty", "n_idx", "ires",
            ]
            .map(n);
            s.premise(Fact::Member(ind, block, 0))?;
            s.np(NpFact::NpContainerRes(block, first, ind, np, cs))?;
            s.np(NpFact::NpTake(dsc, np, dst))?;
            require(
                stores.expression_arrays.get(dst)?.len == np,
                "np-classes-major-outside: fewer parameters than the container's",
            )?;
            scoped(dst)?;
            s.np(NpFact::NpOccAny(dst, block, 0, 0, 0, 1))?;
            s.np(NpFact::NpViewInd(
                block,
                first,
                0,
                ind,
                n("arity"),
                vty,
                n("nparams"),
                n("v_n_idx"),
                n("all"),
                n("ctors"),
            ))?;
            s.np(NpFact::NpPiAll(vty, n("pn"), n("pbs"), pres))?;
            require(
                matches!(stores.expressions.get(pres)?.node, ExprNode::Sort { .. }),
                "np-classes-major-outside: the former does not end in a sort",
            )?;
            // The level list covers the declaration's universe parameters (`Level.subst` keeps a parameter
            // past the list as `param (num j)`, which the raw type's instantiation cannot express).
            require(
                stores.level_arrays.get(lvls)?.len >= n("arity"),
                "np-classes-major-outside: fewer levels than the declaration's universe parameters",
            )?;
            s.np(NpFact::NpLInst(vty, lvls, ty0))?;
            s.np(NpFact::NpInstPis(dst, ty0, ty))?;
            s.np(NpFact::NpPiAll(ty, n_idx, n("ibs"), ires))?;
            let ExprNode::Sort { level } = stores.expressions.get(ires)?.node else {
                return Err(Error(
                    "np-classes-major-outside: the instance does not end in a sort".into(),
                ));
            };
            s.np(NpFact::ClEq(level, h[13], 2))?;
            let n_ctors = stores.expression_arrays.get(cs)?.len;
            entry(dst, np, n_idx, 0, n_ctors)
        }
    }
}

/// `M.ctors` of class `c` against `NpClsCtor(K, c, j, …)`, per `MajorLiteral` constructor.
fn clsctors(s: &Structural, row: &RuleInstance, stores: &Stores<'_>) -> Result<()> {
    let n = |name| number(&row.fields, name);
    let rule = row.rule.as_str();
    let (block, first, cls) = (n("block"), n("first"), n("c"));
    if rule == "np-classes-clsctors-nil" {
        return cls_entry(s, row, cls, n("member"));
    }
    let [j, slot, nf] = ["j", "slot", "nf"].map(n);
    s.np(NpFact::NpClsCtors(block, first, cls, natural(j + 1)?))?;
    s.np(NpFact::NpClsCtor(block, first, cls, j, slot, nf))?;
    let member = if rule == "np-classes-clsctors-member" {
        let t = n("t");
        s.np(NpFact::NpCtorE(
            block,
            first,
            t,
            j,
            slot,
            nf,
            n("cty"),
            n("cty_r"),
        ))?;
        natural(t + 1)?
    } else {
        let [ind, cs, x] = ["ind", "cs", "x"].map(n);
        s.np(NpFact::NpContainerRes(block, first, ind, n("n_pc"), cs))?;
        s.premise(Fact::Get(cs, j, x))?;
        match stores.expressions.get(x)?.node {
            ExprNode::Const { slot: k, .. } if k == slot => {}
            _ => {
                return Err(Error(format!(
                    "{rule}: the container's constructor is not the class table's"
                )))
            }
        }
        s.np(NpFact::NpCtorEntry(
            block,
            first,
            ind,
            slot,
            1,
            n("e_n_pc"),
            nf,
        ))?;
        0
    };
    cls_entry(s, row, cls, member)
}

/// J-PINS `PinsAt` (`NestedPublicRelaxedCertificate.lean:134–140`) at class `c`.
fn pins(s: &Structural, row: &RuleInstance, stores: &Stores<'_>) -> Result<()> {
    let n = |name| number(&row.fields, name);
    let rule = row.rule.as_str();
    let (block, first, cls) = (n("block"), n("first"), n("c"));
    if rule == "np-classes-pins-member" {
        let member = n("member");
        require(member != 0, "np-classes-pins-member at an outside class")?;
        return cls_entry(s, row, cls, member);
    }
    cls_entry(s, row, cls, 0)?;
    let ds = n("ds");
    match rule {
        "np-classes-pinsds-nil" => require(
            stores.expression_arrays.get(ds)?.len == n("j"),
            "np-classes-pinsds-nil before the last parameter",
        ),
        "np-classes-pinsds-step" => {
            let (j, a, n_p) = (n("j"), n("a"), hdr(s, row)?[N_P]);
            s.premise(Fact::Get(ds, j, a))?;
            s.np(NpFact::NpInfer(block, first, 1, n("ih"), n_p, a, n("aty")))?;
            s.np(NpFact::NpPinsDs(block, first, cls, natural(j + 1)?))
        }
        _ => {
            let [lvls, vty, pres, ty0] = ["lvls", "vty", "pres", "ty0"].map(n);
            let n_p = hdr(s, row)?[N_P];
            s.np(NpFact::NpPinsDs(block, first, cls, 0))?;
            let arity = n("arity");
            s.np(NpFact::NpViewInd(
                block,
                first,
                0,
                n("ind"),
                arity,
                vty,
                n("nparams"),
                n("v_n_idx"),
                n("all"),
                n("ctors"),
            ))?;
            require(
                stores.level_arrays.get(lvls)?.len == arity,
                "np-classes-pins-outside: the level count is not the family's",
            )?;
            s.np(NpFact::NpPiAll(vty, n("pn"), n("pbs"), pres))?;
            require(
                matches!(stores.expressions.get(pres)?.node, ExprNode::Sort { .. }),
                "np-classes-pins-outside: the former does not end in a sort",
            )?;
            s.np(NpFact::NpLInst(vty, lvls, ty0))?;
            s.np(NpFact::NpSpine(block, first, 1, n("sh"), n_p, ty0, ds, 0))
        }
    }
}

/// C20–C24 over the classes (`NestedPublicRelaxedCertificate.lean:224–236`).
fn classes(s: &Structural, row: &RuleInstance, stores: &Stores<'_>) -> Result<()> {
    let n = |name| number(&row.fields, name);
    let (block, first) = (n("block"), n("first"));
    match row.rule.as_str() {
        "np-classes-classes-step-nil" => hdr(s, row).map(|_| ()),
        "np-classes-classes-step-step" => {
            let cls = n("c");
            s.np(NpFact::NpKeyOk(block, first, cls))?;
            s.np(NpFact::NpMajor(block, first, cls))?;
            s.np(NpFact::NpPins(block, first, cls))?;
            s.np(NpFact::NpClsCtors(block, first, cls, 0))?;
            s.np(NpFact::NpClassesStep(block, first, natural(cls + 1)?))
        }
        _ => {
            let h = hdr(s, row)?;
            let mp = n("mp");
            s.np(NpFact::NpCRead(block, first))?;
            s.np(NpFact::NpClassesStep(block, first, 0))?;
            s.np(NpFact::NpMotPos(block, first, h[N_SLOTS], mp))?;
            require(
                stores.expression_arrays.get(mp)?.len == h[N_CLS],
                "np-classes-classes-done: the motives are not the classes",
            )?;
            s.np(NpFact::NpMemScanAll(block, first, 0))
        }
    }
}
