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
        _ => Err(Error(format!("unsupported classes rule {rule}"))),
    }
}

/// Positions in the header returned by [`hdr`].
pub(crate) const N_P: usize = 2;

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
