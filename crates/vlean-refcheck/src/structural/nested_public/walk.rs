//! Replay of the `walk` rules of the nested public certificate (`docs/nested-public/walk.md`).

use vlean_cert::{ArrayNode, ExprNode, Id, RuleInstance};

use super::NpFact;
use crate::structural::{Fact, Structural};
use crate::{natural, number, require, Error, Result, Stores};

/// The view level of `ctx.find?` (the source view).
const SOURCE: u64 = 0;

/// The fact a `walk` row concludes.
pub(super) fn conclusion(row: &RuleInstance) -> Option<NpFact> {
    let n = |name| number(&row.fields, name);
    let (b, f) = (n("block"), n("first"));
    Some(match row.rule.as_str() {
        "np-walk-entry-ok" => {
            NpFact::NpCtorEntry(b, f, n("container"), n("k"), 1, n("np"), n("nf"))
        }
        "np-walk-entry-none-name"
        | "np-walk-entry-none-head"
        | "np-walk-entry-none-short"
        | "np-walk-entry-none-kind" => NpFact::NpCtorEntry(b, f, n("container"), n("k"), 0, 0, 0),
        "np-walk-container-start" => NpFact::NpContainer(b, f, n("container"), 0, n("acc"), 0),
        "np-walk-container-keep" => NpFact::NpContainer(
            b,
            f,
            n("container"),
            n("i") + 1,
            n("acc_prime"),
            n("first_pc_prime"),
        ),
        "np-walk-container-skip" => {
            NpFact::NpContainer(b, f, n("container"), n("i") + 1, n("acc"), n("first_pc"))
        }
        "np-walk-container-res-empty" => {
            NpFact::NpContainerRes(b, f, n("container"), n("nparams"), n("acc"))
        }
        "np-walk-container-res-some" => {
            NpFact::NpContainerRes(b, f, n("container"), n("first_pc"), n("acc"))
        }
        _ => return None,
    })
}

/// Check an unranked `walk` row.
pub(super) fn validate(s: &Structural, row: &RuleInstance, stores: &Stores<'_>) -> Result<()> {
    let rule = row.rule.as_str();
    if rule.starts_with("np-walk-entry-") {
        entry(s, row, stores)
    } else if rule.starts_with("np-walk-container-") {
        container(s, row, stores)
    } else {
        Err(Error(format!("unsupported walk rule {rule}")))
    }
}

fn shape(row: &RuleInstance, ok: bool) -> Result<()> {
    require(ok, &format!("{} shape mismatch", row.rule))
}

/// The slot of a constant, if `e` is one.
fn const_slot(stores: &Stores<'_>, e: Id) -> Result<Option<Id>> {
    Ok(match stores.expressions.get(e)?.node {
        ExprNode::Const { slot, .. } => Some(slot),
        _ => None,
    })
}

/// `snoc`: the array is `snoc(prefix, entry)`.
fn snoc_of(stores: &Stores<'_>, a: Id) -> Result<Option<(Id, Id)>> {
    Ok(match stores.expression_arrays.get(a)?.node {
        ArrayNode::Snoc { prefix, entry } => Some((prefix, entry)),
        ArrayNode::Nil => None,
    })
}

/// `nestCtorEntry C (ctx.find? k)` (con-leche `Kernel/Inductives/Positivity.lean:422–432`).
fn entry(s: &Structural, row: &RuleInstance, stores: &Stores<'_>) -> Result<()> {
    let n = |name| number(&row.fields, name);
    let (b, f, container, k) = (n("block"), n("first"), n("container"), n("k"));
    if row.rule == "np-walk-entry-none-kind" {
        return s.np(NpFact::NpViewNot(b, f, k, 2));
    }
    let [arity, ty, np, nf, parent] = ["arity", "ty", "np", "nf", "parent"].map(n);
    s.np(NpFact::NpViewCtor(
        b, f, SOURCE, k, arity, ty, np, nf, parent,
    ))?;
    let total = natural(np + nf)?;
    if row.rule == "np-walk-entry-none-short" {
        let [count, ds, res] = ["n", "ds", "res"].map(n);
        s.np(NpFact::NpPiAll(ty, count, ds, res))?;
        return require(count < total, "np-walk-entry-none-short has enough binders");
    }
    let [ds, body, head, args] = ["ds", "body", "head", "args"].map(n);
    s.np(NpFact::NpStrip(ty, total, ds, body))?;
    s.premise(Fact::Spine(body, head, args))?;
    let slot = const_slot(stores, head)?;
    match row.rule.as_str() {
        "np-walk-entry-ok" => shape(row, slot == Some(container)),
        "np-walk-entry-none-name" => {
            shape(row, slot.is_some())?;
            require(
                slot != Some(container),
                "np-walk-entry-none-name names the container",
            )
        }
        _ => require(
            slot.is_none(),
            "np-walk-entry-none-head has a constant head",
        ),
    }
}

/// `nestContainer ctx C` (con-leche `Kernel/Inductives/Positivity.lean:440–448`).
fn container(s: &Structural, row: &RuleInstance, stores: &Stores<'_>) -> Result<()> {
    let n = |name| number(&row.fields, name);
    let (b, f, cc) = (n("block"), n("first"), n("container"));
    let [arity, ty, nparams, n_idx, all, ctors] =
        ["arity", "ty", "nparams", "n_idx", "all", "ctors"].map(n);
    s.np(NpFact::NpViewInd(
        b, f, SOURCE, cc, arity, ty, nparams, n_idx, all, ctors,
    ))?;
    if row.rule == "np-walk-container-start" {
        return shape(row, snoc_of(stores, n("acc"))?.is_none());
    }
    let [i, acc, first_pc] = ["i", "acc", "first_pc"].map(n);
    s.np(NpFact::NpContainer(b, f, cc, i, acc, first_pc))?;
    match row.rule.as_str() {
        "np-walk-container-keep" | "np-walk-container-skip" => {
            let (x, k) = (n("x"), n("k"));
            s.premise(Fact::Get(ctors, i, x))?;
            shape(row, const_slot(stores, x)? == Some(k))?;
            if row.rule == "np-walk-container-skip" {
                return s.np(NpFact::NpCtorEntry(b, f, cc, k, 0, 0, 0));
            }
            let [np, nf, entry, lnil, acc2, first2] =
                ["np", "nf", "entry", "lnil", "acc_prime", "first_pc_prime"].map(n);
            s.np(NpFact::NpCtorEntry(b, f, cc, k, 1, np, nf))?;
            shape(
                row,
                stores.expressions.get(entry)?.node
                    == ExprNode::Const {
                        slot: k,
                        levels: lnil,
                    },
            )?;
            shape(row, stores.level_arrays.get(lnil)?.node == ArrayNode::Nil)?;
            shape(row, snoc_of(stores, acc2)? == Some((acc, entry)))?;
            let expected = if stores.expression_arrays.get(acc)?.len == 0 {
                np
            } else {
                first_pc
            };
            require(
                first2 == expected,
                "np-walk-container-keep has the wrong first nPc",
            )
        }
        _ => {
            shape(row, stores.expression_arrays.get(ctors)?.len == i)?;
            let empty = snoc_of(stores, acc)?.is_none();
            shape(row, empty == (row.rule == "np-walk-container-res-empty"))
        }
    }
}
