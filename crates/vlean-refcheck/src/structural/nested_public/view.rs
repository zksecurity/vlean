//! Replay of the `view` rules of the nested public certificate (`docs/nested-public/view.md`).

use vlean_cert::{ArrayNode, ExprNode, Field, RuleInstance, SlotKind};

use super::contract::Words;
use super::NpFact;
use crate::structural::{Fact, Structural};
use crate::{number, require, Error, Result, Stores};

/// The fact a `view` row concludes.
pub(super) fn conclusion(row: &RuleInstance) -> Option<NpFact> {
    let n = |name| number(&row.fields, name);
    let root = || words(row, "root");
    Some(match row.rule.as_str() {
        "np-view-blocktype" => {
            NpFact::BlockType(root()?, n("u"), n("params"), n("count"), n("i"), n("c"))
        }
        "np-view-all-nil" => NpFact::NpAll(root()?, n("count"), n("first"), 0, n("all")),
        "np-view-all-step" => NpFact::NpAll(
            root()?,
            n("count"),
            n("first"),
            n("j").checked_add(1)?,
            n("all"),
        ),
        // A source row also gives `NpViewAny` (and a constructor `NpFCtor`); the family hook
        // returns one fact per row (contract issue, header-view).
        "np-view-src-thm" => NpFact::NpViewAny(n("block"), n("first"), 0, n("c"), n("u"), n("t")),
        "np-view-src-ind" => NpFact::NpViewInd(
            n("block"),
            n("first"),
            0,
            n("c"),
            n("u"),
            n("t"),
            n("np"),
            n("nidx"),
            n("all"),
            n("ctors"),
        ),
        "np-view-src-ctor" => NpFact::NpViewCtor(
            n("block"),
            n("first"),
            0,
            n("k"),
            n("u"),
            n("t"),
            n("np"),
            n("nf"),
            n("ind"),
        ),
        "np-view-src-alias" => {
            NpFact::NpViewDefn(n("block"), n("first"), 0, n("c"), 0, n("t"), n("v"))
        }
        "np-view-src-defn" => {
            NpFact::NpViewDefn(n("block"), n("first"), 0, n("c"), n("u"), n("t"), n("v"))
        }
        "np-view-not-ind" => NpFact::NpViewNot(n("block"), n("first"), n("c"), 0),
        "np-view-not-ctor" => NpFact::NpViewNot(n("block"), n("first"), n("c"), 2),
        "np-view-not-defn-kind" | "np-view-not-defn-natop" | "np-view-not-defn-elim" => {
            NpFact::NpViewNot(n("block"), n("first"), n("c"), 3)
        }
        "np-view-not-late" => NpFact::NpViewNot(n("block"), n("first"), n("c"), n("tag")),
        "np-view-annrole-two" => NpFact::NpAnnRole(n("block"), n("first"), n("c"), 2),
        "np-view-annrole-one" => NpFact::NpAnnRole(n("block"), n("first"), n("c"), 1),
        "np-view-lit-nat" => NpFact::NpLit(n("block"), n("first"), 0, n("c")),
        "np-view-lit-str" => NpFact::NpLit(n("block"), n("first"), 1, n("c")),
        "np-view-ctorlist-nil" => NpFact::NpCtorList(n("c"), 0, n("cs")),
        "np-view-ctorlist-step" => NpFact::NpCtorList(n("c"), n("j").checked_add(1)?, n("cs")),
        _ => return None,
    })
}

/// The digest field `name` of `row`.
fn words(row: &RuleInstance, name: &str) -> Option<Words> {
    match row.fields.get(name) {
        Some(Field::Digest(d)) => Some(*d),
        _ => None,
    }
}

/// The admission rank of slot `c` (imports have rank 0), as the circuit's slot record has it.
fn slot_rank(stores: &Stores<'_>, c: u64) -> Result<u64> {
    Ok(stores.slots.get(c)?.role.admission_rank().unwrap_or(0))
}

/// `x` is the name `const(c, [])` with the empty level array `lnil`.
fn name_of(stores: &Stores<'_>, x: u64, c: u64, lnil: u64) -> Result<bool> {
    Ok(stores.level_arrays.get(lnil)?.node == ArrayNode::Nil
        && stores.expressions.get(x)?.node
            == ExprNode::Const {
                slot: c,
                levels: lnil,
            })
}

/// Check an unranked `view` row.
pub(super) fn validate(s: &Structural, row: &RuleInstance, stores: &Stores<'_>) -> Result<()> {
    let n = |name| number(&row.fields, name);
    let array = |name| stores.expression_arrays.get(n(name)).map(|a| &a.node);
    let shape = |ok: bool| require(ok, &format!("{} shape mismatch", row.rule));
    match row.rule.as_str() {
        "np-view-ctorlist-nil" => shape(*array("cs")? == ArrayNode::Nil),
        "np-view-ctorlist-step" => {
            let [ind, j, p, k, x] = ["c", "j", "p", "k", "x"].map(n);
            s.np(NpFact::NpCtorList(ind, j, p))?;
            s.premise(Fact::CtorOf(k, ind, j))?;
            shape(name_of(stores, x, k, n("lnil"))?)?;
            shape(
                *array("cs")?
                    == ArrayNode::Snoc {
                        prefix: p,
                        entry: x,
                    },
            )
        }
        "np-view-blocktype" => {
            // The member address under `bind_block(root, interfaces)` is checked by the circuit
            // only: this replay has no address digests (contract issue, header-view).
            let [ind, u, params, count, i] = ["c", "u", "params", "count", "i"].map(n);
            let root = words(row, "root").ok_or_else(|| Error("missing root".into()))?;
            let member = stores.slots.get(ind)?;
            require(
                member.kind == SlotKind::Inductive && member.u == u,
                "np-view-blocktype member is not an inductive of the block's universes",
            )?;
            require(i < count, "np-view-blocktype index is not below count")?;
            s.np(NpFact::BlockSpecPrefix(u, params, count, count, root))
        }
        "np-view-all-nil" => shape(*array("all")? == ArrayNode::Nil),
        "np-view-all-step" => {
            let [count, first, j, u, np, p, ind, x] =
                ["count", "first", "j", "u", "np", "p", "c", "x"].map(n);
            let root = words(row, "root").ok_or_else(|| Error("missing root".into()))?;
            s.np(NpFact::NpAll(root, count, first, j, p))?;
            s.np(NpFact::BlockType(root, u, np, count, j, ind))?;
            require(
                slot_rank(stores, ind)? < first,
                "np-view-all-step member rank is not below first",
            )?;
            shape(name_of(stores, x, ind, n("lnil"))?)?;
            shape(
                *array("all")?
                    == ArrayNode::Snoc {
                        prefix: p,
                        entry: x,
                    },
            )
        }
        _ => Err(Error(format!("unsupported view rule {}", row.rule))),
    }
}
