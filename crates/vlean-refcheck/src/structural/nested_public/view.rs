//! Replay of the `view` rules of the nested public certificate (`docs/nested-public/view.md`).

use vlean_cert::{ArrayNode, ExprNode, Field, RuleInstance, SlotKind};
use vlean_hash as hash;

use super::contract::Words;
use super::{Context, NpFact};
use crate::structural::{Fact, Structural};
use crate::{digest_field, number, require, Error, Result, Stores};

/// The facts a `view` row concludes.
pub(super) fn conclusion(row: &RuleInstance) -> Vec<NpFact> {
    let n = |name| number(&row.fields, name);
    let rule = row.rule.as_str();
    if !rule.starts_with("np-view-src-") && rule != "np-view-blk-ctor" {
        return single(row).into_iter().collect();
    }
    let (b, f) = (n("block"), n("first"));
    match rule {
        "np-view-src-thm" => vec![NpFact::NpViewAny(b, f, 0, n("c"), n("u"), n("t"))],
        "np-view-src-ind" => vec![
            NpFact::NpViewInd(
                b,
                f,
                0,
                n("c"),
                n("u"),
                n("t"),
                n("np"),
                n("nidx"),
                n("all"),
                n("ctors"),
            ),
            NpFact::NpViewAny(b, f, 0, n("c"), n("u"), n("t")),
        ],
        "np-view-src-ctor" => vec![
            NpFact::NpViewCtor(b, f, 0, n("k"), n("u"), n("t"), n("np"), n("nf"), n("ind")),
            NpFact::NpViewAny(b, f, 0, n("k"), n("u"), n("t")),
            NpFact::NpFCtor(b, f, n("k"), n("u"), n("t"), n("np"), n("nf")),
        ],
        "np-view-src-alias" => vec![
            NpFact::NpViewDefn(b, f, 0, n("c"), 0, n("t"), n("v")),
            NpFact::NpViewAny(b, f, 0, n("c"), 0, n("t")),
        ],
        "np-view-src-defn" => vec![
            NpFact::NpViewDefn(b, f, 0, n("c"), n("u"), n("t"), n("v")),
            NpFact::NpViewAny(b, f, 0, n("c"), n("u"), n("t")),
        ],
        "np-view-blk-ctor" => vec![
            NpFact::NpViewAny(b, f, 2, n("slot"), n("nu"), n("type")),
            NpFact::NpFCtor(b, f, n("slot"), n("nu"), n("type"), n("np"), n("nf")),
        ],
        _ => single(row).into_iter().collect(),
    }
}

/// The fact of a `view` row that gives one.
fn single(row: &RuleInstance) -> Option<NpFact> {
    let n = |name| number(&row.fields, name);
    let root = || words(row, "root");
    Some(match row.rule.as_str() {
        "np-view-blocktype" => {
            let bound = hash::inductive::bind_block(
                digest_field(&row.fields, "root").ok()?,
                digest_field(&row.fields, "interfaces").ok()?,
            );
            NpFact::BlockType(
                hash::to_u32s(&bound),
                n("u"),
                n("params"),
                n("count"),
                n("i"),
                n("c"),
            )
        }
        "np-view-all-nil" => NpFact::NpAll(root()?, n("count"), n("first"), 0, n("all")),
        "np-view-all-step" => NpFact::NpAll(
            root()?,
            n("count"),
            n("first"),
            n("j").checked_add(1)?,
            n("all"),
        ),
        "np-view-not-ind" => NpFact::NpViewNot(n("block"), n("first"), n("c"), 0),
        "np-view-not-ctor" => NpFact::NpViewNot(n("block"), n("first"), n("c"), 2),
        "np-view-not-defn-kind" | "np-view-not-defn-natop" | "np-view-not-defn-elim" => {
            NpFact::NpViewNot(n("block"), n("first"), n("c"), 3)
        }
        "np-view-not-late" => NpFact::NpViewNot(n("block"), n("first"), n("c"), n("tag")),
        "np-view-annrole-two" => NpFact::NpAnnRole(n("block"), n("first"), n("c"), 2),
        "np-view-annrole-one" => NpFact::NpAnnRole(n("block"), n("first"), n("c"), 1),
        "np-view-blk-former" => {
            NpFact::NpViewAny(n("block"), n("first"), 1, n("slot"), n("nu"), n("type"))
        }
        "np-view-gen-rec" => NpFact::NpViewAny(
            n("block"),
            n("first"),
            3,
            n("slot"),
            n("nu").checked_add(n("large"))?,
            n("gty"),
        ),
        "np-view-stage-src-family" => NpFact::NpStage(n("block"), n("first"), n("s"), n("c"), 1),
        "np-view-stage-src-stuck" => NpFact::NpStage(n("block"), n("first"), n("s"), n("c"), 0),
        "np-view-stage-blk" => NpFact::NpStage(n("block"), n("first"), n("s"), n("slot"), 1),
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
pub(super) fn validate(
    s: &Structural,
    row: &RuleInstance,
    cx: &mut Context<'_, '_, '_>,
) -> Result<()> {
    let stores = cx.stores;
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
            let [ind, u, params, count, i] = ["c", "u", "params", "count", "i"].map(n);
            let root = words(row, "root").ok_or_else(|| Error("missing root".into()))?;
            let bound = hash::inductive::bind_block(
                digest_field(&row.fields, "root")?,
                digest_field(&row.fields, "interfaces")?,
            );
            require(
                cx.hashes.address(stores, ind)?
                    == hash::member_address(&bound, hash::role::INDUCTIVE, i, 0)?,
                "np-view-blocktype member address is not member i of the bound root",
            )?;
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
        "np-view-blk-former" | "np-view-stage-blk" => {
            if row.rule == "np-view-blk-former" {
                s.np(super::header::hdr_fact(row))?;
            } else {
                require(
                    0 < n("s") && n("s") < 4,
                    "np-view-stage-blk stage is not 1, 2 or 3",
                )?;
            }
            let (b, f) = (n("block"), n("first"));
            s.np(NpFact::NpMem(
                b,
                f,
                n("t"),
                n("slot"),
                n("nidx"),
                n("nctors"),
                n("type"),
                n("typer"),
            ))
        }
        "np-view-blk-ctor" => {
            s.np(super::header::hdr_fact(row))?;
            s.np(NpFact::NpCtorE(
                n("block"),
                n("first"),
                n("t"),
                n("j"),
                n("slot"),
                n("nf"),
                n("type"),
                n("typer"),
            ))
        }
        "np-view-gen-rec" => {
            s.np(super::header::hdr_fact(row))?;
            s.np(NpFact::NpRecE(
                n("block"),
                n("first"),
                n("r"),
                n("slot"),
                n("nidx"),
                n("tgt"),
                n("nrules"),
                n("type"),
                n("cls"),
                n("gty"),
            ))
        }
        _ => Err(Error(format!("unsupported view rule {}", row.rule))),
    }
}
