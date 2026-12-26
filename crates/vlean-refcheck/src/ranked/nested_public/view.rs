//! Replay of the ranked `view` rules of the nested public certificate: the source entries of
//! `fv/Spec/Rules/Families/NestedSources.lean`, ranked at `first` (R@first).

use vlean_cert::{ArrayNode, ExprNode, Field, SlotKind};
use vlean_hash as hash;

use super::Context;
use crate::ranked::{Fact, Replay};
use crate::structural::Fact as SFact;
use crate::structural::NpFact;
use crate::{require, Error, Result};

/// Check a ranked `view` row; return the ranked fact it concludes, if any.
pub(super) fn replay(cx: &mut Context<'_, '_, '_, '_>) -> Result<Option<Fact>> {
    let r = cx.replay;
    let mut address = |c: u64| cx.hashes.address(r.stores, c);
    let n = |name| r.n(name);
    let rule = r.row.rule.as_str();
    require(r.rank == n("first"), "R@first row is not ranked at first")?;
    match rule {
        "np-view-src-thm" => source_type(r, n("c"), n("u"), n("t"))?,
        "np-view-src-ind" => {
            let [c, u, t, np, nidx, nctors, rec, count, i, all, ctors] = [
                "c", "u", "t", "np", "nidx", "nctors", "rec", "count", "i", "all", "ctors",
            ]
            .map(n);
            let bound = bound_root(r)?;
            source_type(r, c, u, t)?;
            r.premise(1, Fact::IndData(c, [np, nidx, nctors, rec]))?;
            r.structural
                .np(NpFact::BlockType(bound, u, np, count, i, c))?;
            r.structural
                .np(NpFact::NpAll(bound, count, n("first"), count, all))?;
            r.structural.np(NpFact::NpCtorList(c, nctors, ctors))?;
        }
        "np-view-src-ctor" => {
            let [k, u, t, ind, j, np, nf, count, i] =
                ["k", "u", "t", "ind", "j", "np", "nf", "count", "i"].map(n);
            let bound = bound_root(r)?;
            source_type(r, k, u, t)?;
            r.structural
                .np(NpFact::BlockType(bound, u, np, count, i, ind))?;
            require(
                r.stores.slots.get(ind)?.role.admission_rank().unwrap_or(0) < n("first"),
                "np-view-src-ctor parent is not before first",
            )?;
            r.structural.premise(SFact::CtorOf(k, ind, j))?;
            r.premise(1, Fact::CtorData(k, np, nf))?;
        }
        "np-view-src-alias" => {
            let [c, s, t, target, lnil, v] = ["c", "s", "t", "target", "lnil", "v"].map(n);
            require(
                r.stores.expressions.get(t)?.node == ExprNode::Sort { level: s },
                "np-view-src-alias type is not a sort",
            )?;
            source_type(r, c, 0, t)?;
            plain_definition(r, c)?;
            nat_op_class(r, address(c)?, 0)?;
            require(
                r.stores.level_arrays.get(lnil)?.node == ArrayNode::Nil
                    && r.stores.expressions.get(v)?.node
                        == ExprNode::Const {
                            slot: target,
                            levels: lnil,
                        },
                "np-view-src-alias value is not a constant without levels",
            )?;
            r.premise(1, Fact::ConstValue(c, v))?;
            same_provider(r)?;
        }
        "np-view-src-defn" => {
            let [c, u, t, v] = ["c", "u", "t", "v"].map(n);
            source_type(r, c, u, t)?;
            syntax(r, v, u)?;
            plain_definition(r, c)?;
            nat_op_class(r, address(c)?, 0)?;
            r.premise(1, Fact::ConstValue(c, v))?;
            same_provider(r)?;
        }
        "np-view-not-ind" | "np-view-not-ctor" | "np-view-not-defn-kind" => {
            let kind = match rule {
                "np-view-not-ind" => SlotKind::Inductive,
                "np-view-not-ctor" => SlotKind::Constructor,
                _ => SlotKind::Definition,
            };
            require(
                r.stores.slots.get(n("c"))?.kind != kind,
                &format!("{rule} slot has the excluded kind"),
            )?;
        }
        "np-view-not-defn-natop" => {
            require(n("class") != 0, "np-view-not-defn-natop class is 0")?;
            nat_op_class(r, address(n("c"))?, n("class"))?;
            require(
                n("elim") == u64::from(eliminator(&r.stores.slots.get(n("c"))?.kind)),
                "np-view-not-defn-natop eliminator column",
            )?;
        }
        "np-view-not-defn-elim" => {
            require(
                eliminator(&r.stores.slots.get(n("c"))?.kind),
                "np-view-not-defn-elim slot is not an eliminator",
            )?;
            nat_op_class(r, address(n("c"))?, n("class"))?;
        }
        "np-view-not-late" => require(
            r.stores
                .slots
                .get(n("c"))?
                .role
                .admission_rank()
                .unwrap_or(0)
                >= n("first"),
            "np-view-not-late slot is before first",
        )?,
        "np-view-annrole-two" | "np-view-annrole-one" => {
            let rank = r.stores.slots.get(n("c"))?.role.admission_rank();
            require(
                rank.unwrap_or(0) < n("first"),
                &format!("{rule} slot is not before first"),
            )?;
            let arity = if rule == "np-view-annrole-two" { 2 } else { 1 };
            let own = address(n("c"))?;
            require(
                hash::reserved::binder_annotations()
                    .iter()
                    .any(|&(pin, count)| count == arity && pin == own),
                &format!("{rule} slot is not a pinned wrapper of that arity"),
            )?;
        }
        "np-view-lit-nat" | "np-view-lit-str" => {
            let string = rule == "np-view-lit-str";
            let mut pins = vec![
                (
                    "c",
                    if string {
                        hash::string_address()
                    } else {
                        hash::nat_address()
                    },
                ),
                ("nat_zero", hash::nat_constructor_address(false)),
                ("nat_succ", hash::nat_constructor_address(true)),
            ];
            if string {
                pins.extend([
                    ("string_of_list", hash::string_of_list_address()),
                    ("list_nil", hash::list_nil_address()),
                    ("list_cons", hash::list_cons_address()),
                    ("char_of_nat", hash::char_of_nat_address()),
                ]);
            }
            for (name, pin) in pins {
                require(
                    address(n(name))? == pin,
                    &format!("{rule} {name} is not the pinned literal package member"),
                )?;
                r.implicit_pin(n(name))?;
            }
            r.premise(0, Fact::ConstType(n("c"), 0, n("t")))?;
            r.premise(1, Fact::ConstType(n("nat_zero"), 0, n("t_zero")))?;
            r.premise(2, Fact::ConstType(n("nat_succ"), 0, n("t_succ")))?;
            if rule == "np-view-lit-str" {
                for (index, (name, arity)) in [
                    ("string_of_list", 0),
                    ("list_nil", 1),
                    ("list_cons", 1),
                    ("char_of_nat", 0),
                ]
                .into_iter()
                .enumerate()
                {
                    let member = n(name);
                    let ty = r.stores.slots.get(member)?.ty;
                    r.premise(3 + index, Fact::ConstType(member, arity, ty))?;
                }
            }
        }
        "np-view-stage-src-family" | "np-view-stage-src-stuck" => {
            let c = n("c");
            require(n("s") < 4, &format!("{rule} stage is not below 4"))?;
            r.premise(0, Fact::ConstType(c, n("u"), n("t")))?;
            let kind = &r.stores.slots.get(c)?.kind;
            if rule == "np-view-stage-src-family" {
                require(
                    *kind == SlotKind::Inductive,
                    "np-view-stage-src-family slot is not an inductive",
                )?;
            } else {
                require(
                    matches!(kind, SlotKind::Axiom | SlotKind::Opaque) && !eliminator(kind),
                    "np-view-stage-src-stuck slot is not an axiom or opaque",
                )?;
                nat_op_class(r, address(c)?, 0)?;
            }
        }
        _ => return Err(Error(format!("unsupported ranked view rule {rule}"))),
    }
    Ok(None)
}

/// Source rows carry the bound digest of the structure and interface in `root`.
fn bound_root(r: &Replay<'_, '_>) -> Result<[u32; 8]> {
    match r.row.fields.get("root") {
        Some(Field::Digest(d)) => Ok(*d),
        _ => Err(Error("missing root".into())),
    }
}

/// `Syntax arity e` (`NestedLiteral.lean:14–15`).
fn syntax(r: &Replay<'_, '_>, e: u64, arity: u64) -> Result<()> {
    let e = r.stores.expressions.get(e)?;
    require(
        e.lbr == 0 && e.fvb == 0 && e.lpb <= arity,
        &format!("{} source term is not Syntax at its arity", r.row.rule),
    )
}

/// `∃ q, before.1.constType c u t q` (premise 0) and `Syntax u t`.
fn source_type(r: &Replay<'_, '_>, c: u64, u: u64, t: u64) -> Result<()> {
    r.premise(0, Fact::ConstType(c, u, t))?;
    syntax(r, t, u)
}

/// The `NatOp` class of a slot with address `address` is `class`.
fn nat_op_class(r: &Replay<'_, '_>, address: hash::Digest, class: u64) -> Result<()> {
    require(
        u64::from(hash::reserved::nat_primitive_class(&address)) == class,
        &format!("{} natOpClass mismatch", r.row.rule),
    )
}

/// The `eliminator` column: recursors and the quotient eliminators.
fn eliminator(kind: &SlotKind) -> bool {
    matches!(
        kind,
        SlotKind::Recursor | SlotKind::QuotLift | SlotKind::QuotInd
    )
}

/// `kind = definition` (with `natOpClass = 0` and `eliminator = false` from the class check and
/// the kind).
fn plain_definition(r: &Replay<'_, '_>, c: u64) -> Result<()> {
    require(
        r.stores.slots.get(c)?.kind == SlotKind::Definition,
        &format!("{} slot is not a definition", r.row.rule),
    )
}

/// `constType` and `constValue` at one provider `q`.
fn same_provider(r: &Replay<'_, '_>) -> Result<()> {
    require(
        r.premise_rank(0) == r.premise_rank(1),
        &format!("{} type and value come from different ranks", r.row.rule),
    )
}
