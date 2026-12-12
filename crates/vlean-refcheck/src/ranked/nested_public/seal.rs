//! Replay of the ranked `seal` rules of the nested public certificate: the admission row and
//! the publication rows, ranked at the block's seal rank `q`. The publication rows conclude the
//! published slots' ranked facts.
//!
//! A published member's address is seeded from its publication row before any digest
//! (`Digests::seed_nested_publication`); the replay checks the slot and records the member's
//! information (`finish_nested_member`), which the interface groups and the exports read.

use vlean_cert::{ExprNode, SlotKind, SlotRole};
use vlean_hash as hash;

use super::{Context, Given};
use crate::ranked::{Fact, Replay};
use crate::structural::{Fact as StructuralFact, NpFact};
use crate::{canonical, digest_field, number, require, Error, Result};

/// Characters of `rec`, as Lean names spell the generated recursors.
const REC: [u64; 3] = ['r' as u64, 'e' as u64, 'c' as u64];

/// Check a ranked `seal` row; return the ranked facts it concludes.
pub(super) fn replay(cx: &mut Context<'_, '_, '_, '_>) -> Result<Vec<Given>> {
    let r: &Replay<'_, '_> = cx.replay;
    let n = |name| number(&r.row.fields, name);
    let (b, f) = (n("block"), n("first"));
    let np = |fact| r.structural.np(fact);
    let digest = |name| digest_field(&r.row.fields, name);
    let count = r.stores.expression_arrays.get(b)?.len;
    np(NpFact::NpHdr(
        b,
        f,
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
    ))?;
    require(n("q") == r.rank, "seal row is not at the block's seal rank")?;
    let rule = r.row.rule.as_str();
    if rule == "np-seal-adm" {
        // `AdmissionSpan(1, block, first, q)`; `BatchMode(0)` and the rank's one
        // `InterfaceAdmission` are checked for the whole certificate (`boundary.rs`, the
        // interface groups).
        require(
            r.facts.spans.contains(&(b, f, r.rank)),
            "missing nested admission interval",
        )?;
        np(NpFact::NpCertified(b, f))?;
        let root = digest("root")?;
        np(NpFact::NpBlockRoot(
            b,
            f,
            hash::to_u32s(&root),
            n("block_axioms"),
        ))?;
        require(
            digest("chain")? == root,
            "nested publication chain ends off the root",
        )?;
        np(NpFact::NpOuter(
            b,
            f,
            n("nrecs"),
            n("offset"),
            n("nrulestot"),
            hash::to_u32s(&root),
        ))?;
        return Ok(Vec::new());
    }
    np(NpFact::NpBlockRoot(
        b,
        f,
        hash::to_u32s(&digest("root")?),
        n("ax"),
    ))?;
    let i = n("i");
    let original = matches!(rule, "np-seal-publish-type" | "np-seal-publish-ctor");
    require(
        (i < count) == original,
        "publication row on the wrong side of the original members",
    )?;
    np(NpFact::NpRecE(
        b,
        f,
        i,
        n("rec_slot"),
        n("rec_nidx"),
        n("rec_tgt"),
        n("rec_nrules"),
        n("rec_type"),
        n("rec_cls"),
        n("rec_gty"),
    ))?;
    // `publish_inductive_member` and the publication row's own slot reads.
    let block_ax = r.stores.axioms.get(n("ax"))?.digest;
    let published = |id, kind: SlotKind, u: u64| -> Result<Vec<Fact>> {
        let slot = r.stores.slots.get(id)?;
        require(
            slot.kind == kind,
            "published nested slot has the wrong kind",
        )?;
        require(
            slot.u == u,
            "published nested slot has the wrong universe count",
        )?;
        require(
            slot.role == SlotRole::Admitted { rank: r.rank },
            "published nested slot is not public at the seal rank",
        )?;
        require(slot.value.is_none(), "published nested slot has a value")?;
        require(
            r.stores.axioms.get(slot.ax)?.digest == block_ax,
            "published nested slot's axiom set differs from the block's",
        )?;
        Ok(vec![
            Fact::Admitted(id),
            Fact::ConstType(id, slot.u, slot.ty),
        ])
    };
    // `family_expression_axioms`: the expression's axioms are within the block's set.
    let within = |e| -> Result<()> {
        let own = r.stores.axioms.get(r.stores.expressions.get(e)?.ax)?;
        let empty = hash::to_u32s(&hash::axiom_set(&[])?);
        if own.digest == empty || own.digest == block_ax {
            return Ok(());
        }
        let block_set = r.stores.axioms.get(n("ax"))?;
        let opened = |set: &vlean_cert::AxiomSet| {
            set.addresses
                .clone()
                .ok_or_else(|| Error("axiom set must be opened for union".into()))
        };
        let (mut joined, extra) = (opened(block_set)?, opened(own)?);
        joined.extend(extra);
        let joined: Vec<_> = joined.into_iter().map(hash::from_u32s).collect();
        require(
            hash::to_u32s(&hash::axiom_set(&joined)?) == block_ax,
            "a published expression's axioms are outside the block's set",
        )
    };
    match rule {
        "np-seal-publish-type" | "np-seal-publish-aux" => {
            let ind = n("c");
            r.structural.premise(StructuralFact::Get(
                b,
                if original { i } else { 0 },
                n("entry"),
            ))?;
            let ExprNode::Const { slot, levels } = r.stores.expressions.get(n("entry"))?.node
            else {
                return Err(Error("nested publication entry is not a constant".into()));
            };
            require(
                slot == ind && r.stores.level_arrays.get(levels)?.len == 0,
                "nested publication entry is not the member at no universes",
            )?;
            if original {
                np(NpFact::NpCtorSpec(
                    b,
                    f,
                    i,
                    n("rec_nrules"),
                    hash::to_u32s(&digest("ctor_spec")?),
                    n("ctor_axioms"),
                ))?;
            }
            let source = r.stores.slots.get(ind)?;
            require(
                source.role != SlotRole::Imported,
                "nested block member must be admitted locally",
            )?;
            let prefix = canonical(source.name)?;
            let name = if original {
                hash::hash_tagged(hash::tag::NAME_STR, &[3, REC[0], REC[1], REC[2]], &[prefix])?
            } else {
                let k = i - count + 1;
                let (two, tens, ones) = (n("rec_two_digits"), n("rec_tens"), n("rec_ones"));
                require(
                    two <= 1 && tens <= 9 && ones <= 9 && k == tens * 10 + ones,
                    "wrong auxiliary recursor digits",
                )?;
                require(
                    (two == 1) == (tens >= 1),
                    "auxiliary recursor digits have a leading zero",
                )?;
                let digit = '0' as u64;
                let (first, second) = if two == 1 {
                    (digit + tens, digit + ones)
                } else {
                    (digit + ones, 0)
                };
                let fields = [5 + two, REC[0], REC[1], REC[2], '_' as u64, first, second];
                hash::hash_tagged(hash::tag::NAME_STR, &fields, &[prefix])?
            };
            let rec = r.stores.slots.get(n("rec_slot"))?;
            require(canonical(rec.name)? == name, "wrong nested recursor name")?;

            let (np_, nidx, nctors) = (n("np"), n("rec_nidx"), n("rec_nrules"));
            let mut facts = published(n("rec_slot"), SlotKind::Recursor, n("nu") + n("large"))?;
            // `recData … pre = p.recPrefix` (`NestedPublicData.lean:86–87`); the record's motives
            // and minors (`nCls`, `nMinors`) sum with the parameters to that prefix.
            require(
                np_ + n("ncls") + n("nminors") == n("recprefix"),
                "nested recursor motives and minors do not make its prefix",
            )?;
            facts.push(Fact::RecData(n("rec_slot"), n("recprefix"), nidx));
            within(rec.ty)?;
            // The recursor's information is its rule chain, seeded by `INFO_REC` (concluded as
            // `NpInner(K, i, 0, …)`) and closed after its `nRules` rules.
            let rec_ty = cx.hashes.expr(r.stores, rec.ty)?;
            let fields = [rec.u, np_, nidx, n("ncls"), n("nminors"), 0, nctors];
            let seed = hash::hash_tagged(hash::tag::INFO_REC, &fields, &[name, rec_ty])?;
            require(
                digest("seed")? == seed,
                "wrong nested recursor rule-chain seed",
            )?;
            let rules = digest("rules")?;
            np(NpFact::NpInner(
                b,
                f,
                i,
                nctors,
                n("offset"),
                hash::to_u32s(&rules),
            ))?;
            cx.hashes
                .finish_nested_member(r.stores, n("rec_slot"), rules)?;
            if original {
                facts.extend(published(ind, SlotKind::Inductive, n("nu"))?);
                facts.push(Fact::IndData(ind, [np_, nidx, nctors, n("recursive")]));
                within(source.ty)?;
                let ty = cx.hashes.expr(r.stores, source.ty)?;
                let info = hash::inductive_info(
                    &prefix,
                    n("nu"),
                    np_,
                    nidx,
                    nctors,
                    n("recursive") == 1,
                    &ty,
                )?;
                cx.hashes.finish_nested_member(r.stores, ind, info)?;
            }
            // The chain last: its link is checked after the slot it publishes.
            np(NpFact::NpOuter(
                b,
                f,
                i,
                n("offset"),
                n("total"),
                hash::to_u32s(&digest("spec")?),
            ))?;
            Ok(facts.into_iter().map(Given::Ranked).collect())
        }
        "np-seal-publish-ctor" | "np-seal-publish-rule" => {
            let (j, ctor) = (n("j"), n("ctor"));
            np(NpFact::NpRuleE(
                b,
                f,
                i,
                j,
                ctor,
                n("nfields"),
                n("rhs"),
                n("gen"),
            ))?;
            r.stores.public_expression(n("rhs"))?;
            within(n("rhs"))?;
            // The rule item and the rule chain (`NpInner`, the next link concluded).
            np(NpFact::NpInner(
                b,
                f,
                i,
                j,
                n("offset"),
                hash::to_u32s(&digest("previous")?),
            ))?;
            let item = rule_item(cx, ctor, n("nfields"), n("rhs"))?;
            require(
                digest("next")? == hash::compress(&digest("previous")?, &item),
                "wrong nested recursor rule-chain link",
            )?;
            let mut given = vec![Given::RecItem(n("rec_slot"), j, item)];
            if original {
                np(NpFact::NpCtorE(
                    b,
                    f,
                    i,
                    j,
                    ctor,
                    n("nf"),
                    n("ctor_type"),
                    n("ctor_type_r"),
                ))?;
                let mut facts = published(ctor, SlotKind::Constructor, n("nu"))?;
                facts.push(Fact::CtorData(ctor, n("np"), n("nfields")));
                let slot = r.stores.slots.get(ctor)?;
                within(slot.ty)?;
                let ty = cx.hashes.expr(r.stores, slot.ty)?;
                let name = canonical(slot.name)?;
                let info = hash::constructor_info(&name, n("nu"), n("np"), n("nfields"), &ty)?;
                cx.hashes.finish_nested_member(r.stores, ctor, info)?;
                given.extend(facts.into_iter().map(Given::Ranked));
            }
            Ok(given)
        }
        _ => Err(Error(format!("unsupported ranked seal rule {rule}"))),
    }
}

/// `REC_RULE [nfields]; Address(ctor), ExprHash(rhs)`: a publication row's rule item.
pub(super) fn rule_item(
    cx: &mut Context<'_, '_, '_, '_>,
    ctor: vlean_cert::Id,
    nfields: u64,
    rhs: vlean_cert::Id,
) -> Result<hash::Digest> {
    let stores = cx.replay.stores;
    Ok(hash::rec_rule(&hash::RecRule {
        ctor: cx.hashes.address(stores, ctor)?,
        nfields,
        rhs: cx.hashes.expr(stores, rhs)?,
    })?)
}
