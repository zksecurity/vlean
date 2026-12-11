//! Replay of the ranked `seal` rules of the nested public certificate: the admission row and
//! the publication rows, ranked at the block's seal rank `q`. The publication rows conclude the
//! published slots' ranked facts.
//!
//! Not replayed here (the circuit checks them): the inner publication chain (`NpInner`, whose
//! seed and links hash `ExprHash` digests and constructor addresses of the block's own
//! members), the interface rows, the `INFO_*`/`REC_RULE` digests, the member addresses and
//! `ExportCore`, `FamilyName`, the rule right-hand side's axioms, `RecItem` (the ranked facts set
//! has no entry for it here), and on `adm` the span, interface-admission and batch-mode reads.
//! `vlean-refcheck`'s digest pass computes an address only for imported, direct and family
//! members, so it cannot hash a nested member's address yet.

use vlean_cert::{ExprNode, SlotKind, SlotRole};
use vlean_hash as hash;

use super::Context;
use crate::ranked::{Fact, Replay};
use crate::structural::{Fact as StructuralFact, NpFact};
use crate::{canonical, digest_field, number, require, Error, Result};

/// Characters of `rec`, as Lean names spell the generated recursors.
const REC: [u64; 3] = ['r' as u64, 'e' as u64, 'c' as u64];

/// Check a ranked `seal` row; return the ranked facts it concludes.
pub(super) fn replay(cx: &mut Context<'_, '_, '_, '_>) -> Result<Vec<Fact>> {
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
            facts.push(Fact::RecData(
                n("rec_slot"),
                np_ + n("nrecs") + n("nrulestot"),
                nidx,
            ));
            if original {
                facts.extend(published(ind, SlotKind::Inductive, n("nu"))?);
                facts.push(Fact::IndData(ind, [np_, nidx, nctors, n("recursive")]));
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
            Ok(facts)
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
                return Ok(facts);
            }
            Ok(Vec::new())
        }
        _ => Err(Error(format!("unsupported ranked seal rule {rule}"))),
    }
}
