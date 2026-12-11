//! Replay of the `seal` rules of the nested public certificate (`docs/nested-public/seal.md`):
//! the same checks as `vlean-circuit`'s `rule/nested_public/seal.rs`, rule by rule.

use vlean_cert::{ExprNode, Id, RuleInstance, SlotKind, SlotRole};
use vlean_hash as hash;

use super::{Context, NpFact};
use crate::structural::{Fact, Structural};
use crate::{canonical, digest_field, number, require, Error, Result, Stores};

/// The facts a `seal` row concludes: one, or for `adm` the anchor and the start of the outer
/// publication chain, for `publish-type`/`-aux` the next link of that chain and the start of
/// the recursor's rule chain, for `publish-ctor`/`-rule` the next link of the rule chain.
pub(super) fn conclusion(row: &RuleInstance, cx: &mut Context<'_, '_, '_>) -> Vec<NpFact> {
    let n = |name| number(&row.fields, name);
    let dg = |name| digest_field(&row.fields, name).ok();
    let d = |name| dg(name).map(|digest| hash::to_u32s(&digest));
    let (b, f) = (n("block"), n("first"));
    let link = |chain: Option<hash::Digest>, offset| {
        let (i, total) = (n("i"), n("total") + n("rec_nrules"));
        chain.map(|chain| NpFact::NpOuter(b, f, i + 1, offset, total, hash::to_u32s(&chain)))
    };
    match row.rule.as_str() {
        "np-seal-adm" => {
            let initial = cx.expression_arrays.get(b).ok().and_then(|block| {
                hash::hash_tagged(hash::tag::ADDR_BLOCK, &[n("nu"), n("np"), block.len], &[]).ok()
            });
            row.rank
                .map(|q| NpFact::NpAnchor(b, f, q))
                .into_iter()
                .chain(initial.map(|d| NpFact::NpOuter(b, f, 0, 0, 0, hash::to_u32s(&d))))
                .collect()
        }
        "np-seal-publish-type" | "np-seal-publish-aux" => {
            let next = if row.rule == "np-seal-publish-type" {
                let next = dg("spec").zip(dg("ctor_spec"));
                link(
                    next.map(|(s, c)| hash::compress(&s, &c)),
                    n("offset") + n("rec_nrules"),
                )
            } else {
                link(dg("spec"), n("offset"))
            };
            // The recursor's rule chain starts at its `seed` column, which the replay checks.
            let seed = d("seed").map(|d| NpFact::NpInner(b, f, n("i"), 0, n("offset"), d));
            next.into_iter().chain(seed).collect()
        }
        "np-seal-publish-ctor" | "np-seal-publish-rule" => {
            // The next link is the row's `next` column, which the replay checks.
            let (i, j, offset) = (n("i"), n("j"), n("offset"));
            d("next")
                .map(|d| NpFact::NpInner(b, f, i, j + 1, offset, d))
                .into_iter()
                .collect()
        }
        _ => single(row).into_iter().collect(),
    }
}

fn single(row: &RuleInstance) -> Option<NpFact> {
    let n = |name| number(&row.fields, name);
    let dg = |name| digest_field(&row.fields, name).ok();
    let d = |name| dg(name).map(|digest| hash::to_u32s(&digest));
    let (b, f) = (n("block"), n("first"));
    Some(match row.rule.as_str() {
        "np-seal-member" => NpFact::NpMemOk(b, f, n("t")),
        "np-seal-memidx-nil" => NpFact::NpMemIdx(b, f, n("t"), 0),
        "np-seal-memidx-step" => NpFact::NpMemIdx(b, f, n("t"), n("i") + 1),
        "np-seal-ctor" => NpFact::NpCtorOk(b, f, n("t"), n("j")),
        "np-seal-recflag-nil" => NpFact::NpRecFlag(b, f, n("k"), 0, 0),
        "np-seal-recflag-hit" => NpFact::NpRecFlag(b, f, n("t"), n("j"), 1),
        "np-seal-recflag-miss" => NpFact::NpRecFlag(b, f, n("t"), n("j"), n("acc")),
        "np-seal-recflag-next" => NpFact::NpRecFlag(b, f, n("t"), n("nctors"), n("acc")),
        "np-seal-memokall-nil" => NpFact::NpMemOkAll(b, f, 0),
        "np-seal-memokall-step" => NpFact::NpMemOkAll(b, f, n("t") + 1),
        "np-seal-ctorokall-nil" => NpFact::NpCtorOkAll(b, f, 0, 0),
        "np-seal-ctorokall-step" => NpFact::NpCtorOkAll(b, f, n("t"), n("j") + 1),
        "np-seal-ctorokall-next" => NpFact::NpCtorOkAll(b, f, n("t") + 1, 0),
        "np-seal-seedall-nil" => NpFact::NpSeedAll(b, f, 0),
        "np-seal-seedall-member" | "np-seal-seedall-outside" => NpFact::NpSeedAll(b, f, n("c") + 1),
        "np-seal-auxall-nil" => NpFact::NpAuxAll(b, f, 0),
        "np-seal-auxall-step" => NpFact::NpAuxAll(b, f, n("a") + 1),
        "np-seal-certified" => NpFact::NpCertified(b, f),
        // `0` is the empty set here as in the circuit, not certificate set `0` (`spec-member`).
        "np-seal-spec-nil" => NpFact::NpSpec(b, f, 0, 0, d("chain")?, 0),
        "np-seal-spec-ctor-nil" => {
            NpFact::NpCtorSpec(b, f, n("t"), 0, d("chain")?, n("type_axioms"))
        }
        "np-seal-spec-ctor-step" => {
            NpFact::NpCtorSpec(b, f, n("t"), n("j") + 1, d("chain")?, n("next_axioms"))
        }
        "np-seal-spec-member" => {
            let chain = hash::compress(&dg("previous")?, &dg("ctor_spec")?);
            let next = n("offset") + n("nctors");
            NpFact::NpSpec(
                b,
                f,
                n("t") + 1,
                next,
                hash::to_u32s(&chain),
                n("next_axioms"),
            )
        }
        "np-seal-spec-root" => NpFact::NpBlockRoot(b, f, d("chain")?, n("ax")),
        "np-seal-adm"
        | "np-seal-publish-type"
        | "np-seal-publish-aux"
        | "np-seal-publish-ctor"
        | "np-seal-publish-rule" => return None,
        rule => NpFact::NpOk(b, f, group(rule.strip_prefix("np-seal-ok-")?)?),
    })
}

/// The groups of certificate fields, in `NpOk` order (`docs/nested-public/contract.md` §1.18).
const GROUPS: [&str; 10] = [
    "header", "members", "ctors", "classes", "root", "gen", "recs", "tables", "iota", "aux",
];

fn group(name: &str) -> Option<u64> {
    GROUPS.iter().position(|g| *g == name).map(|g| g as u64)
}

/// The row's reads, with the stores and the structural facts.
struct Row<'a, 'b> {
    s: &'a Structural,
    row: &'a RuleInstance,
    stores: &'a Stores<'b>,
}

impl Row<'_, '_> {
    fn n(&self, name: &str) -> u64 {
        number(&self.row.fields, name)
    }

    fn key(&self) -> (Id, u64) {
        (self.n("block"), self.n("first"))
    }

    fn fail(&self, what: &str) -> Error {
        Error(format!("{}: {what}", self.row.rule))
    }

    fn node(&self, name: &str) -> Result<ExprNode> {
        Ok(self.stores.expressions.get(self.n(name))?.node.clone())
    }

    /// The expression `name` is a sort.
    fn sort(&self, name: &str) -> Result<Id> {
        match self.node(name)? {
            ExprNode::Sort { level } => Ok(level),
            _ => Err(self.fail(&format!("{name} is not a sort"))),
        }
    }

    /// The expression `name` is `const slot levels`.
    fn constant(&self, name: &str, slot: Id, levels: Id) -> Result<()> {
        require(
            self.node(name)? == ExprNode::Const { slot, levels },
            &format!("{}: {name} is not the expected constant", self.row.rule),
        )
    }

    fn digest(&self, name: &str) -> Result<hash::Digest> {
        digest_field(&self.row.fields, name)
    }

    fn len(&self, name: &str) -> Result<u64> {
        Ok(self.stores.expression_arrays.get(self.n(name))?.len)
    }

    fn np(&self, fact: NpFact) -> Result<()> {
        self.s.np(fact)
    }

    fn fact(&self, fact: Fact) -> Result<()> {
        self.s.premise(fact)
    }

    /// `NpHdr(K, …)` from the row's header fields.
    fn hdr(&self) -> Result<()> {
        let (b, f) = self.key();
        let n = |name| self.n(name);
        self.np(NpFact::NpHdr(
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
        ))
    }

    fn hdr_a(&self) -> Result<()> {
        let (b, f) = self.key();
        let n = |name| self.n(name);
        self.np(NpFact::NpHdrA(
            b,
            f,
            n("params"),
            n("holes"),
            n("tholes"),
            n("phs"),
            n("chs"),
            n("idlv"),
            n("shlv"),
            n("reclv"),
            n("elim"),
            n("names"),
            n("recs"),
            n("memberapps"),
        ))
    }

    fn mem(&self) -> Result<()> {
        let (b, f) = self.key();
        let n = |name| self.n(name);
        self.np(NpFact::NpMem(
            b,
            f,
            n("t"),
            n("slot"),
            n("nidx"),
            n("nctors"),
            n("type"),
            n("type_r"),
        ))
    }

    fn ctor_e(&self) -> Result<()> {
        let (b, f) = self.key();
        let n = |name| self.n(name);
        self.np(NpFact::NpCtorE(
            b,
            f,
            n("t"),
            n("j"),
            n("ctor"),
            n("nf"),
            n("ctor_type"),
            n("ctor_type_r"),
        ))
    }

    /// `NpRecE(K, r, …)` from the row's `rec_*` fields.
    fn rec_e(&self, r: u64) -> Result<()> {
        let (b, f) = self.key();
        let n = |name| self.n(name);
        self.np(NpFact::NpRecE(
            b,
            f,
            r,
            n("rec_slot"),
            n("rec_nidx"),
            n("rec_tgt"),
            n("rec_nrules"),
            n("rec_type"),
            n("rec_cls"),
            n("rec_gty"),
        ))
    }
}

/// Check an unranked `seal` row.
pub(super) fn validate(
    s: &Structural,
    row: &RuleInstance,
    cx: &mut Context<'_, '_, '_>,
) -> Result<()> {
    let stores: &Stores<'_> = cx.stores;
    let r = Row { s, row, stores };
    let n = |name| r.n(name);
    let (b, f) = r.key();
    match row.rule.as_str() {
        "np-seal-member" => {
            r.hdr()?;
            r.hdr_a()?;
            r.mem()?;
            let (np, nidx, t) = (n("np"), n("nidx"), n("t"));
            r.np(NpFact::NpPiAll(
                n("type"),
                np + nidx,
                n("tele_ds"),
                n("tele_res"),
            ))?;
            r.sort("tele_res")?;
            r.rec_e(t)?;
            let mi = n("recprefix") + nidx;
            r.fact(Fact::PiTail(n("rec_type"), mi, n("major")))?;
            match r.node("major")? {
                ExprNode::Pi { domain, .. } if domain == n("major_dom") => {}
                _ => return Err(r.fail("the major binder is not a pi over major_dom")),
            }
            r.fact(Fact::Spine(
                n("major_dom"),
                n("major_head"),
                n("major_args"),
            ))?;
            r.constant("major_head", n("slot"), n("shlv"))?;
            r.np(NpFact::NpTake(n("major_args"), np, n("major_lead")))?;
            require(
                r.len("major_lead")? == np,
                "np-seal-member leading parameter count",
            )?;
            r.np(NpFact::NpBvarSeq(n("major_lead"), mi))?;
            r.np(NpFact::NpInfer(
                b,
                f,
                0,
                n("typed_h"),
                0,
                n("type_r"),
                n("typed_sort"),
            ))?;
            r.sort("typed_sort")?;
            r.np(NpFact::NpStrip(
                n("type_r"),
                np + nidx,
                n("strip_ds"),
                n("strip_body"),
            ))?;
            require(
                r.sort("strip_body")? == n("sort"),
                "np-seal-member former does not end in the block sort",
            )?;
            r.np(NpFact::NpOpen(
                n("type_r"),
                np,
                0,
                n("params"),
                n("open_body"),
            ))?;
            r.np(NpFact::NpMemIdx(b, f, t, nidx))
        }
        "np-seal-memidx-nil"
        | "np-seal-memokall-nil"
        | "np-seal-ctorokall-nil"
        | "np-seal-seedall-nil"
        | "np-seal-auxall-nil" => Ok(()),
        "np-seal-memidx-step" => {
            r.hdr()?;
            r.mem()?;
            let (np, i, t) = (n("np"), n("i"), n("t"));
            r.np(NpFact::NpMemIdx(b, f, t, i))?;
            r.np(NpFact::NpOpen(
                n("type_r"),
                np + n("nidx"),
                0,
                n("tfvs"),
                n("trest"),
            ))?;
            r.fact(Fact::Get(n("tfvs"), np + i, n("fv")))?;
            match r.node("fv")? {
                ExprNode::Fvar { ty, .. } if ty == n("fv_type") => {}
                _ => return Err(r.fail("the index binder is not an fvar of type fv_type")),
            }
            r.np(NpFact::NpInfer(
                b,
                f,
                1,
                n("inf_h"),
                np + i,
                n("fv_type"),
                n("inf_sort"),
            ))?;
            r.sort("inf_sort").map(drop)
        }
        "np-seal-ctor" => {
            r.hdr()?;
            r.hdr_a()?;
            r.mem()?;
            r.ctor_e()?;
            let (np, nf, nidx, slot) = (n("np"), n("nf"), n("nidx"), n("slot"));
            r.fact(Fact::PiTail(n("ctor_type"), np + nf, n("heads_body")))?;
            r.fact(Fact::Spine(
                n("heads_body"),
                n("heads_head"),
                n("heads_args"),
            ))?;
            r.constant("heads_head", slot, n("idlv"))?;
            r.np(NpFact::NpInfer(
                b,
                f,
                1,
                n("typed_h"),
                0,
                n("ctor_type_r"),
                n("typed_sort"),
            ))?;
            r.sort("typed_sort")?;
            r.np(NpFact::NpStrip(
                n("ctor_type_r"),
                np + nf,
                n("strip_pre"),
                n("strip_body"),
            ))?;
            r.fact(Fact::Spine(
                n("strip_body"),
                n("strip_head"),
                n("strip_args"),
            ))?;
            r.constant("strip_head", slot, n("shlv"))?;
            require(
                r.len("strip_args")? == np + nidx,
                "np-seal-ctor result argument count",
            )?;
            r.np(NpFact::NpTake(n("strip_args"), np, n("strip_ps")))?;
            r.np(NpFact::NpBvarSeq(n("strip_ps"), np + nf))?;
            r.np(NpFact::NpOpen(
                n("ctor_type_r"),
                np,
                0,
                n("open_ps"),
                n("open_rest"),
            ))?;
            r.np(NpFact::NpOpen(
                n("type_r"),
                np,
                0,
                n("open_ps"),
                n("open_tbody"),
            ))?;
            r.np(NpFact::NpOpen(
                n("open_rest"),
                nf,
                np,
                n("open_xs"),
                n("open_resid"),
            ))?;
            r.fact(Fact::Spine(n("open_resid"), n("open_head"), n("open_args")))?;
            r.constant("open_head", slot, n("shlv"))?;
            r.np(NpFact::NpTake(n("open_args"), np, n("open_ps")))?;
            require(
                r.len("open_args")? == np + nidx,
                "np-seal-ctor opened argument count",
            )?;
            r.np(NpFact::NpDropL(n("open_args"), np, n("open_idx")))?;
            r.np(NpFact::NpFields(
                b,
                f,
                1,
                n("isprop"),
                n("large"),
                n("sort"),
                np,
                n("open_xs"),
                n("open_idx"),
                0,
            ))
        }
        "np-seal-recflag-nil" => r.hdr(),
        "np-seal-recflag-hit" | "np-seal-recflag-miss" => {
            r.ctor_e()?;
            let hit = row.rule == "np-seal-recflag-hit";
            r.np(NpFact::NpPiDomMent(n("ctor_type"), b, u64::from(hit)))?;
            if !hit {
                r.np(NpFact::NpRecFlag(b, f, n("t"), n("j") + 1, n("acc")))?;
            }
            Ok(())
        }
        "np-seal-recflag-next" => {
            r.mem()?;
            r.np(NpFact::NpRecFlag(b, f, n("t") + 1, 0, n("acc")))
        }
        "np-seal-memokall-step" => {
            let t = n("t");
            r.np(NpFact::NpMemOkAll(b, f, t))?;
            r.np(NpFact::NpMemOk(b, f, t))
        }
        "np-seal-ctorokall-step" => {
            let (t, j) = (n("t"), n("j"));
            r.np(NpFact::NpCtorOkAll(b, f, t, j))?;
            r.np(NpFact::NpCtorOk(b, f, t, j))
        }
        "np-seal-ctorokall-next" => {
            r.mem()?;
            r.np(NpFact::NpCtorOkAll(b, f, n("t"), n("nctors")))
        }
        "np-seal-seedall-member" => {
            let cls = n("c");
            r.np(NpFact::NpSeedAll(b, f, cls))?;
            r.np(NpFact::NpCls(
                b,
                f,
                cls,
                n("ind"),
                n("lvls"),
                n("ds"),
                n("npc"),
                n("cls_nidx"),
                n("member"),
                n("cls_nctors"),
                n("former_ty"),
            ))?;
            require(
                n("member") != 0,
                "np-seal-seedall-member skips an outside class",
            )
        }
        "np-seal-seedall-outside" => {
            let cls = n("c");
            r.np(NpFact::NpSeedAll(b, f, cls))?;
            r.np(NpFact::NpSeedOk(b, f, cls))
        }
        "np-seal-auxall-step" => {
            r.hdr()?;
            let a = n("a");
            r.np(NpFact::NpAuxAll(b, f, a))?;
            r.np(NpFact::NpAux(b, f, a, n("m"), n("gnp"), n("gnctors")))?;
            r.rec_e(n("k") + a)?;
            r.np(NpFact::NpAuxRule(b, f, a, n("rec_nrules")))
        }
        "np-seal-certified" => {
            (0..GROUPS.len() as u64).try_for_each(|g| r.np(NpFact::NpOk(b, f, g)))
        }
        rule if rule.starts_with("np-seal-ok-") => match &rule["np-seal-ok-".len()..] {
            "classes" => r.np(NpFact::NpClasses(b, f)),
            "gen" => r.np(NpFact::NpGen(b, f)),
            "recs" => r.np(NpFact::NpRecsDone(b, f)),
            "tables" => r.np(NpFact::NpTablesDone(b, f)),
            group => {
                r.hdr()?;
                match group {
                    "header" => Ok(()),
                    "members" => r.np(NpFact::NpMemOkAll(b, f, n("k"))),
                    "ctors" => {
                        r.np(NpFact::NpCtorOkAll(b, f, n("k"), 0))?;
                        r.np(NpFact::NpRecFlag(b, f, 0, 0, n("recursive")))
                    }
                    "root" => {
                        r.np(NpFact::NpRootOk(b, f))?;
                        r.np(NpFact::NpSeedAll(b, f, n("ncls")))
                    }
                    "iota" => r.np(NpFact::NpIotaAll(b, f, n("nrecs"), 0)),
                    "aux" => r.np(NpFact::NpAuxAll(b, f, n("naux"))),
                    _ => Err(r.fail("unknown group")),
                }
            }
        },
        "np-seal-spec-nil" => {
            r.hdr()?;
            let count = r.len("block")?;
            let initial =
                hash::hash_tagged(hash::tag::ADDR_BLOCK, &[n("nu"), n("np"), count], &[])?;
            require(
                r.digest("chain")? == initial,
                "np-seal-spec-nil wrong block header",
            )
        }
        "np-seal-spec-ctor-nil" | "np-seal-spec-ctor-step" => {
            let t = n("t");
            r.fact(Fact::Get(b, t, n("entry")))?;
            match r.node("entry")? {
                ExprNode::Const { slot, .. } if slot == n("parent") => {}
                _ => return Err(r.fail("the block entry is not the parent constant")),
            }
            let nil = row.rule == "np-seal-spec-ctor-nil";
            let member = if nil { n("slot") } else { n("ctor") };
            let slot = stores.slots.get(member)?;
            require(
                slot.role != SlotRole::Imported,
                "nested block member must be admitted locally",
            )?;
            let name = canonical(slot.name)?;
            let relative = r.digest("relative")?;
            require(
                cx.hashes.block_expr(stores, b, slot.ty)? == relative,
                "wrong block-relative digest in nested specification",
            )?;
            let external = block_axioms(stores, b, slot.ty)?;
            require(
                union(stores, &external)? == stores.axioms.get(n("type_axioms"))?.digest,
                "wrong block axioms in nested specification",
            )?;
            let chain = if nil {
                r.mem()?;
                require(
                    n("parent") == member && slot.kind == SlotKind::Inductive,
                    "wrong inductive in nested specification",
                )?;
                hash::hash_tagged(hash::tag::IND_SPEC, &[n("nctors")], &[name, relative])?
            } else {
                r.ctor_e()?;
                let previous = r.digest("previous")?;
                r.np(NpFact::NpCtorSpec(
                    b,
                    f,
                    t,
                    n("j"),
                    hash::to_u32s(&previous),
                    n("prior_axioms"),
                ))?;
                require(
                    slot.kind == SlotKind::Constructor,
                    "expected a public constructor in nested specification",
                )?;
                require(
                    union(stores, &[n("prior_axioms"), n("type_axioms")])?
                        == stores.axioms.get(n("next_axioms"))?.digest,
                    "wrong axiom union in nested specification",
                )?;
                hash::compress(&hash::compress(&previous, &name), &relative)
            };
            require(
                r.digest("chain")? == chain,
                "wrong nested specification chain",
            )
        }
        "np-seal-spec-member" => {
            let t = n("t");
            // The fold starts from the empty set (`1c75dc83` `nested/spec.rs`), which `spec-nil`
            // concludes as `0`, the circuit's empty set. Certificate set `0` may be any set, so
            // member 0 reads that fact at `0` and unions nothing before its own set.
            let prior = (t > 0).then(|| n("prior_axioms"));
            if t == 0 {
                require(
                    stores.axioms.get(n("prior_axioms"))?.digest
                        == hash::to_u32s(&hash::axiom_set(&[])?),
                    "nested specification fold does not start from the empty set",
                )?;
            }
            let sets: Vec<Id> = prior.into_iter().chain([n("member_axioms")]).collect();
            require(
                union(stores, &sets)? == stores.axioms.get(n("next_axioms"))?.digest,
                "wrong axiom union in nested specification",
            )?;
            r.mem()?;
            require(
                t < r.len("block")?,
                "nested specification member is out of range",
            )?;
            let previous = hash::to_u32s(&r.digest("previous")?);
            r.np(NpFact::NpSpec(
                b,
                f,
                t,
                n("offset"),
                previous,
                prior.unwrap_or(0),
            ))?;
            let ctor_spec = hash::to_u32s(&r.digest("ctor_spec")?);
            r.np(NpFact::NpCtorSpec(
                b,
                f,
                t,
                n("nctors"),
                ctor_spec,
                n("member_axioms"),
            ))
        }
        "np-seal-spec-root" => {
            let chain = hash::to_u32s(&r.digest("chain")?);
            let count = r.len("block")?;
            // An empty block's set is the fold's start, `spec-nil`'s empty set `0`.
            let ax = if count == 0 {
                require(
                    union(stores, &[n("ax")])? == hash::to_u32s(&hash::axiom_set(&[])?),
                    "nonempty axiom set of an empty nested block",
                )?;
                0
            } else {
                n("ax")
            };
            r.np(NpFact::NpSpec(b, f, count, n("offset"), chain, ax))
        }
        _ => Err(Error(format!("unsupported seal rule {}", row.rule))),
    }
}

/// `BlockAxioms(block, ty, ·)`: the axiom sets of the constants `ty` mentions outside the block.
fn block_axioms(stores: &Stores<'_>, block: Id, ty: Id) -> Result<Vec<Id>> {
    let mut own = Vec::new();
    let mut id = block;
    while let vlean_cert::ArrayNode::Snoc { prefix, entry } = stores.expression_arrays.get(id)?.node
    {
        if let ExprNode::Const { slot, .. } = stores.expressions.get(entry)?.node {
            own.push(slot);
        }
        id = prefix;
    }
    let (mut roots, mut seen, mut external) = (vec![ty], Vec::new(), Vec::new());
    while let Some(e) = roots.pop() {
        if seen.contains(&e) {
            continue;
        }
        seen.push(e);
        match stores.expressions.get(e)?.node {
            ExprNode::Const { slot, .. } if !own.contains(&slot) => {
                external.push(stores.slots.get(slot)?.ax);
            }
            ExprNode::App { function, argument } => roots.extend([function, argument]),
            ExprNode::Pi { domain, body } | ExprNode::Lam { domain, body } => {
                roots.extend([domain, body])
            }
            ExprNode::Let { ty, value, body } => roots.extend([ty, value, body]),
            ExprNode::Proj { target, .. } => roots.push(target),
            _ => (),
        }
    }
    Ok(external)
}

/// The digest of the union of the axiom sets `ids` (`AxiomUnion`), as `Stores::axiom_union`.
fn union(stores: &Stores<'_>, ids: &[Id]) -> Result<[u32; 8]> {
    let empty = hash::to_u32s(&hash::axiom_set(&[])?);
    let mut sets: Vec<_> = ids
        .iter()
        .map(|&id| stores.axioms.get(id))
        .collect::<Result<_>>()?;
    sets.retain(|set| set.digest != empty);
    sets.sort_by_key(|set| set.digest);
    sets.dedup_by_key(|set| set.digest);
    match sets.as_slice() {
        [] => return Ok(empty),
        [set] => return Ok(set.digest),
        _ => (),
    }
    let mut addresses = Vec::new();
    for set in sets {
        let opening = set
            .addresses
            .as_ref()
            .ok_or_else(|| Error("axiom set must be opened for union".into()))?;
        addresses.extend(opening.iter().copied().map(hash::from_u32s));
    }
    Ok(hash::to_u32s(&hash::axiom_set(&addresses)?))
}
