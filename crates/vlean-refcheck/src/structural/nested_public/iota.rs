//! Replay of the `iota` rules of the nested public certificate (`docs/nested-public/iota.md`).

use vlean_cert::{ExprNode, RuleInstance};

use super::recursor::Row;
use super::NpFact;
use crate::structural::{Fact, Structural};
use crate::{require, Error, Result, Stores};

/// The fact an `iota` row concludes.
pub(super) fn conclusion(row: &RuleInstance) -> Option<NpFact> {
    let w = Row(row);
    let n = |name| w.n(name);
    let [b, f] = w.key();
    Some(match row.rule.as_str() {
        "np-iota-fire-plain"
        | "np-iota-fire-fb-short"
        | "np-iota-fire-fb-nopi"
        | "np-iota-fire-fb-nohead" => NpFact::NpFire(b, f, n("r"), 0, 0, 0),
        "np-iota-fire-nested" => NpFact::NpFire(b, f, n("r"), 1, n("us"), n("pins")),
        "np-iota-frame" => {
            NpFact::NpIotaFrame(b, f, n("r"), n("pre"), n("doms"), n("body"), n("u"))
        }
        "np-iota-minors-nil" => NpFact::NpMinors(b, f, n("r"), n("mot"), 0, n("acc")),
        "np-iota-minors-hit" => {
            NpFact::NpMinors(b, f, n("r"), n("mot"), n("q").checked_add(1)?, n("acc2"))
        }
        "np-iota-minors-miss-before" | "np-iota-minors-miss-index" | "np-iota-minors-other" => {
            NpFact::NpMinors(b, f, n("r"), n("mot"), n("q").checked_add(1)?, n("acc"))
        }
        "np-iota-partsof" => NpFact::NpPartsOf(
            b,
            f,
            n("r"),
            n("i"),
            n("fd"),
            n("idx"),
            n("us"),
            n("params"),
        ),
        "np-iota-partsat-plain" => {
            NpFact::NpPartsAt(b, f, n("r"), n("i"), n("fd"), n("idx"), n("lv"), n("ps"))
        }
        "np-iota-partsat-nested" => NpFact::NpPartsAt(
            b,
            f,
            n("r"),
            n("i"),
            n("fd"),
            n("idx"),
            n("lvls"),
            n("pins"),
        ),
        "np-iota-lvleql-nil" | "np-iota-lvleql-cons" => {
            NpFact::NpLvlEqL(b, f, n("as"), n("bs"), n("j"))
        }
        "np-iota-ann-levels" | "np-iota-ann-unary" | "np-iota-ann-binary" => {
            NpFact::NpAnnEq(b, f, n("h"), n("s"), n("c"))
        }
        "np-iota-annl-nil" | "np-iota-annl-cons" => NpFact::NpAnnL(b, f, n("as"), n("bs"), n("j")),
        "np-iota-rule-levels" | "np-iota-rule-ann" => NpFact::NpIota(b, f, n("r"), n("i")),
        "np-iota-iotaall-nil" => NpFact::NpIotaAll(b, f, 0, 0),
        "np-iota-iotaall-step" => NpFact::NpIotaAll(b, f, n("r"), n("i").checked_add(1)?),
        "np-iota-iotaall-next" => NpFact::NpIotaAll(b, f, n("r").checked_add(1)?, 0),
        _ => return None,
    })
}

/// Check an unranked `iota` row.
pub(super) fn validate(s: &Structural, row: &RuleInstance, stores: &Stores<'_>) -> Result<()> {
    let w = Row(row);
    let n = |name| w.n(name);
    let [b, f] = w.key();
    let np = |fact| s.np(fact);
    let fact = |fact| s.premise(fact);
    let rule = row.rule.as_str();
    let shape = |ok: bool| require(ok, &format!("{rule} shape mismatch"));
    let expr = |id| stores.expressions.get(id).map(|e| &e.node);
    let len = |id| stores.expression_arrays.get(id).map(|a| a.len);
    // `m = len - n` in `Nat`, with the row's `short` flag.
    let truncated = |m: u64, len: u64, k: u64| {
        let short = n("short");
        require(short <= 1, &format!("{rule} short is not a bit"))?;
        if short == 0 {
            require(
                m + k == len,
                &format!("{rule} truncated subtraction mismatch"),
            )
        } else {
            require(
                m == 0 && len < k,
                &format!("{rule} truncated subtraction mismatch"),
            )
        }
    };
    let fire_base = || -> Result<()> {
        np(w.rec_e(n("r")))?;
        np(w.hdr())
    };
    let rp = || n("h_rec_prefix");
    match rule {
        "np-iota-fire-plain" => {
            fire_base()?;
            require(n("tgt") < n("h_k"), "np-iota-fire-plain outside major")
        }
        "np-iota-fire-nested" => {
            fire_base()?;
            require(n("h_k") <= n("tgt"), &format!("{rule} member major"))?;
            let n_i = n("n_idx");
            np(NpFact::NpStrip(n("ty"), rp() + n_i, n("pre"), n("body")))?;
            let dom = n("dom");
            shape(matches!(*expr(n("body"))?, ExprNode::Pi { domain, .. } if domain == dom))?;
            fact(Fact::Spine(dom, n("head"), n("args")))?;
            shape(
                matches!(*expr(n("head"))?, ExprNode::Const { levels, .. } if levels == n("us")),
            )?;
            truncated(n("m"), len(n("args"))?, n_i)?;
            np(NpFact::NpTake(n("args"), n("m"), n("kept")))?;
            np(NpFact::NpMap(
                4,
                n_i,
                0,
                0,
                n("ea"),
                n("la"),
                n("kept"),
                n("pins"),
            ))
        }
        "np-iota-fire-fb-short" => {
            fire_base()?;
            require(n("h_k") <= n("tgt"), &format!("{rule} member major"))?;
            np(NpFact::NpPiAll(n("ty"), n("np"), n("ds"), n("res")))?;
            require(
                n("np") < rp() + n("n_idx"),
                "np-iota-fire-fb-short has the major binder",
            )
        }
        "np-iota-fire-fb-nopi" => {
            fire_base()?;
            require(n("h_k") <= n("tgt"), &format!("{rule} member major"))?;
            np(NpFact::NpStrip(
                n("ty"),
                rp() + n("n_idx"),
                n("pre"),
                n("body"),
            ))?;
            require(
                !matches!(expr(n("body"))?, ExprNode::Pi { .. }),
                "np-iota-fire-fb-nopi major is a binder",
            )
        }
        "np-iota-fire-fb-nohead" => {
            fire_base()?;
            require(n("h_k") <= n("tgt"), &format!("{rule} member major"))?;
            np(NpFact::NpStrip(
                n("ty"),
                rp() + n("n_idx"),
                n("pre"),
                n("body"),
            ))?;
            let dom = n("dom");
            shape(matches!(*expr(n("body"))?, ExprNode::Pi { domain, .. } if domain == dom))?;
            fact(Fact::Spine(dom, n("head"), n("args")))?;
            require(
                !matches!(expr(n("head"))?, ExprNode::Const { .. }),
                "np-iota-fire-fb-nohead head is a constant",
            )
        }
        "np-iota-frame" => {
            np(w.rec_e(n("r")))?;
            np(w.hdr())?;
            let (pre, k, n_idx) = (n("pre"), n("k"), n("n_idx"));
            np(NpFact::NpStrip(n("ty"), rp(), pre, n("rest")))?;
            np(NpFact::NpStrip(n("rest"), n_idx + 1, n("doms"), n("body")))?;
            fact(Fact::Spine(n("body"), n("bh"), n("bargs")))?;
            shape(*expr(n("bh"))? == ExprNode::Bvar { index: k })?;
            let length = len(pre)?;
            require(
                n_idx < k && k < n_idx + 1 + length,
                "np-iota-frame motive out of the prefix",
            )?;
            fact(Fact::Get(pre, length - 1 - (k - (n_idx + 1)), n("d")))?;
            np(NpFact::NpPiAll(n("d"), n("dn"), n("dds"), n("dres")))?;
            shape(*expr(n("dres"))? == ExprNode::Sort { level: n("u") })
        }
        "np-iota-minors-nil" => {
            shape(stores.expression_arrays.get(n("acc"))?.node == vlean_cert::ArrayNode::Nil)
        }
        "np-iota-minors-hit"
        | "np-iota-minors-miss-before"
        | "np-iota-minors-miss-index"
        | "np-iota-minors-other" => {
            let (r, mot, q, pre) = (n("r"), n("mot"), n("q"), n("pre"));
            np(NpFact::NpMinors(b, f, r, mot, q, n("acc")))?;
            np(NpFact::NpIotaFrame(
                b,
                f,
                r,
                pre,
                n("doms"),
                n("body"),
                n("u"),
            ))?;
            fact(Fact::Get(pre, q, n("d")))?;
            np(NpFact::NpPiAll(n("d"), n("n"), n("ds"), n("res")))?;
            fact(Fact::Spine(n("res"), n("head"), n("hargs")))?;
            let head = expr(n("head"))?;
            match rule {
                "np-iota-minors-hit" => {
                    let m = n("m");
                    shape(*head == ExprNode::Bvar { index: m })?;
                    require(
                        mot < q && m == n("n") + (q - 1 - mot),
                        "np-iota-minors-hit not the motive",
                    )?;
                    shape(*expr(n("qv"))? == ExprNode::Bvar { index: q })?;
                    shape(
                        stores.expression_arrays.get(n("acc2"))?.node
                            == vlean_cert::ArrayNode::Snoc {
                                prefix: n("acc"),
                                entry: n("qv"),
                            },
                    )
                }
                "np-iota-minors-miss-before" => {
                    shape(*head == ExprNode::Bvar { index: n("m") })?;
                    require(
                        q <= mot,
                        "np-iota-minors-miss-before position after the motive",
                    )
                }
                "np-iota-minors-miss-index" => {
                    let m = n("m");
                    shape(*head == ExprNode::Bvar { index: m })?;
                    require(
                        mot < q,
                        "np-iota-minors-miss-index position before the motive",
                    )?;
                    require(
                        m != n("n") + (q - 1 - mot),
                        "np-iota-minors-miss-index at the motive",
                    )
                }
                _ => require(
                    !matches!(head, ExprNode::Bvar { .. }),
                    "np-iota-minors-other head is a variable",
                ),
            }
        }
        "np-iota-partsof" => {
            let (r, i) = (n("r"), n("i"));
            np(w.rule_e(r, i))?;
            np(w.rec_e(r))?;
            np(w.hdr())?;
            let (pre, doms, n_idx, nf) = (n("pre"), n("doms"), n("n_idx"), n("nf"));
            np(NpFact::NpIotaFrame(b, f, r, pre, doms, n("body"), n("u")))?;
            fact(Fact::Spine(n("body"), n("bh"), n("bargs")))?;
            let k = n("k");
            shape(*expr(n("bh"))? == ExprNode::Bvar { index: k })?;
            let mot = (rp() + n_idx)
                .checked_sub(k)
                .ok_or_else(|| Error(format!("{rule} motive below the prefix")))?;
            np(NpFact::NpMinors(b, f, r, mot, len(pre)?, n("acc")))?;
            fact(Fact::Get(n("acc"), i, n("qv")))?;
            let q = n("q");
            shape(*expr(n("qv"))? == ExprNode::Bvar { index: q })?;
            fact(Fact::Get(pre, q, n("d")))?;
            np(NpFact::NpStrip(n("d"), nf, n("fd0"), n("inner")))?;
            fact(Fact::Get(doms, n_idx, n("mdom")))?;
            fact(Fact::Spine(n("mdom"), n("mh"), n("margs")))?;
            shape(matches!(*expr(n("mh"))?, ExprNode::Const { levels, .. } if levels == n("us")))?;
            let lift = rp()
                .checked_sub(q)
                .ok_or_else(|| Error(format!("{rule} minor past the prefix")))?;
            shape(stores.expression_arrays.get(n("ea"))?.node == vlean_cert::ArrayNode::Nil)?;
            np(NpFact::NpMap(
                3,
                lift,
                0,
                0,
                n("ea"),
                n("la"),
                n("fd0"),
                n("fd"),
            ))?;
            np(NpFact::NpPiAll(n("inner"), n("n2"), n("ds2"), n("ib")))?;
            fact(Fact::Spine(n("ib"), n("ih"), n("iargs")))?;
            np(NpFact::NpTake(n("iargs"), n_idx, n("it")))?;
            np(NpFact::NpMap(
                5,
                n("n2"),
                lift,
                nf,
                n("ea"),
                n("la"),
                n("it"),
                n("idx"),
            ))?;
            truncated(n("m"), len(n("margs"))?, n_idx)?;
            np(NpFact::NpTake(n("margs"), n("m"), n("pk")))?;
            np(NpFact::NpMap(
                4,
                n_idx,
                0,
                0,
                n("ea"),
                n("la"),
                n("pk"),
                n("params"),
            ))
        }
        "np-iota-partsat-plain" | "np-iota-partsat-nested" => {
            let (r, i) = (n("r"), n("i"));
            np(w.rule_e(r, i))?;
            np(w.rec_e(r))?;
            np(w.hdr())?;
            let (cnp, ct, inst, fd, concl, idx) =
                (n("cnp"), n("ct"), n("inst"), n("fd"), n("concl"), n("idx"));
            np(NpFact::NpFCtor(
                b,
                f,
                n("ctor"),
                n("arity"),
                n("ctype"),
                cnp,
                n("cnf"),
            ))?;
            let (lvls, params) = if rule == "np-iota-partsat-nested" {
                let (lvls, pins) = (n("lvls"), n("pins"));
                np(NpFact::NpFire(b, f, r, 1, lvls, pins))?;
                // The level list covers the declaration's universe parameters (`Level.subst` keeps a parameter
                // past the list as `param (num j)`, which the raw type's instantiation cannot express).
                require(
                    stores.level_arrays.get(lvls)?.len >= n("arity"),
                    "np-iota-partsat-nested: fewer levels than the declaration's universe parameters",
                )?;
                (lvls, pins)
            } else {
                let (lv, ps) = (n("lv"), n("ps"));
                np(NpFact::NpFire(b, f, r, 0, 0, 0))?;
                fact(Fact::LevelParams(lv, n("h_large")))?;
                shape(stores.level_arrays.get(lv)?.len == n("arity"))?;
                np(NpFact::NpBvarSeq(ps, rp()))?;
                require(
                    cnp <= rp(),
                    "np-iota-partsat-plain more parameters than the prefix",
                )?;
                (lv, ps)
            };
            np(NpFact::NpLInst(n("ctype"), lvls, ct))?;
            np(NpFact::NpStrip(ct, cnp, n("cpre"), n("cbody")))?;
            fact(Fact::ArrayReverse(params, n("rev")))?;
            np(NpFact::NpInstLift(n("cbody"), n("rev"), 0, inst))?;
            np(NpFact::NpStrip(inst, n("nf"), fd, concl))?;
            fact(Fact::Spine(concl, n("ch"), n("cargs")))?;
            np(NpFact::NpDropL(n("cargs"), cnp, idx))?;
            require(len(params)? == cnp, &format!("{rule} parameter count"))?;
            require(len(idx)? == n("n_idx"), &format!("{rule} index count"))
        }
        "np-iota-lvleql-nil" | "np-iota-annl-nil" => {
            let j = n("j");
            shape(len(n("as"))? == j && len(n("bs"))? == j)
        }
        "np-iota-lvleql-cons" | "np-iota-annl-cons" => {
            let (as_, bs, j) = (n("as"), n("bs"), n("j"));
            let next = j + 1;
            if rule == "np-iota-lvleql-cons" {
                np(NpFact::NpLvlEqL(b, f, as_, bs, next))?;
            } else {
                np(NpFact::NpAnnL(b, f, as_, bs, next))?;
            }
            fact(Fact::Get(as_, j, n("a")))?;
            fact(Fact::Get(bs, j, n("b")))?;
            if rule == "np-iota-lvleql-cons" {
                np(NpFact::NpLvlEq(n("a"), n("b")))
            } else {
                np(NpFact::NpAnnEq(b, f, n("h"), n("a"), n("b")))
            }
        }
        "np-iota-ann-levels" => np(NpFact::NpLvlEq(n("s"), n("c"))),
        "np-iota-ann-unary" | "np-iota-ann-binary" => {
            let binary = rule == "np-iota-ann-binary";
            let applied = if binary {
                let f1 = n("f1");
                shape(
                    *expr(n("c"))?
                        == ExprNode::App {
                            function: f1,
                            argument: n("x"),
                        },
                )?;
                f1
            } else {
                n("c")
            };
            shape(
                *expr(applied)?
                    == ExprNode::App {
                        function: n("hd"),
                        argument: n("a"),
                    },
            )?;
            let ExprNode::Const { slot, levels } = *expr(n("hd"))? else {
                return shape(false);
            };
            shape(stores.level_arrays.get(levels)?.len == 1)?;
            np(NpFact::NpAnnRole(b, f, slot, if binary { 2 } else { 1 }))?;
            np(NpFact::NpAnnEq(b, f, n("h2"), n("s"), n("a")))?;
            require(
                n("h2") < n("h"),
                &format!("{rule} height does not decrease"),
            )
        }
        "np-iota-rule-levels" | "np-iota-rule-ann" => {
            let (r, i) = (n("r"), n("i"));
            let (fd, idx, us, params, fd2) = (n("fd"), n("idx"), n("us"), n("params"), n("fd2"));
            np(w.rule_e(r, i))?;
            np(NpFact::NpPartsOf(b, f, r, i, fd, idx, us, params))?;
            np(NpFact::NpFCtor(
                b,
                f,
                n("ctor"),
                n("arity"),
                n("ctype"),
                n("cnp"),
                n("cnf"),
            ))?;
            np(NpFact::NpPartsAt(b, f, r, i, fd2, idx, us, params))?;
            if rule == "np-iota-rule-levels" {
                return np(NpFact::NpLvlEqL(b, f, fd, fd2, 0));
            }
            np(w.rec_e(r))?;
            np(w.hdr())?;
            np(NpFact::NpFire(b, f, r, 0, 0, 0))?;
            let (rd, lv, ct, pd) = (n("rd"), n("lv"), n("ct"), n("pd"));
            np(NpFact::NpStrip(n("ty"), n("cnp"), rd, n("rr")))?;
            fact(Fact::LevelParams(lv, n("h_large")))?;
            shape(stores.level_arrays.get(lv)?.len == n("arity"))?;
            np(NpFact::NpLInst(n("ctype"), lv, ct))?;
            np(NpFact::NpStrip(ct, n("cnp"), pd, n("pp")))?;
            np(NpFact::NpAnnL(b, f, rd, pd, 0))?;
            np(NpFact::NpAnnL(b, f, fd, fd2, 0))
        }
        "np-iota-iotaall-nil" => Ok(()),
        "np-iota-iotaall-step" => {
            let (r, i) = (n("r"), n("i"));
            np(NpFact::NpIotaAll(b, f, r, i))?;
            np(NpFact::NpIota(b, f, r, i))
        }
        "np-iota-iotaall-next" => {
            let (r, i) = (n("r"), n("i"));
            np(w.rec_e(r))?;
            np(NpFact::NpIotaAll(b, f, r, i))?;
            require(
                i == n("n_rules"),
                "np-iota-iotaall-next before the last rule",
            )
        }
        _ => Err(Error(format!("unsupported iota rule {rule}"))),
    }
}
