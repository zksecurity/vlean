//! Replay of the `generator` rules of the nested public certificate (`docs/nested-public/generator.md`):
//! con-leche's recursor generator (`Kernel/Inductives/GenRec.lean`) and the generator input
//! `pubGenWithData` of the relaxed certificate.

use vlean_cert::{ArrayNode, ExprNode, Id, LevelNode, RuleInstance};

use super::NpFact;
use crate::structural::{Fact, Structural};
use crate::{natural, number, require, Error, Result, Stores};

/// The fact a `generator` row concludes.
pub(super) fn conclusion(row: &RuleInstance) -> Option<NpFact> {
    let n = |name| number(&row.fields, name);
    let (b, f) = (n("block"), n("first"));
    Some(match row.rule.as_str() {
        "np-generator-scan-nil" => NpFact::NpMinorScan(b, f, n("c"), n("ctor"), 0, 0, 0),
        "np-generator-scan-hit" => {
            NpFact::NpMinorScan(b, f, n("c"), n("ctor"), n("s") + 1, n("hits") + 1, n("s"))
        }
        "np-generator-scan-miss-cls"
        | "np-generator-scan-miss-ctor"
        | "np-generator-scan-motive" => {
            NpFact::NpMinorScan(b, f, n("c"), n("ctor"), n("s") + 1, n("hits"), n("at"))
        }
        "np-generator-minorslot" => NpFact::NpMinorSlot(b, f, n("c"), n("ctor"), n("s")),
        "np-generator-ihscan-nil" => NpFact::NpIhScan(b, f, n("s"), n("i"), n("n_ihs"), 0, 0),
        "np-generator-ihscan-hit" => {
            NpFact::NpIhScan(b, f, n("s"), n("i"), n("l"), n("hits") + 1, n("cls"))
        }
        "np-generator-ihscan-miss" => {
            NpFact::NpIhScan(b, f, n("s"), n("i"), n("l"), n("hits"), n("t"))
        }
        "np-generator-fields-nil" | "np-generator-fields-ord" | "np-generator-fields-rec" => {
            NpFact::NpFieldsOf(b, f, n("c"), n("j"), n("s"), n("fvs"), n("i"))
        }
        "np-generator-formerty-member" | "np-generator-formerty-outside" => {
            NpFact::NpFormerTy(b, f, n("c"))
        }
        "np-generator-ctor-member" | "np-generator-ctor-outside" => {
            NpFact::NpCtorGen(b, f, n("c"), n("j"))
        }
        "np-generator-ctorgenall-nil" => NpFact::NpCtorGenAll(b, f, n("c"), n("n_ctors")),
        "np-generator-ctorgenall-cons" => NpFact::NpCtorGenAll(b, f, n("c"), n("j")),
        "np-generator-major" => NpFact::NpMajorAt(b, f, n("c"), n("d"), n("ifs"), n("maj")),
        "np-generator-motivety" => NpFact::NpMotiveTy(b, f, n("c"), n("d"), n("out")),
        "np-generator-ihparts" => {
            NpFact::NpIhParts(b, f, n("t"), n("tele"), n("w"), n("d"), n("xs"), n("idx"))
        }
        "np-generator-minorty" => NpFact::NpMinorTy(b, f, n("c"), n("j"), n("d"), n("out")),
        "np-generator-minorihs-nil" => {
            NpFact::NpMinorIhs(b, f, n("c"), n("j"), n("d"), n("fvs"), n("ws"), 0, n("acc"))
        }
        "np-generator-minorihs-ord" | "np-generator-minorihs-rec" => NpFact::NpMinorIhs(
            b,
            f,
            n("c"),
            n("j"),
            n("d"),
            n("fvs"),
            n("ws"),
            n("i") + 1,
            n(if row.rule.ends_with("-rec") {
                "acc2"
            } else {
                "acc"
            }),
        ),
        "np-generator-pre-motive" | "np-generator-pre-minor" => NpFact::NpPreOk(b, f, n("s")),
        "np-generator-prefind-hit" => NpFact::NpPreFind(b, f, n("c"), n("ctor"), n("j"), n("j")),
        "np-generator-prefind-miss" => NpFact::NpPreFind(b, f, n("c"), n("ctor"), n("j"), n("x")),
        "np-generator-preall-nil" => NpFact::NpPreAll(b, f, 0),
        "np-generator-preall-step" => NpFact::NpPreAll(b, f, n("i") + 1),
        "np-generator-rectype" => NpFact::NpGenRecTy(b, f, n("c"), n("out")),
        "np-generator-recofscan-nil" => NpFact::NpRecOfScan(b, f, n("t"), 0),
        "np-generator-recofscan-miss" => NpFact::NpRecOfScan(b, f, n("t"), n("r") + 1),
        "np-generator-recof" => NpFact::NpRecOf(b, f, n("t"), n("slot")),
        "np-generator-rule" => NpFact::NpGenRule(b, f, n("c"), n("j"), n("rlvls"), n("out")),
        "np-generator-ruleihs-nil" => NpFact::NpRuleIhs(
            b,
            f,
            n("c"),
            n("j"),
            n("rlvls"),
            n("fvs"),
            n("ws"),
            n("pvars"),
            0,
            n("acc"),
        ),
        "np-generator-ruleihs-ord" | "np-generator-ruleihs-rec" => NpFact::NpRuleIhs(
            b,
            f,
            n("c"),
            n("j"),
            n("rlvls"),
            n("fvs"),
            n("ws"),
            n("pvars"),
            n("i") + 1,
            n(if row.rule.ends_with("-rec") {
                "acc2"
            } else {
                "acc"
            }),
        ),
        "np-generator-genstep-nil" => NpFact::NpGenStep(b, f, n("hdr_n_cls")),
        "np-generator-genstep-step" => NpFact::NpGenStep(b, f, n("c")),
        "np-generator-gen" => NpFact::NpGen(b, f),
        _ => return None,
    })
}

/// Check an unranked `generator` row: the case of the con-leche function that the rule names.
pub(super) fn validate(s: &Structural, row: &RuleInstance, stores: &Stores<'_>) -> Result<()> {
    let rule = row.rule.as_str();
    match rule {
        "np-generator-scan-nil" => Ok(()),
        "np-generator-ihscan-nil" => {
            let n = |name| number(&row.fields, name);
            slot_entry(s, row, "", [n("s"), 0, n("cls"), n("sctor")]).map(drop)
        }
        _ if rule.starts_with("np-generator-scan-") => scan(s, row),
        "np-generator-minorslot" => {
            let n = |name| number(&row.fields, name);
            let h = hdr(s, row)?;
            s.np(NpFact::NpMinorScan(
                n("block"),
                n("first"),
                n("c"),
                n("ctor"),
                h[N_SLOTS],
                1,
                n("s"),
            ))
        }
        "np-generator-ihscan-hit" | "np-generator-ihscan-miss" => ihscan(s, row),
        "np-generator-fields-nil" => {
            let n = |name| number(&row.fields, name);
            require(
                stores.expression_arrays.get(n("fvs"))?.len <= n("i"),
                "np-generator-fields-nil before the end of the fields",
            )?;
            s.np(NpFact::NpGenCtor(
                n("block"),
                n("first"),
                n("c"),
                n("j"),
                n("gslot"),
                n("n_f"),
                n("gty_d"),
                n("gty_n"),
                n("gs"),
            ))?;
            require(
                n("n_f") <= n("i"),
                "np-generator-fields-nil before the constructor's last field",
            )
        }
        "np-generator-fields-ord" | "np-generator-fields-rec" => fields_of(s, row, stores),
        "np-generator-formerty-member" | "np-generator-formerty-outside" => {
            formerty(s, row, stores)
        }
        "np-generator-ctor-member" | "np-generator-ctor-outside" => ctor(s, row, stores),
        "np-generator-ctorgenall-nil" => cls_entry(
            s,
            row,
            number(&row.fields, "c"),
            number(&row.fields, "member"),
        )
        .map(drop),
        "np-generator-ctorgenall-cons" => {
            let n = |name| number(&row.fields, name);
            let (b, f, cls, j) = (n("block"), n("first"), n("c"), n("j"));
            s.np(NpFact::NpCtorGen(b, f, cls, j))?;
            s.np(NpFact::NpCtorGenAll(b, f, cls, natural(j + 1)?))
        }
        "np-generator-major" => major(s, row, stores),
        "np-generator-motivety" => motivety(s, row, stores),
        "np-generator-ihparts" => ihparts(s, row),
        "np-generator-minorty" => minorty(s, row, stores),
        "np-generator-minorihs-nil" => require(
            stores
                .expression_arrays
                .get(number(&row.fields, "acc"))?
                .node
                == ArrayNode::Nil,
            "np-generator-minorihs-nil: the IH list is not empty",
        ),
        "np-generator-minorihs-ord" | "np-generator-minorihs-rec" => minorihs(s, row, stores),
        "np-generator-pre-motive" | "np-generator-pre-minor" => pre(s, row, stores),
        "np-generator-prefind-hit" | "np-generator-prefind-miss" => prefind(s, row),
        "np-generator-preall-nil" => Ok(()),
        "np-generator-preall-step" => {
            let n = |name| number(&row.fields, name);
            let (b, f, i) = (n("block"), n("first"), n("i"));
            s.np(NpFact::NpPreAll(b, f, i))?;
            s.np(NpFact::NpPreOk(b, f, i))
        }
        "np-generator-rectype" => rectype(s, row, stores),
        "np-generator-recofscan-nil" => Ok(()),
        "np-generator-recofscan-miss" | "np-generator-recof" => recof(s, row),
        "np-generator-rule" => gen_rule(s, row, stores),
        "np-generator-ruleihs-nil" => require(
            stores
                .expression_arrays
                .get(number(&row.fields, "acc"))?
                .node
                == ArrayNode::Nil,
            "np-generator-ruleihs-nil: the IH list is not empty",
        ),
        "np-generator-ruleihs-ord" | "np-generator-ruleihs-rec" => ruleihs(s, row, stores),
        "np-generator-genstep-nil" => hdr(s, row).map(drop),
        "np-generator-genstep-step" => {
            let n = |name| number(&row.fields, name);
            let (b, f, cls) = (n("block"), n("first"), n("c"));
            s.np(NpFact::NpGenStep(b, f, natural(cls + 1)?))?;
            s.np(NpFact::NpCtorGenAll(b, f, cls, 0))?;
            s.np(NpFact::NpFormerTy(b, f, cls))
        }
        "np-generator-gen" => {
            let n = |name| number(&row.fields, name);
            let (b, f) = (n("block"), n("first"));
            let h = hdr(s, row)?;
            s.np(NpFact::NpClasses(b, f))?;
            s.np(NpFact::NpGenStep(b, f, 0))?;
            let (pre, _) = gen_hdr(s, row, stores, "")?;
            let [params, ..] = hdr_a(s, row)?;
            let (pmap, sb) = (n("pmap"), n("sb"));
            s.np(NpFact::NpMap(
                9,
                0,
                0,
                0,
                n("enil"),
                n("lnil"),
                params,
                pmap,
            ))?;
            s.np(NpFact::NpDropL(pre, h[N_P], sb))?;
            require(
                stores.expression_arrays.get(sb)?.len == h[N_SLOTS],
                "np-generator-gen: the slot binders are not one per slot",
            )?;
            s.premise(Fact::Concat(pmap, sb, pre))?;
            s.np(NpFact::NpPreAll(b, f, h[N_SLOTS]))
        }
        _ => Err(Error(format!("unsupported generator rule {rule}"))),
    }
}

/// Positions in the header returned by [`hdr`].
const N_P: usize = 2;
const K: usize = 4;
const N_SLOTS: usize = 7;

/// The header fields of a row (`hdr_*`), in `NpHdr` order, read as the premise `NpHdr(K, …)`.
fn hdr(s: &Structural, row: &RuleInstance) -> Result<[u64; 16]> {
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
    let n = |name| number(&row.fields, name);
    s.np(NpFact::NpHdr(
        n("block"),
        n("first"),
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

/// The slot entry `NpSlot(K, s, motive, …, cls, ctor, nIhs)` with its other fields read from the
/// row's fields `{p}ind`, `{p}lvls`, `{p}ds`, `{p}n_ihs`; returns `nIhs`.
fn slot_entry(
    s: &Structural,
    row: &RuleInstance,
    p: &str,
    [slot, motive, cls, ctor]: [u64; 4],
) -> Result<u64> {
    let n = |name: &str| number(&row.fields, &format!("{p}{name}"));
    let fact = NpFact::NpSlot(
        number(&row.fields, "block"),
        number(&row.fields, "first"),
        slot,
        motive,
        n("ind"),
        n("lvls"),
        n("ds"),
        cls,
        ctor,
        n("n_ihs"),
    );
    s.np(fact)?;
    Ok(n("n_ihs"))
}

/// `classMinorSlot`'s `filterMap` (`GenRec.lean:221–224`) at slot `s`.
fn scan(s: &Structural, row: &RuleInstance) -> Result<()> {
    let n = |name| number(&row.fields, name);
    let (b, f, cls, ctor, slot) = (n("block"), n("first"), n("c"), n("ctor"), n("s"));
    s.np(NpFact::NpMinorScan(
        b,
        f,
        cls,
        ctor,
        slot,
        n("hits"),
        n("at"),
    ))?;
    match row.rule.as_str() {
        "np-generator-scan-hit" => slot_entry(s, row, "", [slot, 0, cls, ctor]).map(drop),
        "np-generator-scan-miss-cls" => {
            slot_entry(s, row, "", [slot, 0, n("cls"), n("sctor")])?;
            require(n("cls") != cls, "np-generator-scan-miss-cls at the class")
        }
        "np-generator-scan-miss-ctor" => {
            slot_entry(s, row, "", [slot, 0, cls, n("sctor")])?;
            require(
                n("sctor") != ctor,
                "np-generator-scan-miss-ctor at the constructor",
            )
        }
        _ => slot_entry(s, row, "", [slot, 1, n("cls"), n("sctor")]).map(drop),
    }
}

/// `classFieldsOf`'s `ihs.filter (·.1 == i)` (`GenRec.lean:243`) at `a :: l = ihs.drop l`.
fn ihscan(s: &Structural, row: &RuleInstance) -> Result<()> {
    let n = |name| number(&row.fields, name);
    let (b, f, slot, i, l) = (n("block"), n("first"), n("s"), n("i"), n("l"));
    s.np(NpFact::NpIh(b, f, slot, l, n("field"), n("cls")))?;
    s.np(NpFact::NpIhScan(
        b,
        f,
        slot,
        i,
        natural(l + 1)?,
        n("hits"),
        n("t"),
    ))?;
    if row.rule == "np-generator-ihscan-hit" {
        require(n("field") == i, "np-generator-ihscan-hit at another field")
    } else {
        require(n("field") != i, "np-generator-ihscan-miss at the field")
    }
}

/// `classFieldsOf` (`GenRec.lean:241–250`) at field `i`: `w = f.fvarTypeD` for the opened `f`, the
/// `match w.nestOcc p.memberNames 0 0, ihs.filter (·.1 == i)` case the rule names.
fn fields_of(s: &Structural, row: &RuleInstance, stores: &Stores<'_>) -> Result<()> {
    let n = |name| number(&row.fields, name);
    let (b, f, cls, j, slot, fvs, i) = (
        n("block"),
        n("first"),
        n("c"),
        n("j"),
        n("s"),
        n("fvs"),
        n("i"),
    );
    s.premise(Fact::Get(fvs, i, n("f")))?;
    let w = n("w");
    require(
        stores.expressions.get(n("f"))?.node
            == ExprNode::Fvar {
                level: n("fidx"),
                ty: w,
            },
        "np-generator-fields: the field is not an opened variable of type w",
    )?;
    if row.rule == "np-generator-fields-ord" {
        s.np(NpFact::NpOcc(w, b, 0, 0, 0))?;
        s.np(NpFact::NpIhScan(b, f, slot, i, 0, 0, 0))?;
        s.np(NpFact::NpKind(b, f, cls, j, i, 0, n("kt"), n("ktele")))?;
    } else {
        let (t, tele) = (n("t"), n("tele"));
        s.np(NpFact::NpOcc(w, b, 0, 0, 1))?;
        s.np(NpFact::NpIhScan(b, f, slot, i, 0, 1, t))?;
        s.np(NpFact::NpPiAll(w, tele, n("pds"), n("pres")))?;
        s.np(NpFact::NpKind(b, f, cls, j, i, 1, t, tele))?;
    }
    s.np(NpFact::NpFieldsOf(b, f, cls, j, slot, fvs, natural(i + 1)?))
}

/// The class entry `NpCls(K, c, …, member, …)` read from the row's class fields; returns
/// `[ind, lvls, ds, nPc, nIdx, nCtors, formerTy]`.
fn cls_entry(s: &Structural, row: &RuleInstance, cls: u64, member: u64) -> Result<[u64; 7]> {
    let n = |name| number(&row.fields, name);
    let f = ["ind", "lvls", "ds", "n_pc", "n_idx", "n_ctors", "former_ty"].map(n);
    let [ind, lvls, ds, n_pc, n_idx, n_ctors, former_ty] = f;
    s.np(NpFact::NpCls(
        n("block"),
        n("first"),
        cls,
        ind,
        lvls,
        ds,
        n_pc,
        n_idx,
        member,
        n_ctors,
        former_ty,
    ))?;
    Ok(f)
}

/// The class's `member` (`t + 1` for a member rule, else 0).
fn member(row: &RuleInstance) -> Result<u64> {
    if row.rule.ends_with("-member") {
        natural(number(&row.fields, "t") + 1)
    } else {
        Ok(0)
    }
}

/// `pubFormerTy` (`NestedPublicGenerator.lean:57–61`).
fn formerty(s: &Structural, row: &RuleInstance, stores: &Stores<'_>) -> Result<()> {
    let n = |name| number(&row.fields, name);
    let (b, f) = (n("block"), n("first"));
    let [ind, lvls, _, _, _, _, former_ty] =
        cls_entry(s, row, number(&row.fields, "c"), member(row)?)?;
    if row.rule == "np-generator-formerty-member" {
        s.np(NpFact::NpMem(
            b,
            f,
            n("t"),
            n("mslot"),
            n("m_n_idx"),
            n("m_n_ctors"),
            n("mtype"),
            former_ty,
        ))
    } else {
        let vtype = n("vtype");
        s.np(NpFact::NpViewInd(
            b,
            f,
            0,
            ind,
            n("arity"),
            vtype,
            n("nparams"),
            n("v_n_idx"),
            n("all"),
            n("ctors"),
        ))?;
        s.np(NpFact::NpPiAll(vtype, n("pn"), n("pds"), n("pres")))?;
        require(
            matches!(
                stores.expressions.get(n("pres"))?.node,
                ExprNode::Sort { .. }
            ),
            "np-generator-formerty-outside: the former is definition-headed",
        )?;
        // The level list covers the declaration's universe parameters (`Level.subst` keeps a parameter
        // past the list as `param (num j)`, which the raw type's instantiation cannot express).
        require(
            stores.level_arrays.get(lvls)?.len >= n("arity"),
            "np-generator-formerty-outside: fewer levels than the declaration's universe parameters",
        )?;
        s.np(NpFact::NpLInst(vtype, lvls, former_ty))
    }
}

/// `pubCtorWith` (`NestedPublicWalkedGenerator.lean:23–30`).
fn ctor(s: &Structural, row: &RuleInstance, stores: &Stores<'_>) -> Result<()> {
    let n = |name| number(&row.fields, name);
    let (b, f, cls, j) = (n("block"), n("first"), n("c"), n("j"));
    let [_, lvls, ds, _, _, _, _] = cls_entry(s, row, number(&row.fields, "c"), member(row)?)?;
    let (slot, n_f, ty_d, ty_n, ms) = (n("slot"), n("n_f"), n("ty_d"), n("ty_n"), n("s"));
    s.np(NpFact::NpGenCtor(b, f, cls, j, slot, n_f, ty_d, ty_n, ms))?;
    let at = if row.rule == "np-generator-ctor-member" {
        s.np(NpFact::NpCtorE(
            b,
            f,
            n("t"),
            j,
            slot,
            n_f,
            n("ce_type"),
            n("ce_type_r"),
        ))?;
        n("ce_type_r")
    } else {
        let vtype = n("vtype");
        s.np(NpFact::NpViewCtor(
            b,
            f,
            0,
            slot,
            n("arity"),
            vtype,
            n("v_np"),
            n("v_nf"),
            n("parent"),
        ))?;
        // The level list covers the declaration's universe parameters (`Level.subst` keeps a parameter
        // past the list as `param (num j)`, which the raw type's instantiation cannot express).
        require(
            stores.level_arrays.get(lvls)?.len >= n("arity"),
            "np-generator-ctor-outside: fewer levels than the declaration's universe parameters",
        )?;
        s.np(NpFact::NpLInst(vtype, lvls, n("at")))?;
        n("at")
    };
    s.np(NpFact::NpInstPis(ds, at, ty_d))?;
    s.np(NpFact::NpMinorSlot(b, f, cls, slot, ms))?;
    let h = hdr(s, row)?;
    s.np(NpFact::NpOpen(
        ty_n,
        n_f,
        natural(h[N_P] + h[K])?,
        n("fvs"),
        n("body"),
    ))?;
    s.np(NpFact::NpFieldsOf(b, f, cls, j, ms, n("fvs"), 0))
}

/// The header arrays `NpHdrA(K, …)` read from the row's `hdra_*` fields.
fn hdr_a(s: &Structural, row: &RuleInstance) -> Result<[u64; 12]> {
    let h = [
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
    let n = |name| number(&row.fields, name);
    let [params, holes, t_holes, phs, chs, id_lv, sh_lv, rec_lv, elim, names, recs, member_apps] =
        h;
    s.np(NpFact::NpHdrA(
        n("block"),
        n("first"),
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
    Ok(h)
}

/// Position of `elim` in [`hdr_a`].
const ELIM: usize = 8;

/// The node of expression `e`.
fn node<'s>(stores: &'s Stores<'_>, e: Id) -> Result<&'s ExprNode> {
    Ok(&stores.expressions.get(e)?.node)
}

/// `a = snoc(p, e)`.
fn snoc(stores: &Stores<'_>, a: Id, p: Id, e: Id, what: &str) -> Result<()> {
    require(
        stores.expression_arrays.get(a)?.node
            == ArrayNode::Snoc {
                prefix: p,
                entry: e,
            },
        &format!("np-generator: {what} is not the extended list"),
    )
}

/// `v = .fvar idx (.sort .zero)` (`ClassGen.slotVar`, `GenRec.lean:113`), by records.
fn slot_var(stores: &Stores<'_>, v: Id, idx: u64, sz: Id, z: Id) -> Result<()> {
    require(
        *node(stores, v)? == ExprNode::Fvar { level: idx, ty: sz }
            && *node(stores, sz)? == ExprNode::Sort { level: z }
            && stores.levels.get(z)?.node == LevelNode::Zero,
        "np-generator: not the prefix variable of the slot",
    )
}

/// `g.motVar cls` (`GenRec.lean:116–117`, `ClassRead.lean:70–73`): `NpMotPos(K, nSlots, {p}mp)`,
/// `Get({p}mp, cls) = bvar({p}s)`, and the variable `{p}mv` of slot `{p}s`.
fn mot_var(
    s: &Structural,
    row: &RuleInstance,
    stores: &Stores<'_>,
    p: &str,
    cls: u64,
    h: &[u64; 16],
) -> Result<Id> {
    let n = |name: &str| number(&row.fields, &format!("{p}{name}"));
    let (b, f) = (number(&row.fields, "block"), number(&row.fields, "first"));
    s.np(NpFact::NpMotPos(b, f, h[N_SLOTS], n("mp")))?;
    s.premise(Fact::Get(n("mp"), cls, n("me")))?;
    require(
        *node(stores, n("me"))? == ExprNode::Bvar { index: n("s") },
        "np-generator: the motive position is not `bvar s`",
    )?;
    slot_var(stores, n("mv"), natural(h[N_P] + n("s"))?, n("sz"), n("z"))?;
    Ok(n("mv"))
}

/// `ClassGen.major g c d` (`GenRec.lean:120–124`).
fn major(s: &Structural, row: &RuleInstance, stores: &Stores<'_>) -> Result<()> {
    let n = |name| number(&row.fields, name);
    let [ind, lvls, ds, _, n_idx, _, former_ty] =
        cls_entry(s, row, number(&row.fields, "c"), n("member"))?;
    s.np(NpFact::NpInstPis(ds, former_ty, n("ty")))?;
    s.np(NpFact::NpOpen(n("ty"), n_idx, n("d"), n("ifs"), n("body")))?;
    s.premise(Fact::Concat(ds, n("ifs"), n("args")))?;
    require(
        *node(stores, n("head"))?
            == ExprNode::Const {
                slot: ind,
                levels: lvls,
            },
        "np-generator-major: the head is not the class's constant",
    )?;
    s.premise(Fact::Apps(n("head"), n("args"), n("maj")))
}

/// `ClassGen.motiveTy g c d` (`GenRec.lean:127–129`).
fn motivety(s: &Structural, row: &RuleInstance, stores: &Stores<'_>) -> Result<()> {
    let n = |name| number(&row.fields, name);
    let (b, f, d) = (n("block"), n("first"), n("d"));
    let elim = hdr_a(s, row)?[ELIM];
    s.np(NpFact::NpMajorAt(b, f, n("c"), d, n("ifs"), n("maj")))?;
    s.np(NpFact::NpMap(
        9,
        0,
        0,
        0,
        n("enil"),
        n("lnil"),
        n("ifs"),
        n("doms"),
    ))?;
    require(
        *node(stores, n("body"))?
            == ExprNode::Pi {
                domain: n("maj"),
                body: n("srt"),
            }
            && *node(stores, n("srt"))? == ExprNode::Sort { level: elim },
        "np-generator-motivety: the body is not `∀ major, Sort elim`",
    )?;
    s.np(NpFact::NpCloseT(n("doms"), 0, d, n("body"), n("out")))
}

/// `ClassGen.ihParts g t tele w d` (`GenRec.lean:134–137`).
fn ihparts(s: &Structural, row: &RuleInstance) -> Result<()> {
    let n = |name| number(&row.fields, name);
    s.np(NpFact::NpOpen(
        n("w"),
        n("tele"),
        n("d"),
        n("xs"),
        n("leaf"),
    ))?;
    s.premise(Fact::Spine(n("leaf"), n("head"), n("args")))?;
    let [_, _, _, n_pc, _, _, _] = cls_entry(s, row, n("t"), n("member"))?;
    s.np(NpFact::NpDropL(n("args"), n_pc, n("idx")))
}

/// The generator entry `NpGenCtor(K, c, j, …)` read from the row's fields; returns
/// `[slot, nF, tyD, tyN, s]`.
fn gen_ctor(s: &Structural, row: &RuleInstance) -> Result<[u64; 5]> {
    let n = |name| number(&row.fields, name);
    let g = ["slot", "n_f", "ty_d", "ty_n", "s"].map(n);
    let [slot, n_f, ty_d, ty_n, ms] = g;
    s.np(NpFact::NpGenCtor(
        n("block"),
        n("first"),
        n("c"),
        n("j"),
        slot,
        n_f,
        ty_d,
        ty_n,
        ms,
    ))?;
    Ok(g)
}

/// `ClassGen.minorTy g c x d` (`GenRec.lean:143–159`).
fn minorty(s: &Structural, row: &RuleInstance, stores: &Stores<'_>) -> Result<()> {
    let n = |name| number(&row.fields, name);
    let (b, f, cls, j, d) = (n("block"), n("first"), n("c"), n("j"), n("d"));
    let [_, lvls, ds, n_pc, _, _, _] = cls_entry(s, row, number(&row.fields, "c"), n("member"))?;
    let [slot, n_f, ty_d, ty_n, _] = gen_ctor(s, row)?;
    let (fvs, ws, acc) = (n("fvs"), n("ws"), n("acc"));
    s.np(NpFact::NpOpen(ty_d, n_f, d, fvs, n("res")))?;
    s.np(NpFact::NpPiDomsWith(fvs, ty_n, ws, n("rest")))?;
    s.np(NpFact::NpMinorIhs(b, f, cls, j, d, fvs, ws, n_f, acc))?;
    s.premise(Fact::Spine(n("res"), n("rh"), n("rargs")))?;
    s.np(NpFact::NpDropL(n("rargs"), n_pc, n("ridx")))?;
    s.premise(Fact::Concat(ds, fvs, n("cargs")))?;
    require(
        *node(stores, n("chead"))? == ExprNode::Const { slot, levels: lvls },
        "np-generator-minorty: the conclusion's head is not the constructor",
    )?;
    s.premise(Fact::Apps(n("chead"), n("cargs"), n("capp")))?;
    snoc(
        stores,
        n("margs"),
        n("ridx"),
        n("capp"),
        "the motive's arguments",
    )?;
    let h = hdr(s, row)?;
    let mv = mot_var(s, row, stores, "m", cls, &h)?;
    s.premise(Fact::Apps(mv, n("margs"), n("concl")))?;
    s.np(NpFact::NpMap(
        9,
        0,
        0,
        0,
        n("enil"),
        n("lnil"),
        fvs,
        n("fdoms"),
    ))?;
    s.premise(Fact::Concat(n("fdoms"), acc, n("doms")))?;
    s.np(NpFact::NpCloseT(n("doms"), 0, d, n("concl"), n("out")))
}

/// `minorTy`'s IHs (`GenRec.lean:147–156`) at field `i`.
fn minorihs(s: &Structural, row: &RuleInstance, stores: &Stores<'_>) -> Result<()> {
    let n = |name| number(&row.fields, name);
    let (b, f, cls, j, d, i) = (n("block"), n("first"), n("c"), n("j"), n("d"), n("i"));
    let (fvs, ws, acc) = (n("fvs"), n("ws"), n("acc"));
    s.np(NpFact::NpMinorIhs(b, f, cls, j, d, fvs, ws, i, acc))?;
    if row.rule == "np-generator-minorihs-ord" {
        return s.np(NpFact::NpKind(b, f, cls, j, i, 0, n("kt"), n("ktele")));
    }
    let (t, tele) = (n("t"), n("tele"));
    s.np(NpFact::NpKind(b, f, cls, j, i, 1, t, tele))?;
    let [_, n_f, _, _, _] = gen_ctor(s, row)?;
    let l = stores.expression_arrays.get(acc)?.len;
    s.premise(Fact::Get(ws, i, n("w")))?;
    s.premise(Fact::Get(fvs, i, n("f")))?;
    let e = natural(d + n_f + l)?;
    s.np(NpFact::NpIhParts(
        b,
        f,
        t,
        tele,
        n("w"),
        e,
        n("xs"),
        n("idx"),
    ))?;
    s.np(NpFact::NpMap(
        9,
        0,
        0,
        0,
        n("enil"),
        n("lnil"),
        n("xs"),
        n("xdoms"),
    ))?;
    s.premise(Fact::Apps(n("f"), n("xs"), n("fx")))?;
    snoc(
        stores,
        n("margs"),
        n("idx"),
        n("fx"),
        "the motive's arguments",
    )?;
    let h = hdr(s, row)?;
    let mv = mot_var(s, row, stores, "m", t, &h)?;
    s.premise(Fact::Apps(mv, n("margs"), n("body")))?;
    s.np(NpFact::NpCloseT(n("xdoms"), 0, e, n("body"), n("ih")))?;
    snoc(stores, n("acc2"), acc, n("ih"), "the IH list")
}

/// `ClassGen.prefixBinders`' `slotBs` (`GenRec.lean:163–172`) at slot `s`: entry `s` of `sb = pre.drop
/// nP`.
fn pre(s: &Structural, row: &RuleInstance, stores: &Stores<'_>) -> Result<()> {
    let n = |name| number(&row.fields, name);
    let (b, f, pre, sb) = (n("block"), n("first"), n("pre"), n("sb"));
    s.np(NpFact::NpGenHdr(b, f, pre, n("pvars")))?;
    let n_p = hdr(s, row)?[N_P];
    s.np(NpFact::NpDropL(pre, n_p, sb))?;
    let (slot, cls, sctor, out) = (n("s"), n("cls"), n("sctor"), n("out"));
    let d = natural(n_p + slot)?;
    if row.rule == "np-generator-pre-motive" {
        slot_entry(s, row, "", [slot, 1, cls, sctor])?;
        s.np(NpFact::NpMotPos(b, f, slot, n("mp")))?;
        let motives = stores.expression_arrays.get(n("mp"))?.len;
        s.np(NpFact::NpMotiveTy(b, f, motives, d, out))?;
    } else {
        slot_entry(s, row, "", [slot, 0, cls, sctor])?;
        s.np(NpFact::NpPreFind(b, f, cls, sctor, 0, n("x")))?;
        s.np(NpFact::NpMinorTy(b, f, cls, n("x"), d, out))?;
    }
    s.premise(Fact::Get(sb, slot, out))
}

/// `List.find? (·.cv.name == C)` (`GenRec.lean:172`) at generator entry `j` of class `c`.
fn prefind(s: &Structural, row: &RuleInstance) -> Result<()> {
    let n = |name| number(&row.fields, name);
    let (b, f, cls, ctor, j) = (n("block"), n("first"), n("c"), n("ctor"), n("j"));
    let entry =
        |slot| NpFact::NpGenCtor(b, f, cls, j, slot, n("n_f"), n("ty_d"), n("ty_n"), n("s"));
    if row.rule == "np-generator-prefind-hit" {
        return s.np(entry(ctor));
    }
    s.np(entry(n("slot")))?;
    require(
        n("slot") != ctor,
        "np-generator-prefind-miss at the constructor",
    )?;
    s.np(NpFact::NpPreFind(b, f, cls, ctor, natural(j + 1)?, n("x")))
}

/// `NpGenHdr(K, pre, {p}pvars)` from the row's fields; returns `pre` and `rP = pre.length`.
fn gen_hdr(s: &Structural, row: &RuleInstance, stores: &Stores<'_>, p: &str) -> Result<(u64, u64)> {
    let n = |name: &str| number(&row.fields, name);
    let pre = n("pre");
    s.np(NpFact::NpGenHdr(
        n("block"),
        n("first"),
        pre,
        n(&format!("{p}pvars")),
    ))?;
    Ok((pre, stores.expression_arrays.get(pre)?.len))
}

/// `classGenRecTy g c` (`GenRec.lean:177–183`).
fn rectype(s: &Structural, row: &RuleInstance, stores: &Stores<'_>) -> Result<()> {
    let n = |name| number(&row.fields, name);
    let (b, f, cls) = (n("block"), n("first"), n("c"));
    let (pre, r_p) = gen_hdr(s, row, stores, "")?;
    let (ifs, maj, t) = (n("ifs"), n("maj"), n("t"));
    s.np(NpFact::NpMajorAt(b, f, cls, r_p, ifs, maj))?;
    let n_ifs = stores.expression_arrays.get(ifs)?.len;
    require(
        *node(stores, t)?
            == ExprNode::Fvar {
                level: natural(r_p + n_ifs)?,
                ty: maj,
            },
        "np-generator-rectype: the major variable is not `fvar (rP + |ifs|) maj`",
    )?;
    s.np(NpFact::NpMap(
        9,
        0,
        0,
        0,
        n("enil"),
        n("lnil"),
        ifs,
        n("idoms"),
    ))?;
    s.premise(Fact::Concat(pre, n("idoms"), n("pdoms")))?;
    snoc(stores, n("doms"), n("pdoms"), maj, "the binders")?;
    snoc(stores, n("margs"), ifs, t, "the motive's arguments")?;
    let h = hdr(s, row)?;
    let mv = mot_var(s, row, stores, "m", cls, &h)?;
    s.premise(Fact::Apps(mv, n("margs"), n("body")))?;
    s.np(NpFact::NpCloseT(n("doms"), 0, 0, n("body"), n("out")))
}

/// `NpRecE(K, r, …, cls, …)` from the row's fields.
fn rec_entry(s: &Structural, row: &RuleInstance, rec: u64, cls: u64) -> Result<()> {
    let n = |name| number(&row.fields, name);
    s.np(NpFact::NpRecE(
        n("block"),
        n("first"),
        rec,
        n("slot"),
        n("n_idx"),
        n("tgt"),
        n("n_rules"),
        n("rty"),
        cls,
        n("gty"),
    ))
}

/// `classRecOf`'s `find?` (`GenRec.lean:539–541`) at recursor `r`.
fn recof(s: &Structural, row: &RuleInstance) -> Result<()> {
    let n = |name| number(&row.fields, name);
    let (b, f, t, rec) = (n("block"), n("first"), n("t"), n("r"));
    s.np(NpFact::NpRecOfScan(b, f, t, rec))?;
    if row.rule == "np-generator-recof" {
        return rec_entry(s, row, rec, t);
    }
    rec_entry(s, row, rec, n("cls"))?;
    require(
        n("cls") != t,
        "np-generator-recofscan-miss at a recursor of the class",
    )
}

/// `classGenRule g recOf rlvls c x` (`GenRec.lean:189–208`).
fn gen_rule(s: &Structural, row: &RuleInstance, stores: &Stores<'_>) -> Result<()> {
    let n = |name| number(&row.fields, name);
    let (b, f, cls, j, rlvls) = (n("block"), n("first"), n("c"), n("j"), n("rlvls"));
    let [slot, n_f, ty_d, ty_n, _] = gen_ctor(s, row)?;
    let (pre, r_p) = gen_hdr(s, row, stores, "")?;
    let rs = n("rs");
    s.np(NpFact::NpMinorScan(b, f, cls, slot, rs, 0, 0))?;
    slot_entry(s, row, "", [rs, 0, cls, slot])?;
    let (fvs, ws, acc) = (n("fvs"), n("ws"), n("acc"));
    s.np(NpFact::NpOpen(ty_d, n_f, r_p, fvs, n("obody")))?;
    s.np(NpFact::NpPiDomsWith(fvs, ty_n, ws, n("rest")))?;
    s.np(NpFact::NpRuleIhs(
        b,
        f,
        cls,
        j,
        rlvls,
        fvs,
        ws,
        n("pvars"),
        n_f,
        acc,
    ))?;
    s.np(NpFact::NpMap(
        9,
        0,
        0,
        0,
        n("enil"),
        n("lnil"),
        fvs,
        n("fdoms"),
    ))?;
    s.premise(Fact::Concat(pre, n("fdoms"), n("doms")))?;
    let n_p = hdr(s, row)?[N_P];
    slot_var(stores, n("sv"), natural(n_p + rs)?, n("sz"), n("z"))?;
    s.premise(Fact::Concat(fvs, acc, n("args")))?;
    s.premise(Fact::Apps(n("sv"), n("args"), n("body")))?;
    s.np(NpFact::NpCloseL(n("doms"), 0, 0, n("body"), n("out")))
}

/// `classGenRule`'s IHs (`GenRec.lean:199–207`) at field `i`.
fn ruleihs(s: &Structural, row: &RuleInstance, stores: &Stores<'_>) -> Result<()> {
    let n = |name| number(&row.fields, name);
    let (b, f, cls, j, rlvls, i) = (n("block"), n("first"), n("c"), n("j"), n("rlvls"), n("i"));
    let (fvs, ws, pvars, acc) = (n("fvs"), n("ws"), n("pvars"), n("acc"));
    s.np(NpFact::NpRuleIhs(
        b, f, cls, j, rlvls, fvs, ws, pvars, i, acc,
    ))?;
    if row.rule == "np-generator-ruleihs-ord" {
        return s.np(NpFact::NpKind(b, f, cls, j, i, 0, n("kt"), n("ktele")));
    }
    let (t, tele) = (n("t"), n("tele"));
    s.np(NpFact::NpKind(b, f, cls, j, i, 1, t, tele))?;
    let [_, n_f, _, _, _] = gen_ctor(s, row)?;
    let (_, r_p) = gen_hdr(s, row, stores, "h")?;
    s.premise(Fact::Get(fvs, i, n("f")))?;
    s.premise(Fact::Get(ws, i, n("w")))?;
    let e = natural(r_p + n_f)?;
    s.np(NpFact::NpIhParts(
        b,
        f,
        t,
        tele,
        n("w"),
        e,
        n("xs"),
        n("idx"),
    ))?;
    s.np(NpFact::NpRecOf(b, f, t, n("rslot")))?;
    s.np(NpFact::NpMap(
        9,
        0,
        0,
        0,
        n("enil"),
        n("lnil"),
        n("xs"),
        n("xdoms"),
    ))?;
    s.premise(Fact::Apps(n("f"), n("xs"), n("fx")))?;
    s.premise(Fact::Concat(pvars, n("idx"), n("pargs")))?;
    snoc(
        stores,
        n("cargs"),
        n("pargs"),
        n("fx"),
        "the call's arguments",
    )?;
    require(
        *node(stores, n("head"))?
            == ExprNode::Const {
                slot: n("rslot"),
                levels: rlvls,
            },
        "np-generator-ruleihs-rec: the head is not the callee recursor",
    )?;
    s.premise(Fact::Apps(n("head"), n("cargs"), n("body")))?;
    s.np(NpFact::NpCloseL(n("xdoms"), 0, e, n("body"), n("ih")))?;
    snoc(stores, n("acc2"), acc, n("ih"), "the IH list")
}
