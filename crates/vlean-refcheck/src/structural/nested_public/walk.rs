//! Replay of the `walk` rules of the nested public certificate (`docs/nested-public/walk.md`).

use vlean_cert::{ArrayNode, ExprNode, Id, RuleInstance};

use super::NpFact;
use crate::structural::{Fact, Structural};
use crate::{natural, number, require, Error, Result, Stores};

/// The view level of `ctx.find?` (the source view).
const SOURCE: u64 = 0;

/// The bound on `t` of a kind code `c + 8t` (`NestFieldKind`, `docs/nested-public/contract.md` §0):
/// `c + 8t < 2^28`.
const KIND_INDEX_BOUND: u64 = 1 << 25;

/// The fact a `walk` row concludes.
pub(super) fn conclusion(row: &RuleInstance) -> Option<NpFact> {
    let n = |name| number(&row.fields, name);
    if row.rule.starts_with("np-walk-filterne-") {
        return Some(NpFact::NpFilterNe(
            n("xs"),
            n("container"),
            n("j"),
            n("out"),
        ));
    }
    if row.rule.starts_with("np-walk-fvball-") {
        return Some(NpFact::NpFvbAll(n("xs"), n("d"), n("j"), n("res")));
    }
    let (b, f) = (n("block"), n("first"));
    Some(match row.rule.as_str() {
        "np-walk-entry-ok" => {
            NpFact::NpCtorEntry(b, f, n("container"), n("k"), 1, n("np"), n("nf"))
        }
        "np-walk-entry-none-name"
        | "np-walk-entry-none-head"
        | "np-walk-entry-none-short"
        | "np-walk-entry-none-kind" => NpFact::NpCtorEntry(b, f, n("container"), n("k"), 0, 0, 0),
        "np-walk-notin-nil" | "np-walk-notin-cons" => {
            NpFact::NpNotIn(b, f, n("act"), n("key"), n("j"))
        }
        "np-walk-grpcheck-nil" | "np-walk-grpcheck-step-head" | "np-walk-grpcheck-step-tail" => {
            NpFact::NpGrpCheck(
                b,
                f,
                n("hi_p"),
                n("us"),
                n("ds"),
                n("g_n"),
                n("g_t"),
                n("j"),
            )
        }
        "np-walk-grpnews-nil" | "np-walk-grpnews-cons" => NpFact::NpGrpNews(
            b,
            f,
            n("hi_p"),
            n("us"),
            n("ds"),
            n("g_n"),
            n("g_t"),
            n("j"),
            n("keys"),
            n("holes"),
            n("bases"),
        ),
        "np-walk-u4-nil" | "np-walk-u4-ord" | "np-walk-u4-rec" | "np-walk-u4-rec-short" => {
            NpFact::NpU4(b, f, n("hi"), n("ks"), n("nds"), n("cur"), n("i"))
        }
        "np-walk-site-none" | "np-walk-site-pi" | "np-walk-site-let" | "np-walk-site-fvar"
        | "np-walk-site-ind" => NpFact::NpSite(b, f, n("fuel"), n("depth"), n("e")),
        "np-walk-uniform" => NpFact::NpUniform(b, f, n("cv")),
        "np-walk-rootfuel-nil" | "np-walk-rootfuel-step" => {
            NpFact::NpRootFuel(b, f, n("t"), n("j"), n("n"))
        }
        "np-walk-rootwalk" => NpFact::NpRootWalk(b, f, n("t")),
        "np-walk-rootwalkall-nil" => NpFact::NpRootWalkAll(b, f, 0),
        "np-walk-rootwalkall-step" => NpFact::NpRootWalkAll(b, f, n("t") + 1),
        "np-walk-rootloop-nil" => NpFact::NpRootLoop(b, f, 0, 0),
        "np-walk-rootloop-step" => NpFact::NpRootLoop(b, f, n("t"), n("j") + 1),
        "np-walk-rootloop-next" => NpFact::NpRootLoop(b, f, n("t") + 1, 0),
        "np-walk-root" => NpFact::NpRootOk(b, f),
        "np-walk-absctor" => NpFact::NpAbsCtor(b, f, n("cv"), n("n_f"), n("nf")),
        "np-walk-roottele" => NpFact::NpRootTele(b, f, n("t"), n("j")),
        "np-walk-fields-nil"
        | "np-walk-fields-step-type"
        | "np-walk-fields-step-small"
        | "np-walk-fields-step-zero"
        | "np-walk-fields-step-index" => NpFact::NpFields(
            b,
            f,
            n("b"),
            n("is_prop"),
            n("large"),
            n("s"),
            n("n_p"),
            n("fvs"),
            n("idx"),
            n("j"),
        ),
        "np-walk-holes-nil" => NpFact::NpHoles(b, f, 0),
        "np-walk-holes-step" => NpFact::NpHoles(b, f, n("t") + 1),
        "np-walk-seedfuel-nil" => NpFact::NpSeedFuel(b, f, n("ds"), 0, 1024),
        "np-walk-seedmap-nil" | "np-walk-seedmap-cons" => {
            NpFact::NpSeedMap(b, f, n("holes"), n("xs"), n("ys"))
        }
        "np-walk-seed" => NpFact::NpSeedOk(b, f, n("c")),
        "np-walk-seedfuel-step" => NpFact::NpSeedFuel(b, f, n("ds"), n("j") + 1, n("acc_prime")),
        "np-walk-crest" => NpFact::NpCrest(
            b,
            f,
            n("names"),
            n("us"),
            n("ds"),
            n("holes"),
            n("cty"),
            n("out"),
        ),
        "np-walk-img-nil" => NpFact::NpImgArr(b, f, n("p_k"), n("p_h"), n("p_b"), 0, n("arr")),
        "np-walk-img-member" | "np-walk-img-frame" | "np-walk-img-none" => NpFact::NpImgArr(
            b,
            f,
            n("p_k"),
            n("p_h"),
            n("p_b"),
            n("i") + 1,
            n("arr_prime"),
        ),
        "np-walk-ctornf" => NpFact::NpCtorNf(
            b,
            f,
            n("p_k"),
            n("p_h"),
            n("p_b"),
            n("hi"),
            n("us"),
            n("ds"),
            n("cv"),
            n("nds"),
            n("cur"),
            n("rds"),
            n("rty"),
        ),
        "np-walk-sites-nil" | "np-walk-sites-step" => {
            NpFact::NpSites(b, f, n("fvs"), n("fuel"), n("i"))
        }
        "np-walk-instlit" => {
            NpFact::NpInstLit(b, f, n("hi"), n("c"), n("us"), n("ds"), n("n_i"), n("cty"))
        }
        "np-walk-instbind-nil" | "np-walk-instbind-step" => {
            NpFact::NpInstBind(b, f, n("hi"), n("bs"), n("i"))
        }
        "np-walk-keyat" => NpFact::NpKeyAt(b, f, n("d"), n("c"), n("us"), n("ds")),
        "np-walk-groupctors-nil"
        | "np-walk-groupctors-cons-eq"
        | "np-walk-groupctors-cons-empty" => {
            NpFact::NpGroupCtors(b, f, n("n_pc"), n("names"), n("i"), n("acc"))
        }
        "np-walk-mates-start" => NpFact::NpFrameMates(b, f, n("container"), n("all"), 0, n("acc")),
        "np-walk-mates-keep" => {
            NpFact::NpFrameMates(b, f, n("container"), n("all"), n("i") + 1, n("acc_prime"))
        }
        "np-walk-mates-dup" => {
            NpFact::NpFrameMates(b, f, n("container"), n("all"), n("i") + 1, n("acc"))
        }
        "np-walk-progscoped-nil" | "np-walk-progscoped-cons" => {
            NpFact::NpProgScoped(b, f, n("p_k"), n("d"), n("j"))
        }
        "np-walk-container-nil" => NpFact::NpContainer(b, f, n("container"), n("i"), n("acc"), 0),
        "np-walk-container-keep" => {
            NpFact::NpContainer(b, f, n("container"), n("i"), n("acc"), n("np"))
        }
        "np-walk-container-skip" => {
            NpFact::NpContainer(b, f, n("container"), n("i"), n("acc"), n("first_pc"))
        }
        "np-walk-container-res-empty" => {
            NpFact::NpContainerRes(b, f, n("container"), n("nparams"), n("acc"))
        }
        "np-walk-container-res-some" => {
            NpFact::NpContainerRes(b, f, n("container"), n("first_pc"), n("acc"))
        }
        _ => return walk_conclusion(row),
    })
}

/// The fact of a `WalkAt` row.
fn walk_conclusion(row: &RuleInstance) -> Option<NpFact> {
    let n = |name| number(&row.fields, name);
    let (b, f) = (n("block"), n("first"));
    let [h, fuel, act, pk, ph, pb] = ["h", "n", "act", "p_k", "p_h", "p_b"].map(n);
    let field = |code, nf| {
        NpFact::NpWalkField(
            b,
            f,
            h,
            fuel,
            act,
            pk,
            ph,
            pb,
            n("dep"),
            n("kb"),
            n("e"),
            code,
            nf,
        )
    };
    let ctors = || {
        let [hi, us, ds, names, holes, cs, from] =
            ["hi", "us", "ds", "cnames", "holes", "cs", "from"].map(n);
        NpFact::NpWalkCtors(
            b, f, h, fuel, act, pk, ph, pb, hi, us, ds, names, holes, cs, from,
        )
    };
    let tele = |n_f, res| {
        NpFact::NpWalkTele(
            b,
            f,
            h,
            fuel,
            act,
            pk,
            ph,
            pb,
            n("base"),
            n_f,
            n("j"),
            n("cur"),
            n("ks"),
            n("nds"),
            res,
        )
    };
    Some(match row.rule.as_str() {
        "np-walk-const" => field(0, n("nf")),
        "np-walk-pi" => field(n("code"), n("nf")),
        "np-walk-hole" => {
            let kind = if n("kb") == 0 { 1 } else { 2 };
            field(kind + 8 * n("i").checked_sub(n("n_p"))?, n("w"))
        }
        "np-walk-frame-hole" => field(3, n("w")),
        "np-walk-cont-app-flat"
        | "np-walk-cont-app-stack"
        | "np-walk-cont-let-flat"
        | "np-walk-cont-let-stack" => field(if n("kb") == 0 { 4 } else { 5 }, n("w")),
        "np-walk-frame" => NpFact::NpWalkFrame(
            b,
            f,
            h,
            fuel,
            act,
            pk,
            ph,
            pb,
            n("us"),
            n("ds"),
            n("g_n"),
            n("g_t"),
        ),
        "np-walk-ctors-nil" | "np-walk-ctors-cons" => ctors(),
        "np-walk-tele-nil" => tele(0, n("cur")),
        "np-walk-tele-cons" => tele(n("n_rest") + 1, n("res")),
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
    } else if rule.starts_with("np-walk-notin-") || rule.starts_with("np-walk-progscoped-") {
        chains(s, row, stores)
    } else if rule.starts_with("np-walk-seedmap-") {
        seedmap(s, row, stores)
    } else if rule == "np-walk-seed" {
        seed(s, row, stores)
    } else if rule.starts_with("np-walk-fvball-") {
        fvball(s, row, stores)
    } else if rule.starts_with("np-walk-grp") {
        groups(s, row, stores)
    } else if rule.starts_with("np-walk-u4-") {
        u4(s, row, stores)
    } else if rule == "np-walk-instlit" || rule == "np-walk-keyat" {
        family(s, row, stores)
    } else if rule.starts_with("np-walk-instbind-") {
        instbind(s, row, stores)
    } else if rule.starts_with("np-walk-groupctors-") {
        groupctors(s, row, stores)
    } else if rule.starts_with("np-walk-mates-") {
        mates(s, row, stores)
    } else if rule.starts_with("np-walk-filterne-") {
        filterne(s, row, stores)
    } else if rule == "np-walk-absctor" || rule == "np-walk-roottele" {
        root_ctor(s, row, stores)
    } else if rule.starts_with("np-walk-root") {
        root(s, row, stores)
    } else if rule == "np-walk-uniform" {
        uniform(s, row, stores)
    } else if rule.starts_with("np-walk-fields-") {
        fields(s, row, stores)
    } else if rule.starts_with("np-walk-holes-") || rule.starts_with("np-walk-seedfuel-") {
        root_chains(s, row, stores)
    } else if rule == "np-walk-crest" {
        crest(s, row, stores)
    } else if rule.starts_with("np-walk-img-") || rule == "np-walk-ctornf" {
        img(s, row, stores)
    } else if rule.starts_with("np-walk-site-") {
        site(s, row, stores)
    } else if rule.starts_with("np-walk-sites-") {
        sites(s, row, stores)
    } else if walk_conclusion(row).is_some() {
        walk(s, row, stores)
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

/// `nestContainer ctx C` (con-leche `Kernel/Inductives/Positivity.lean:440–447`): core
/// `filterMap` over `caps.ctors.drop i`, then `match cs with`, read at `i = 0`.
fn container(s: &Structural, row: &RuleInstance, stores: &Stores<'_>) -> Result<()> {
    let n = |name| number(&row.fields, name);
    let (b, f, cc) = (n("block"), n("first"), n("container"));
    let [arity, ty, nparams, n_idx, all, ctors] =
        ["arity", "ty", "nparams", "n_idx", "all", "ctors"].map(n);
    s.np(NpFact::NpViewInd(
        b, f, SOURCE, cc, arity, ty, nparams, n_idx, all, ctors,
    ))?;
    let acc = n("acc");
    match row.rule.as_str() {
        "np-walk-container-nil" => {
            require(
                n("i") == len(stores, ctors)?,
                "np-walk-container-nil has a constructor left",
            )?;
            shape(row, snoc_of(stores, acc)?.is_none())
        }
        "np-walk-container-keep" | "np-walk-container-skip" => {
            let (i, x, k) = (n("i"), n("x"), n("k"));
            s.premise(Fact::Get(ctors, i, x))?;
            shape(row, const_slot(stores, x)? == Some(k))?;
            let next = natural(i + 1)?;
            if row.rule == "np-walk-container-skip" {
                s.np(NpFact::NpCtorEntry(b, f, cc, k, 0, 0, 0))?;
                return s.np(NpFact::NpContainer(b, f, cc, next, acc, n("first_pc")));
            }
            let [np, nf, entry, lnil, nil, sx, rest] =
                ["np", "nf", "entry", "lnil", "nil", "sx", "acc_prime"].map(n);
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
            s.np(NpFact::NpContainer(
                b,
                f,
                cc,
                next,
                rest,
                n("first_pc_prime"),
            ))?;
            shape(row, snoc_of(stores, nil)?.is_none())?;
            shape(row, snoc_of(stores, sx)? == Some((nil, entry)))?;
            s.premise(Fact::Concat(sx, rest, acc))
        }
        _ => {
            s.np(NpFact::NpContainer(b, f, cc, 0, acc, n("first_pc")))?;
            let empty = snoc_of(stores, acc)?.is_none();
            shape(row, empty == (row.rule == "np-walk-container-res-empty"))
        }
    }
}

/// The walk's context from the header: `(ctx.nP, ctx.names, ctx.hiAt 0)`.
fn ctx(s: &Structural, row: &RuleInstance, stores: &Stores<'_>) -> Result<(u64, Id, u64)> {
    let n = |name| number(&row.fields, name);
    let (b, f) = (n("block"), n("first"));
    let h = [
        "hq",
        "hnu",
        "n_p",
        "hlarge",
        "hk",
        "hnrecs",
        "hnaux",
        "hnslots",
        "hncls",
        "hnminors",
        "hnrules",
        "hntbls",
        "hrecpre",
        "hsort",
        "hisprop",
        "hrecursive",
    ]
    .map(n);
    s.np(NpFact::NpHdr(
        b, f, h[0], h[1], h[2], h[3], h[4], h[5], h[6], h[7], h[8], h[9], h[10], h[11], h[12],
        h[13], h[14], h[15],
    ))?;
    let a = [
        "hparams", "hholes", "hth", "hphs", "hchs", "hidlv", "hshlv", "hreclv", "helim", "names",
        "hrecs", "hmapps",
    ]
    .map(n);
    s.np(NpFact::NpHdrA(
        b, f, a[0], a[1], a[2], a[3], a[4], a[5], a[6], a[7], a[8], a[9], a[10], a[11],
    ))?;
    let names = n("names");
    let hi0 = natural(n("n_p") + stores.expression_arrays.get(names)?.len)?;
    Ok((n("n_p"), names, hi0))
}

fn len(stores: &Stores<'_>, a: Id) -> Result<u64> {
    Ok(stores.expression_arrays.get(a)?.len)
}

/// The positivity walk `WalkAt` (`NestedPublicPositiveWalk.lean:43–162`), one constructor per
/// rule.
fn walk(s: &Structural, row: &RuleInstance, stores: &Stores<'_>) -> Result<()> {
    let n = |name| number(&row.fields, name);
    let node = |name| stores.expressions.get(n(name)).map(|e| e.node.clone());
    let (b, f) = (n("block"), n("first"));
    let [h, fuel, act, pk, ph, pb] = ["h", "n", "act", "p_k", "p_h", "p_b"].map(n);
    let rule = row.rule.as_str();
    let fail = |message: &str| Err(Error(format!("{rule} {message}")));
    let hn = |e, w| s.np(NpFact::NpHN(b, f, 1, 0, n("hh"), e, w));
    match rule {
        "np-walk-ctors-nil" => {
            return require(
                n("from") == len(stores, n("cs"))?,
                "np-walk-ctors-nil has a constructor left",
            );
        }
        "np-walk-tele-nil" => {
            shape(row, n("n_f") == 0)?;
            shape(
                row,
                snoc_of(stores, n("ks"))?.is_none() && snoc_of(stores, n("nds"))?.is_none(),
            )?;
            return Ok(());
        }
        "np-walk-tele-cons" => {
            let [base, j, cur, a, bb, code, nd] =
                ["base", "j", "cur", "a", "b", "code", "nd"].map(n);
            shape(
                row,
                stores.expressions.get(cur)?.node
                    == ExprNode::Pi {
                        domain: a,
                        body: bb,
                    },
            )?;
            let dep = natural(base + j)?;
            let [h1, m1, h3, m3] = ["h1", "m1", "h3", "m3"].map(n);
            require(
                m1 <= fuel && m3 <= fuel,
                "np-walk-tele-cons exceeds the fuel",
            )?;
            require(
                h1 < h && h3 < h,
                "np-walk-tele-cons premise height not below",
            )?;
            s.np(NpFact::NpWalkField(
                b, f, h1, m1, act, pk, ph, pb, dep, 0, a, code, nd,
            ))?;
            let (fv, b2) = (n("fv"), n("b_prime"));
            shape(
                row,
                stores.expressions.get(fv)?.node == ExprNode::Fvar { level: dep, ty: a },
            )?;
            s.np(NpFact::NpInst1(bb, fv, 0, b2))?;
            let [ks_rest, nds_rest, res, kc, nil, sk, sn, ks, nds] = [
                "ks_rest", "nds_rest", "res", "kc", "nil", "sk", "sn", "ks", "nds",
            ]
            .map(n);
            s.np(NpFact::NpWalkTele(
                b,
                f,
                h3,
                m3,
                act,
                pk,
                ph,
                pb,
                base,
                n("n_rest"),
                natural(j + 1)?,
                b2,
                ks_rest,
                nds_rest,
                res,
            ))?;
            shape(row, snoc_of(stores, nil)?.is_none())?;
            shape(
                row,
                stores.expressions.get(kc)?.node == ExprNode::Bvar { index: code },
            )?;
            shape(row, snoc_of(stores, sk)? == Some((nil, kc)))?;
            shape(row, snoc_of(stores, sn)? == Some((nil, nd)))?;
            s.premise(Fact::Concat(sk, ks_rest, ks))?;
            return s.premise(Fact::Concat(sn, nds_rest, nds));
        }
        _ => {}
    }
    let (n_p, names, hi0) = ctx(s, row, stores)?;
    let hi = natural(hi0 + len(stores, pk)?)?;
    let occ = |x, hi, bit| s.np(NpFact::NpOcc(x, names, n_p, hi, bit));
    let occ_none = |xs, hi| s.np(NpFact::NpOccAny(xs, names, n_p, hi, 0, 0));
    // `w.getAppFn = .fvar i ty`.
    let fvar_head = |w| -> Result<Id> {
        let (head, args, i) = (n("head"), n("args"), n("i"));
        s.premise(Fact::Spine(w, head, args))?;
        shape(
            row,
            stores.expressions.get(head)?.node
                == ExprNode::Fvar {
                    level: i,
                    ty: n("ty"),
                },
        )?;
        Ok(args)
    };
    match rule {
        "np-walk-const" => {
            let [e, w, bit_e, nf] = ["e", "w", "bit_e", "nf"].map(n);
            require(fuel >= 1, "np-walk-const at fuel 0")?;
            s.np(NpFact::NpNorm(b, f, 1, n("hn"), e, w))?;
            occ(w, hi, 0)?;
            occ(e, hi, bit_e)?;
            require(
                nf == if bit_e == 1 { w } else { e },
                "np-walk-const records the wrong form",
            )
        }
        "np-walk-pi" => {
            let [dep, kb, e, a, bb, fv, b2, h2, m, code, nb, abs] = [
                "dep", "kb", "e", "a", "b", "fv", "b_prime", "h_prime", "m", "code", "nb", "abs",
            ]
            .map(n);
            shape(
                row,
                node("e")?
                    == ExprNode::Pi {
                        domain: a,
                        body: bb,
                    },
            )?;
            hn(e, e)?;
            occ(e, hi, 1)?;
            occ(a, hi, 0)?;
            require(m < fuel, "np-walk-pi does not lower the fuel")?;
            shape(row, node("fv")? == ExprNode::Fvar { level: dep, ty: a })?;
            s.np(NpFact::NpInst1(bb, fv, 0, b2))?;
            require(h2 < h, "np-walk-pi premise height not below")?;
            s.np(NpFact::NpWalkField(
                b,
                f,
                h2,
                m,
                act,
                pk,
                ph,
                pb,
                natural(dep + 1)?,
                natural(kb + 1)?,
                b2,
                code,
                nb,
            ))?;
            s.np(NpFact::NpAbs1(nb, dep, 0, abs))?;
            shape(
                row,
                node("nf")?
                    == ExprNode::Pi {
                        domain: a,
                        body: abs,
                    },
            )
        }
        "np-walk-hole" => {
            let (e, w, i) = (n("e"), n("w"), n("i"));
            require(fuel >= 1, "np-walk-hole at fuel 0")?;
            hn(e, w)?;
            occ(w, hi, 1)?;
            let args = fvar_head(w)?;
            require(n_p <= i && i < hi0, "np-walk-hole is no member hole")?;
            require(
                i - n_p < KIND_INDEX_BOUND,
                "np-walk-hole kind code exceeds 28 bits",
            )?;
            s.np(NpFact::NpMem(
                b,
                f,
                i - n_p,
                n("mem_slot"),
                n("mem_n_idx"),
                n("mem_n_ctors"),
                n("mem_ty"),
                n("mem_ty_r"),
            ))?;
            require(
                len(stores, args)? == n("mem_n_idx"),
                "np-walk-hole has the wrong arity",
            )?;
            occ_none(args, hi)
        }
        "np-walk-frame-hole" => {
            let (e, w, i) = (n("e"), n("w"), n("i"));
            require(fuel >= 1, "np-walk-frame-hole at fuel 0")?;
            hn(e, w)?;
            occ(w, hi, 1)?;
            let args = fvar_head(w)?;
            require(hi0 <= i && i < hi, "np-walk-frame-hole is no frame hole")?;
            let [hv, hidx, hty, pn, pds, pres] = ["hv", "hidx", "hty", "pn", "pds", "pres"].map(n);
            s.premise(Fact::Get(ph, i - hi0, hv))?;
            shape(
                row,
                node("hv")?
                    == ExprNode::Fvar {
                        level: hidx,
                        ty: hty,
                    },
            )?;
            s.np(NpFact::NpPiAll(hty, pn, pds, pres))?;
            occ_none(args, hi)?;
            require(
                len(stores, args)? == pn,
                "np-walk-frame-hole has the wrong arity",
            )
        }
        "np-walk-cont-app-flat"
        | "np-walk-cont-app-stack"
        | "np-walk-cont-let-flat"
        | "np-walk-cont-let-stack" => walk_cont(s, row, stores, (n_p, names, hi0, hi)),
        "np-walk-frame" => walk_frame(s, row, stores, (n_p, names, hi0, hi)),
        "np-walk-ctors-cons" => {
            let [hi_c, us, ds, cnames, holes, cs, from] =
                ["hi", "us", "ds", "cnames", "holes", "cs", "from"].map(n);
            let [x, k, ty, nf, ti, crest, sv, ssv, rds, rty, ks, nds, cur, rhead, rargs] = [
                "x", "k", "f_ty", "nf", "ti", "crest", "sv", "ssv", "rds", "rty", "ks", "nds",
                "cur", "rhead", "rargs",
            ]
            .map(n);
            let [h1, m1, h2, m2] = ["h1", "m1", "h2", "m2"].map(n);
            s.premise(Fact::Get(cs, from, x))?;
            shape(row, const_slot(stores, x)? == Some(k))?;
            s.np(NpFact::NpFCtor(b, f, k, n("f_arity"), ty, n("f_np"), nf))?;
            // The level list covers the declaration's universe parameters (`Level.subst` keeps a parameter
            // past the list as `param (num j)`, which the raw type's instantiation cannot express).
            require(
                stores.level_arrays.get(us)?.len >= n("f_arity"),
                "np-walk-ctors-cons: fewer levels than the declaration's universe parameters",
            )?;
            s.np(NpFact::NpLInst(ty, us, ti))?;
            s.np(NpFact::NpCrest(b, f, cnames, us, ds, holes, ti, crest))?;
            shape(row, node("ssv")? == ExprNode::Sort { level: sv })?;
            s.np(NpFact::NpInfer(b, f, 1, n("hinf"), hi_c, crest, ssv))?;
            s.np(NpFact::NpCtorNf(
                b, f, pk, ph, pb, hi_c, us, ds, k, nds, cur, rds, rty,
            ))?;
            s.np(NpFact::NpRow(b, f, k, us, rds, rty))?;
            require(
                m1 <= fuel && m2 <= fuel,
                "np-walk-ctors-cons exceeds the fuel",
            )?;
            require(
                h1 < h && h2 < h,
                "np-walk-ctors-cons premise height not below",
            )?;
            s.np(NpFact::NpWalkTele(
                b, f, h1, m1, act, pk, ph, pb, hi_c, nf, 0, crest, ks, nds, cur,
            ))?;
            s.np(NpFact::NpU4(b, f, hi_c, ks, nds, cur, 0))?;
            s.premise(Fact::Spine(cur, rhead, rargs))?;
            require(
                matches!(node("rhead")?, ExprNode::Fvar { .. }),
                "np-walk-ctors-cons result is not headed by a variable",
            )?;
            occ_none(rargs, hi_c)?;
            s.np(NpFact::NpWalkCtors(
                b,
                f,
                h2,
                m2,
                act,
                pk,
                ph,
                pb,
                hi_c,
                us,
                ds,
                cnames,
                holes,
                cs,
                natural(from + 1)?,
            ))
        }
        _ => fail("is not a walk rule"),
    }
}

/// `WalkAt.cont` (`NestedPublicPositiveWalk.lean:82–105`), one rule per disjunct of `literal`
/// and per branch of `nestWalkStack`'s `if`.
fn walk_cont(
    s: &Structural,
    row: &RuleInstance,
    stores: &Stores<'_>,
    (n_p, names, hi0, hi): (u64, Id, u64, u64),
) -> Result<()> {
    let n = |name| number(&row.fields, name);
    let node = |name| stores.expressions.get(n(name)).map(|e| e.node.clone());
    let (b, f) = (n("block"), n("first"));
    let [h, fuel, act, pk, ph, pb] = ["h", "n", "act", "p_k", "p_h", "p_b"].map(n);
    let [e, w, hd, xargs, cc, us, head, args] =
        ["e", "w", "hd", "xargs", "c", "us", "head", "args"].map(n);
    let [n_pc, cs, n_i, ds, idx, cty, keyt, g_n, g_t, g0, h2, m] = [
        "n_pc", "cs", "n_i", "ds", "idx", "cty", "keyt", "g_n", "g_t", "g0", "h_prime", "m",
    ]
    .map(n);
    let rule = row.rule.as_str();
    let subject = if rule.starts_with("np-walk-cont-let-") {
        shape(row, snoc_of(stores, act)?.is_none())?;
        let v = n("v");
        shape(
            row,
            node("e")?
                == ExprNode::Let {
                    ty: n("lty"),
                    value: v,
                    body: n("bz"),
                },
        )?;
        shape(row, node("bz")? == ExprNode::Bvar { index: 0 })?;
        v
    } else {
        e
    };
    s.premise(Fact::Spine(subject, hd, xargs))?;
    shape(
        row,
        node("hd")?
            == ExprNode::Const {
                slot: cc,
                levels: us,
            },
    )?;
    s.np(NpFact::NpHN(b, f, 1, 0, n("hh"), e, w))?;
    s.np(NpFact::NpOcc(w, names, n_p, hi, 1))?;
    s.premise(Fact::Spine(w, head, args))?;
    shape(
        row,
        node("head")?
            == ExprNode::Const {
                slot: cc,
                levels: us,
            },
    )?;
    s.premise(Fact::Member(cc, names, 0))?;
    s.np(NpFact::NpContainerRes(b, f, cc, n_pc, cs))?;
    require(
        len(stores, args)? == n_pc + n_i,
        "np-walk-cont has the wrong argument count",
    )?;
    s.np(NpFact::NpDropL(args, n_pc, idx))?;
    s.np(NpFact::NpOccAny(idx, names, n_p, hi, 0, 0))?;
    s.np(NpFact::NpTake(args, n_pc, ds))?;
    s.np(NpFact::NpScopeA(ds, hi, 0))?;
    s.np(NpFact::NpWscA(ds, hi, 0))?;
    s.np(NpFact::NpProgScoped(b, f, pk, hi, 0))?;
    s.np(NpFact::NpInstLit(b, f, hi, cc, us, ds, n_i, cty))?;
    s.premise(Fact::Apps(head, ds, keyt))?;
    s.np(NpFact::NpNotIn(b, f, act, keyt, 0))?;
    s.premise(Fact::Get(g_n, 0, g0))?;
    shape(row, const_slot(stores, g0)? == Some(cc))?;
    require(m < fuel, "np-walk-cont does not lower the fuel")?;
    require(h2 < h, "np-walk-cont premise height not below")?;
    let stack = if rule.ends_with("-flat") {
        s.np(NpFact::NpFvbAll(ds, hi0, 0, 1))?;
        let nil = n("nil");
        shape(row, snoc_of(stores, nil)?.is_none())?;
        (nil, nil, nil)
    } else {
        s.np(NpFact::NpFvbAll(ds, hi0, 0, 0))?;
        (pk, ph, pb)
    };
    s.np(NpFact::NpWalkFrame(
        b, f, h2, m, act, stack.0, stack.1, stack.2, us, ds, g_n, g_t,
    ))
}

/// `nestSeedOf`'s parameter map (con-leche `Kernel/Inductives/Positivity.lean:1088–1093`) by
/// `List.map`'s equations.
fn seedmap(s: &Structural, row: &RuleInstance, stores: &Stores<'_>) -> Result<()> {
    let n = |name| number(&row.fields, name);
    let (b, f) = (n("block"), n("first"));
    let [holes, xs, ys] = ["holes", "xs", "ys"].map(n);
    if row.rule == "np-walk-seedmap-nil" {
        shape(row, snoc_of(stores, xs)?.is_none())?;
        return shape(row, snoc_of(stores, ys)?.is_none());
    }
    let (n_p, names, _) = ctx(s, row, stores)?;
    let [nil, x, sx, rest, y, sy, rest2, z, km] = [
        "nil", "x", "sx", "xs_prime", "y", "sy", "ys_prime", "z", "km",
    ]
    .map(n);
    shape(row, snoc_of(stores, nil)?.is_none())?;
    shape(row, snoc_of(stores, sx)? == Some((nil, x)))?;
    s.premise(Fact::Concat(sx, rest, xs))?;
    shape(row, snoc_of(stores, sy)? == Some((nil, y)))?;
    s.premise(Fact::Concat(sy, rest2, ys))?;
    s.np(NpFact::NpRepApps(x, names, n("hshlv"), 0, n_p, z))?;
    s.premise(Fact::Concat(n("hparams"), holes, km))?;
    require(
        stores.expression_arrays.get(km)?.lbr == 0,
        "np-walk-seedmap-cons has a bound variable in its table",
    )?;
    s.np(NpFact::NpRepF(z, km, y))?;
    s.np(NpFact::NpSeedMap(b, f, holes, rest, rest2))
}

/// `SeedCertAt` (`NestedPublicPositiveWalk.lean:205–211`) for the seed of outside class `c`.
fn seed(s: &Structural, row: &RuleInstance, stores: &Stores<'_>) -> Result<()> {
    let n = |name| number(&row.fields, name);
    let (b, f) = (n("block"), n("first"));
    let (_, _, hi0) = ctx(s, row, stores)?;
    let [ind, lvls, ds, n_pc, ds2, fuel, nil, g_n, g0, acc] = [
        "ind", "lvls", "ds", "n_pc", "ds_prime", "n", "nil", "g_n", "g0", "acc",
    ]
    .map(n);
    s.np(NpFact::NpCls(
        b,
        f,
        n("c"),
        ind,
        lvls,
        ds,
        n_pc,
        n("n_idx"),
        0,
        n("n_ctors"),
        n("former_ty"),
    ))?;
    s.np(NpFact::NpSeedMap(b, f, n("hholes"), ds, ds2))?;
    s.np(NpFact::NpInstLit(
        b,
        f,
        hi0,
        ind,
        lvls,
        ds2,
        n("n_i"),
        n("cty"),
    ))?;
    let len_ds = len(stores, ds2)?;
    require(len_ds == n_pc, "np-walk-seed has the wrong parameter count")?;
    shape(row, snoc_of(stores, nil)?.is_none())?;
    s.np(NpFact::NpWalkFrame(
        b,
        f,
        n("h"),
        fuel,
        nil,
        nil,
        nil,
        nil,
        lvls,
        ds2,
        g_n,
        n("g_t"),
    ))?;
    s.premise(Fact::Get(g_n, 0, g0))?;
    shape(row, const_slot(stores, g0)? == Some(ind))?;
    s.np(NpFact::NpSeedFuel(b, f, ds2, len_ds, acc))?;
    require(fuel <= acc, "np-walk-seed exceeds the fuel")
}

/// `(xs.drop j).all (·.fvarB ≤ d) = res` by `List.all`'s equations.
fn fvball(s: &Structural, row: &RuleInstance, stores: &Stores<'_>) -> Result<()> {
    let n = |name| number(&row.fields, name);
    let [xs, d, j, res] = ["xs", "d", "j", "res"].map(n);
    if row.rule == "np-walk-fvball-nil" {
        require(
            j == len(stores, xs)?,
            "np-walk-fvball-nil has an entry left",
        )?;
        return require(res == 1, "np-walk-fvball-nil is not true");
    }
    let (a, rest) = (n("a"), n("res_prime"));
    s.premise(Fact::Get(xs, j, a))?;
    s.np(NpFact::NpFvbAll(xs, d, natural(j + 1)?, rest))?;
    let below = u64::from(stores.expressions.get(a)?.fvb <= d);
    require(
        res == below * rest,
        "np-walk-fvball-cons has the wrong value",
    )
}

/// `WalkAt.frame` (`NestedPublicPositiveWalk.lean:106–126`).
fn walk_frame(
    s: &Structural,
    row: &RuleInstance,
    stores: &Stores<'_>,
    (_, names, _, hi): (u64, Id, u64, u64),
) -> Result<()> {
    let n = |name| number(&row.fields, name);
    let (b, f) = (n("block"), n("first"));
    let [h, fuel, act, pk, ph, pb] = ["h", "n", "act", "p_k", "p_h", "p_b"].map(n);
    let [us, ds, g_n, g_t, g0, hc, all] = ["us", "ds", "g_n", "g_t", "g0", "hc", "all"].map(n);
    let [cs0, nil, single, mates, cs, keys, holes, bases] = [
        "cs0", "nil", "single", "mates", "cs", "keys", "holes", "bases",
    ]
    .map(n);
    let [act2, k2, h2s, b2, h2, m] = [
        "act_prime",
        "p_k_prime",
        "p_h_prime",
        "p_b_prime",
        "h_prime",
        "m",
    ]
    .map(n);
    let groups = len(stores, g_n)?;
    shape(row, groups == len(stores, g_t)?)?;
    require(groups > 0, "np-walk-frame has an empty group")?;
    s.premise(Fact::Get(g_n, 0, g0))?;
    shape(row, const_slot(stores, g0)? == Some(hc))?;
    s.premise(Fact::Member(hc, names, 0))?;
    let n_ds = len(stores, ds)?;
    s.np(NpFact::NpContainerRes(b, f, hc, n_ds, cs0))?;
    s.np(NpFact::NpGrpCheck(b, f, hi, us, ds, g_n, g_t, 0))?;
    s.np(NpFact::NpViewInd(
        b,
        f,
        SOURCE,
        hc,
        n("v_arity"),
        n("v_ty"),
        n("v_nparams"),
        n("v_n_idx"),
        all,
        n("v_ctors"),
    ))?;
    let (bs, ed) = (n("bs"), n("ed"));
    s.np(NpFact::NpFrameMates(b, f, hc, all, len(stores, all)?, bs))?;
    s.premise(Fact::ArrayReverse(bs, ed))?;
    s.np(NpFact::NpFilterNe(ed, hc, 0, mates))?;
    shape(row, snoc_of(stores, nil)?.is_none())?;
    shape(row, snoc_of(stores, single)? == Some((nil, g0)))?;
    s.premise(Fact::Concat(single, mates, g_n))?;
    s.np(NpFact::NpGroupCtors(b, f, n_ds, g_n, 0, cs))?;
    s.np(NpFact::NpGrpNews(
        b, f, hi, us, ds, g_n, g_t, 0, keys, holes, bases,
    ))?;
    let lnil = n("lnil");
    shape(row, stores.level_arrays.get(lnil)?.node == ArrayNode::Nil)?;
    s.np(NpFact::NpMap(12, hi, 0, 0, nil, lnil, g_t, holes))?;
    s.premise(Fact::Concat(keys, act, act2))?;
    s.premise(Fact::Concat(pk, keys, k2))?;
    s.premise(Fact::Concat(ph, holes, h2s))?;
    s.premise(Fact::Concat(pb, bases, b2))?;
    require(m <= fuel, "np-walk-frame exceeds the fuel")?;
    require(h2 < h, "np-walk-frame premise height not below")?;
    s.np(NpFact::NpWalkCtors(
        b,
        f,
        h2,
        m,
        act2,
        k2,
        h2s,
        b2,
        natural(hi + groups)?,
        us,
        ds,
        g_n,
        holes,
        cs,
        0,
    ))
}

/// The front-indexed scans `NpNotIn` and `NpProgScoped`.
fn chains(s: &Structural, row: &RuleInstance, stores: &Stores<'_>) -> Result<()> {
    let n = |name| number(&row.fields, name);
    let (b, f, j) = (n("block"), n("first"), n("j"));
    match row.rule.as_str() {
        "np-walk-notin-nil" => require(
            j == len(stores, n("act"))?,
            "np-walk-notin-nil has an entry left",
        ),
        "np-walk-notin-cons" => {
            let (act, key, x) = (n("act"), n("key"), n("x"));
            s.premise(Fact::Get(act, j, x))?;
            s.np(NpFact::NpNeq(key, x))?;
            s.np(NpFact::NpNotIn(b, f, act, key, natural(j + 1)?))
        }
        "np-walk-progscoped-nil" => require(
            j == len(stores, n("p_k"))?,
            "np-walk-progscoped-nil has an entry left",
        ),
        _ => {
            let [pk, d, kt, head, args] = ["p_k", "d", "kt", "head", "args"].map(n);
            s.premise(Fact::Get(pk, j, kt))?;
            s.premise(Fact::Spine(kt, head, args))?;
            s.np(NpFact::NpWscA(args, d, 0))?;
            s.np(NpFact::NpProgScoped(b, f, pk, d, natural(j + 1)?))
        }
    }
}

/// `NpGrpCheck` and `NpGrpNews` over the frame's group.
fn groups(s: &Structural, row: &RuleInstance, stores: &Stores<'_>) -> Result<()> {
    let n = |name| number(&row.fields, name);
    let (b, f) = (n("block"), n("first"));
    let [hi_p, us, ds, g_n, g_t, j] = ["hi_p", "us", "ds", "g_n", "g_t", "j"].map(n);
    let member = || -> Result<(Id, Id)> {
        let [gj, cj, tj] = ["gj", "cj", "tj"].map(n);
        s.premise(Fact::Get(g_n, j, gj))?;
        shape(row, const_slot(stores, gj)? == Some(cj))?;
        s.premise(Fact::Get(g_t, j, tj))?;
        Ok((cj, tj))
    };
    match row.rule.as_str() {
        "np-walk-grpcheck-nil" => require(
            j == len(stores, g_n)?,
            "np-walk-grpcheck-nil has a member left",
        ),
        "np-walk-grpcheck-step-head" | "np-walk-grpcheck-step-tail" => {
            let (cj, tj) = member()?;
            // `hnd`: `gN[j] ∉ gN.drop (j+1)`.
            let tl = n("tl");
            s.np(NpFact::NpDropL(g_n, natural(j + 1)?, tl))?;
            s.premise(Fact::Member(cj, tl, 0))?;
            if row.rule == "np-walk-grpcheck-step-head" {
                require(j == 0, "np-walk-grpcheck-step-head is not at the head")?;
            } else {
                // `hblk`: `(nestBlockOf ctx head).contains gN[j]`.
                require(j > 0, "np-walk-grpcheck-step-tail is at the head")?;
                let (g0, hc, all) = (n("g0"), n("hc"), n("all"));
                s.premise(Fact::Get(g_n, 0, g0))?;
                shape(row, const_slot(stores, g0)? == Some(hc))?;
                s.np(NpFact::NpViewInd(
                    b,
                    f,
                    SOURCE,
                    hc,
                    n("v_arity"),
                    n("v_ty"),
                    n("v_nparams"),
                    n("v_n_idx"),
                    all,
                    n("v_ctors"),
                ))?;
                s.premise(Fact::Member(cj, all, 1))?;
            }
            s.np(NpFact::NpInstLit(b, f, hi_p, cj, us, ds, n("n_i"), tj))?;
            s.np(NpFact::NpKeyAt(b, f, hi_p, cj, us, ds))?;
            s.np(NpFact::NpGrpCheck(
                b,
                f,
                hi_p,
                us,
                ds,
                g_n,
                g_t,
                natural(j + 1)?,
            ))
        }
        "np-walk-grpnews-nil" => {
            require(
                j == len(stores, g_n)?,
                "np-walk-grpnews-nil has a member left",
            )?;
            for a in ["keys", "bases"] {
                shape(row, snoc_of(stores, n(a))?.is_none())?;
            }
            Ok(())
        }
        _ => {
            let [keys, holes, bases] = ["keys", "holes", "bases"].map(n);
            let [gj, cj, cu, kt, base, nil, sk, sb, keys2, bases2] = [
                "gj",
                "cj",
                "cu",
                "kt",
                "base",
                "nil",
                "sk",
                "sb",
                "keys_prime",
                "bases_prime",
            ]
            .map(n);
            s.premise(Fact::Get(g_n, j, gj))?;
            shape(row, const_slot(stores, gj)? == Some(cj))?;
            let node = |id| stores.expressions.get(id).map(|e| e.node.clone());
            shape(
                row,
                node(cu)?
                    == ExprNode::Const {
                        slot: cj,
                        levels: us,
                    },
            )?;
            s.premise(Fact::Apps(cu, ds, kt))?;
            shape(row, node(base)? == ExprNode::Bvar { index: hi_p })?;
            shape(row, snoc_of(stores, nil)?.is_none())?;
            shape(row, snoc_of(stores, sk)? == Some((nil, kt)))?;
            s.premise(Fact::Concat(sk, keys2, keys))?;
            shape(row, snoc_of(stores, sb)? == Some((nil, base)))?;
            s.premise(Fact::Concat(sb, bases2, bases))?;
            s.np(NpFact::NpGrpNews(
                b,
                f,
                hi_p,
                us,
                ds,
                g_n,
                g_t,
                natural(j + 1)?,
                keys2,
                holes,
                bases2,
            ))
        }
    }
}

/// `hu4` of `WalkAt.ctorsCons` for the fields `i…`.
fn u4(s: &Structural, row: &RuleInstance, stores: &Stores<'_>) -> Result<()> {
    let n = |name| number(&row.fields, name);
    let (b, f) = (n("block"), n("first"));
    let [hi, ks, nds, cur, i] = ["hi", "ks", "nds", "cur", "i"].map(n);
    if row.rule == "np-walk-u4-nil" {
        return require(i == len(stores, ks)?, "np-walk-u4-nil has a field left");
    }
    let kc = n("kc");
    s.premise(Fact::Get(ks, i, kc))?;
    let code = match stores.expressions.get(kc)?.node {
        ExprNode::Bvar { index } => index,
        _ => return shape(row, false),
    };
    if row.rule == "np-walk-u4-ord" {
        shape(row, code == 0)?;
    } else {
        shape(row, code == n("code"))?;
        require(code != 0, &format!("{} at an ordinary field", row.rule))?;
        let ct = n("ct");
        s.np(NpFact::NpCloseT(nds, 0, hi, cur, ct))?;
        let next = natural(i + 1)?;
        if row.rule == "np-walk-u4-rec" {
            let sbody = n("sbody");
            s.np(NpFact::NpStrip(ct, next, n("sds"), sbody))?;
            s.np(NpFact::NpBOcc(sbody, 0, 0))?;
        } else {
            let pn = n("pn");
            s.np(NpFact::NpPiAll(ct, pn, n("pds"), n("pres")))?;
            require(pn < next, "np-walk-u4-rec-short has enough binders")?;
        }
    }
    s.np(NpFact::NpU4(b, f, hi, ks, nds, cur, natural(i + 1)?))
}

/// `ctx.find? name = some (.indInfo _ _)` in the source view.
fn source_ind(s: &Structural, row: &RuleInstance, name: Id) -> Result<()> {
    let n = |f| number(&row.fields, f);
    let [arity, ty, nparams, n_idx, all, ctors] =
        ["arity", "ty", "nparams", "n_idx", "all", "ctors"].map(n);
    s.np(NpFact::NpViewInd(
        n("block"),
        n("first"),
        SOURCE,
        name,
        arity,
        ty,
        nparams,
        n_idx,
        all,
        ctors,
    ))
}

/// `literalSite ctx (fuel + 1) depth e = true` (`NestedPublicSites.lean:71–89`).
fn site(s: &Structural, row: &RuleInstance, stores: &Stores<'_>) -> Result<()> {
    let n = |name| number(&row.fields, name);
    let node = |name| stores.expressions.get(n(name)).map(|e| e.node.clone());
    let (b, f, fuel, depth, e) = (n("block"), n("first"), n("fuel"), n("depth"), n("e"));
    let (n_p, names, hi0) = ctx(s, row, stores)?;
    let occ = |x, bit| s.np(NpFact::NpOcc(x, names, n_p, hi0, bit));
    require(fuel >= 1, &format!("{} at fuel 0", row.rule))?;
    if row.rule == "np-walk-site-none" {
        return occ(e, 0);
    }
    occ(e, 1)?;
    match row.rule.as_str() {
        "np-walk-site-pi" => {
            let [dom, body, fv, b2] = ["dom", "body", "fv", "b_prime"].map(n);
            shape(row, node("e")? == ExprNode::Pi { domain: dom, body })?;
            occ(dom, 0)?;
            shape(
                row,
                node("fv")?
                    == ExprNode::Fvar {
                        level: depth,
                        ty: dom,
                    },
            )?;
            s.np(NpFact::NpInst1(body, fv, 0, b2))?;
            s.np(NpFact::NpSite(b, f, fuel - 1, natural(depth + 1)?, b2))
        }
        "np-walk-site-let" => {
            let [v, bz, hd, xargs, cn] = ["v", "bz", "hd", "xargs", "cn"].map(n);
            shape(
                row,
                node("e")?
                    == ExprNode::Let {
                        ty: n("lty"),
                        value: v,
                        body: bz,
                    },
            )?;
            shape(row, node("bz")? == ExprNode::Bvar { index: 0 })?;
            s.premise(Fact::Spine(v, hd, xargs))?;
            shape(
                row,
                node("hd")?
                    == ExprNode::Const {
                        slot: cn,
                        levels: n("clv"),
                    },
            )?;
            source_ind(s, row, cn)
        }
        "np-walk-site-fvar" => {
            site_wildcard(row, stores)?;
            let (hd, xargs) = (n("hd"), n("xargs"));
            s.premise(Fact::Spine(e, hd, xargs))?;
            shape(
                row,
                node("hd")?
                    == ExprNode::Fvar {
                        level: n("hi"),
                        ty: n("hty"),
                    },
            )
        }
        _ => {
            site_wildcard(row, stores)?;
            let [hd, xargs, cn] = ["hd", "xargs", "cn"].map(n);
            s.premise(Fact::Spine(e, hd, xargs))?;
            shape(
                row,
                node("hd")?
                    == ExprNode::Const {
                        slot: cn,
                        levels: n("clv"),
                    },
            )?;
            source_ind(s, row, cn)
        }
    }
}

/// The `_` arm of `literalSite`: `e` is no `.forallE` and no `.letE _ _ (.bvar 0)`.
fn site_wildcard(row: &RuleInstance, stores: &Stores<'_>) -> Result<()> {
    let n = |name| number(&row.fields, name);
    let wildcard = match stores.expressions.get(n("e"))?.node {
        ExprNode::Pi { .. } => false,
        ExprNode::Let { body, .. } => {
            body == n("bz") && stores.expressions.get(body)?.node != ExprNode::Bvar { index: 0 }
        }
        _ => true,
    };
    require(wildcard, &format!("{} is an earlier arm", row.rule))
}

/// `RootSites`' sites of the fields `i…` of `fvs` at one `fuel`.
fn sites(s: &Structural, row: &RuleInstance, stores: &Stores<'_>) -> Result<()> {
    let n = |name| number(&row.fields, name);
    let (b, f) = (n("block"), n("first"));
    let [fvs, fuel, i] = ["fvs", "fuel", "i"].map(n);
    if row.rule == "np-walk-sites-nil" {
        return require(i == len(stores, fvs)?, "np-walk-sites-nil has a field left");
    }
    let (_, _, hi0) = ctx(s, row, stores)?;
    let depth = natural(hi0 + i)?;
    let (fv, fty) = (n("fv"), n("fty"));
    s.premise(Fact::Get(fvs, i, fv))?;
    shape(
        row,
        matches!(stores.expressions.get(fv)?.node, ExprNode::Fvar { ty, .. } if ty == fty),
    )?;
    s.np(NpFact::NpSite(b, f, fuel, depth, fty))?;
    s.np(NpFact::NpSites(b, f, fvs, fuel, natural(i + 1)?))
}

/// `InstLit` and `KeyAt`: the family's record, level count and sort residue, then each one's
/// reading.
fn family(s: &Structural, row: &RuleInstance, stores: &Stores<'_>) -> Result<()> {
    let n = |name| number(&row.fields, name);
    let (b, f) = (n("block"), n("first"));
    let [cc, us, ds, ty, ti] = ["c", "us", "ds", "ty", "ti"].map(n);
    source_ind(s, row, cc)?;
    require(
        stores.level_arrays.get(us)?.len == n("arity"),
        &format!("{} has the wrong level count", row.rule),
    )?;
    let fres = n("fres");
    s.np(NpFact::NpPiAll(ty, n("fpn"), n("fpds"), fres))?;
    shape(
        row,
        stores.expressions.get(fres)?.node == ExprNode::Sort { level: n("fs") },
    )?;
    s.np(NpFact::NpLInst(ty, us, ti))?;
    if row.rule == "np-walk-keyat" {
        return s.np(NpFact::NpSpine(b, f, 1, n("hs"), n("d"), ti, ds, 0));
    }
    ctx(s, row, stores)?;
    let [cty, n_i, bs, cres, sv] = ["cty", "n_i", "bs", "cres", "s"].map(n);
    s.np(NpFact::NpStrip(ty, len(stores, ds)?, n("sds"), n("sbody")))?;
    s.np(NpFact::NpInstPis(ds, ti, cty))?;
    s.np(NpFact::NpPiAll(cty, n_i, bs, cres))?;
    shape(
        row,
        stores.expressions.get(cres)?.node == ExprNode::Sort { level: sv },
    )?;
    s.np(NpFact::NpInstBind(b, f, n("hi"), bs, 0))?;
    s.np(NpFact::ClEq(sv, n("hsort"), 2))
}

/// No binder `i…` of `bs` has a nested occurrence.
fn instbind(s: &Structural, row: &RuleInstance, stores: &Stores<'_>) -> Result<()> {
    let n = |name| number(&row.fields, name);
    let (b, f, hi, bs, i) = (n("block"), n("first"), n("hi"), n("bs"), n("i"));
    if row.rule == "np-walk-instbind-nil" {
        return require(
            i == len(stores, bs)?,
            "np-walk-instbind-nil has a binder left",
        );
    }
    let (n_p, names, _) = ctx(s, row, stores)?;
    let x = n("x");
    s.premise(Fact::Get(bs, i, x))?;
    s.np(NpFact::NpOcc(x, names, n_p, hi, 0))?;
    s.np(NpFact::NpInstBind(b, f, hi, bs, natural(i + 1)?))
}

/// `groupCtors ctx nPc (names.drop i) = some acc`.
fn groupctors(s: &Structural, row: &RuleInstance, stores: &Stores<'_>) -> Result<()> {
    let n = |name| number(&row.fields, name);
    let (b, f) = (n("block"), n("first"));
    let [n_pc, names, i, acc] = ["n_pc", "names", "i", "acc"].map(n);
    if row.rule == "np-walk-groupctors-nil" {
        require(
            i == len(stores, names)?,
            "np-walk-groupctors-nil has a name left",
        )?;
        return shape(row, snoc_of(stores, acc)?.is_none());
    }
    let [x, cc, n_pc_c, l, rest] = ["x", "c", "n_pc_c", "l", "rest"].map(n);
    s.premise(Fact::Get(names, i, x))?;
    shape(row, const_slot(stores, x)? == Some(cc))?;
    s.np(NpFact::NpContainerRes(b, f, cc, n_pc_c, l))?;
    if row.rule == "np-walk-groupctors-cons-eq" {
        require(
            n_pc_c == n_pc,
            "np-walk-groupctors-cons-eq has a parameter count mismatch",
        )?;
    } else {
        require(
            n_pc_c != n_pc,
            "np-walk-groupctors-cons-empty at an equal parameter count",
        )?;
        require(
            snoc_of(stores, l)?.is_none(),
            "np-walk-groupctors-cons-empty has constructors",
        )?;
    }
    s.np(NpFact::NpGroupCtors(
        b,
        f,
        n_pc,
        names,
        natural(i + 1)?,
        rest,
    ))?;
    s.premise(Fact::Concat(l, rest, acc))
}

/// Core `eraseDupsBy.loop` over `all` (`nestFrameMates`' `eraseDups`), the state after `i` steps.
fn mates(s: &Structural, row: &RuleInstance, stores: &Stores<'_>) -> Result<()> {
    let n = |name| number(&row.fields, name);
    let (b, f) = (n("block"), n("first"));
    let [cc, all, acc] = ["container", "all", "acc"].map(n);
    if row.rule == "np-walk-mates-start" {
        return shape(row, snoc_of(stores, acc)?.is_none());
    }
    let [i, x, slot] = ["i", "x", "s"].map(n);
    s.np(NpFact::NpFrameMates(b, f, cc, all, i, acc))?;
    s.premise(Fact::Get(all, i, x))?;
    shape(row, const_slot(stores, x)? == Some(slot))?;
    if row.rule == "np-walk-mates-dup" {
        return s.premise(Fact::Member(slot, acc, 1));
    }
    s.premise(Fact::Member(slot, acc, 0))?;
    let (nil, sx) = (n("nil"), n("sx"));
    shape(row, snoc_of(stores, nil)?.is_none())?;
    shape(row, snoc_of(stores, sx)? == Some((nil, x)))?;
    s.premise(Fact::Concat(sx, acc, n("acc_prime")))
}

/// `(xs.drop j).filter (· != C) = out` by `List.filter`'s equations.
fn filterne(s: &Structural, row: &RuleInstance, stores: &Stores<'_>) -> Result<()> {
    let n = |name| number(&row.fields, name);
    let [xs, cc, j, out] = ["xs", "container", "j", "out"].map(n);
    if row.rule == "np-walk-filterne-nil" {
        require(
            j == len(stores, xs)?,
            "np-walk-filterne-nil has an entry left",
        )?;
        return shape(row, snoc_of(stores, out)?.is_none());
    }
    let [x, slot, rest] = ["x", "s", "rest"].map(n);
    s.premise(Fact::Get(xs, j, x))?;
    shape(row, const_slot(stores, x)? == Some(slot))?;
    s.np(NpFact::NpFilterNe(xs, cc, natural(j + 1)?, rest))?;
    if row.rule == "np-walk-filterne-drop" {
        require(slot == cc, "np-walk-filterne-drop drops another entry")?;
        return shape(row, out == rest);
    }
    require(slot != cc, "np-walk-filterne-keep keeps the container")?;
    let (nil, sx) = (n("nil"), n("sx"));
    shape(row, snoc_of(stores, nil)?.is_none())?;
    shape(row, snoc_of(stores, sx)? == Some((nil, x)))?;
    s.premise(Fact::Concat(sx, rest, out))
}

/// `nestCrest names us ds holes cty = some out`.
fn crest(s: &Structural, row: &RuleInstance, stores: &Stores<'_>) -> Result<()> {
    let n = |name| number(&row.fields, name);
    let [names, us, ds, holes, cty, out, ph, i1, i2, f] = [
        "names", "us", "ds", "holes", "cty", "out", "ph", "i1", "i2", "f",
    ]
    .map(n);
    let params = stores.expression_arrays.get(ds)?;
    require(
        params.lbr == 0,
        "np-walk-crest parameters have a loose bound variable",
    )?;
    s.np(NpFact::NpFvarSeq(ph, 0))?;
    shape(row, len(stores, ph)? == params.len)?;
    s.np(NpFact::NpInstPis(ph, cty, i1))?;
    s.np(NpFact::NpRepApps(i1, names, us, 0, params.len, i2))?;
    s.premise(Fact::Concat(ds, holes, f))?;
    s.np(NpFact::NpRepF(i2, f, out))
}

/// The `nestHoleImg` table and `nestCtorNf`.
fn img(s: &Structural, row: &RuleInstance, stores: &Stores<'_>) -> Result<()> {
    let n = |name| number(&row.fields, name);
    let (b, f) = (n("block"), n("first"));
    let [pk, ph, pb, arr] = ["p_k", "p_h", "p_b", "arr"].map(n);
    let node = |id| stores.expressions.get(id).map(|e| e.node.clone());
    match row.rule.as_str() {
        "np-walk-img-nil" => return shape(row, snoc_of(stores, arr)?.is_none()),
        "np-walk-ctornf" => {
            let (_, _, hi0) = ctx(s, row, stores)?;
            let top = natural(hi0 + len(stores, pk)?)?;
            let [hi, ds, nds, cur, rds, rty, ct, lnil] =
                ["hi", "ds", "nds", "cur", "rds", "rty", "ct", "lnil"].map(n);
            s.np(NpFact::NpImgArr(b, f, pk, ph, pb, top, arr))?;
            s.np(NpFact::NpCloseT(nds, 0, hi, cur, ct))?;
            s.np(NpFact::NpRepF(ct, arr, rty))?;
            shape(row, stores.level_arrays.get(lnil)?.node == ArrayNode::Nil)?;
            return s.np(NpFact::NpMap(7, 0, 0, 0, arr, lnil, ds, rds));
        }
        _ => {}
    }
    let (n_p, names, hi0) = ctx(s, row, stores)?;
    let [i, arr2] = ["i", "arr_prime"].map(n);
    let image = if row.rule == "np-walk-img-none" {
        n("z")
    } else {
        n("img")
    };
    s.np(NpFact::NpImgArr(b, f, pk, ph, pb, i, arr))?;
    shape(row, snoc_of(stores, arr2)? == Some((arr, image)))?;
    shape(row, len(stores, arr)? == i)?;
    match row.rule.as_str() {
        "np-walk-img-none" => {
            require(i < n_p, "np-walk-img-none is at a hole")?;
            shape(row, node(image)? == ExprNode::Bvar { index: 0 })
        }
        "np-walk-img-member" => {
            require(n_p <= i && i < hi0, "np-walk-img-member is no member hole")?;
            let [nm, slot, cu] = ["nm", "slot", "cu"].map(n);
            s.premise(Fact::Get(names, i - n_p, nm))?;
            shape(row, const_slot(stores, nm)? == Some(slot))?;
            shape(
                row,
                node(cu)?
                    == ExprNode::Const {
                        slot,
                        levels: n("hshlv"),
                    },
            )?;
            s.premise(Fact::Apps(cu, n("hparams"), image))
        }
        _ => {
            require(
                hi0 <= i && i < hi0 + len(stores, pk)?,
                "np-walk-img-frame is no frame hole",
            )?;
            let [kt, head, kds, lnil, kds2] = ["kt", "head", "kds", "lnil", "kds_prime"].map(n);
            s.premise(Fact::Get(pk, i - hi0, kt))?;
            s.premise(Fact::Spine(kt, head, kds))?;
            shape(row, stores.level_arrays.get(lnil)?.node == ArrayNode::Nil)?;
            s.np(NpFact::NpMap(7, 0, 0, 0, arr, lnil, kds, kds2))?;
            s.premise(Fact::Apps(head, kds2, image))
        }
    }
}

/// `nestUniformOk ctx cv = true` for a root constructor.
fn uniform(s: &Structural, row: &RuleInstance, stores: &Stores<'_>) -> Result<()> {
    let n = |name| number(&row.fields, name);
    let (b, f) = (n("block"), n("first"));
    let (n_p, names, hi0) = ctx(s, row, stores)?;
    let [cv, t, j, nf, cty, cty_r, i1, crest] =
        ["cv", "t", "j", "nf", "cty", "cty_r", "i1", "crest"].map(n);
    s.np(NpFact::NpCtorE(b, f, t, j, cv, nf, cty, cty_r))?;
    s.np(NpFact::NpPiDomsOcc(cty_r, names, n_p, hi0, n_p, 0))?;
    s.np(NpFact::NpInstPis(n("hphs"), cty_r, i1))?;
    s.np(NpFact::NpRepApps(i1, names, n("hshlv"), 0, n_p, crest))?;
    s.np(NpFact::NpOcc(crest, names, 0, 0, 0))
}

/// `FieldsAt` over `fvs.drop j`, one rule per arm of `FieldSortOk` that holds.
fn fields(s: &Structural, row: &RuleInstance, stores: &Stores<'_>) -> Result<()> {
    let n = |name| number(&row.fields, name);
    let (b, f) = (n("block"), n("first"));
    let [bb, is_prop, large, sv, n_p, fvs, idx, j] =
        ["b", "is_prop", "large", "s", "n_p", "fvs", "idx", "j"].map(n);
    if row.rule == "np-walk-fields-nil" {
        return require(
            j == len(stores, fvs)?,
            "np-walk-fields-nil has a field left",
        );
    }
    let [fv, fidx, fty, u, su] = ["fv", "fidx", "fty", "u", "su"].map(n);
    s.premise(Fact::Get(fvs, j, fv))?;
    let node = |id| stores.expressions.get(id).map(|e| e.node.clone());
    shape(
        row,
        node(fv)?
            == ExprNode::Fvar {
                level: fidx,
                ty: fty,
            },
    )?;
    shape(row, node(su)? == ExprNode::Sort { level: u })?;
    s.np(NpFact::NpInfer(
        b,
        f,
        bb,
        n("hf"),
        natural(n_p + j)?,
        fty,
        su,
    ))?;
    let zero = || -> Result<Id> {
        let z = n("z");
        shape(
            row,
            stores.levels.get(z)?.node == vlean_cert::LevelNode::Zero,
        )?;
        Ok(z)
    };
    match row.rule.as_str() {
        "np-walk-fields-step-type" => {
            shape(row, is_prop == 0)?;
            s.np(NpFact::ClLeqTop(u, sv, 2))?;
        }
        "np-walk-fields-step-small" => shape(row, is_prop == 1 && large == 0)?,
        "np-walk-fields-step-zero" => {
            shape(row, is_prop == 1 && large == 1)?;
            s.np(NpFact::ClEq(u, zero()?, 2))?;
        }
        _ => {
            shape(row, is_prop == 1 && large == 1)?;
            let eq = n("eq");
            s.np(NpFact::ClEq(u, zero()?, eq))?;
            require(eq != 2, "np-walk-fields-step-index has a zero sort")?;
            s.premise(Fact::Contains(idx, fv, 1))?;
        }
    }
    s.np(NpFact::NpFields(
        b,
        f,
        bb,
        is_prop,
        large,
        sv,
        n_p,
        fvs,
        idx,
        natural(j + 1)?,
    ))
}

/// `nestHoles` for the members `< t`, and the seed's fuel fold.
fn root_chains(s: &Structural, row: &RuleInstance, stores: &Stores<'_>) -> Result<()> {
    let n = |name| number(&row.fields, name);
    let (b, f) = (n("block"), n("first"));
    match row.rule.as_str() {
        "np-walk-holes-nil" | "np-walk-seedfuel-nil" => Ok(()),
        "np-walk-holes-step" => {
            let (n_p, _, _) = ctx(s, row, stores)?;
            let [t, ty_r, ht, hv] = ["t", "ty_r", "ht", "hv"].map(n);
            s.np(NpFact::NpHoles(b, f, t))?;
            s.np(NpFact::NpMem(
                b,
                f,
                t,
                n("slot"),
                n("n_idx"),
                n("n_ctors"),
                n("ty"),
                ty_r,
            ))?;
            s.np(NpFact::NpInstPis(n("hparams"), ty_r, ht))?;
            s.premise(Fact::Get(n("hholes"), t, hv))?;
            shape(
                row,
                stores.expressions.get(hv)?.node
                    == ExprNode::Fvar {
                        level: natural(n_p + t)?,
                        ty: ht,
                    },
            )
        }
        _ => {
            let [ds, j, acc, d, dep, acc2] = ["ds", "j", "acc", "d", "dep", "acc_prime"].map(n);
            s.np(NpFact::NpSeedFuel(b, f, ds, j, acc))?;
            s.premise(Fact::Get(ds, j, d))?;
            s.np(NpFact::NpDepth(d, dep))?;
            require(
                acc2 == acc.max(dep + 1024),
                "np-walk-seedfuel-step has the wrong maximum",
            )
        }
    }
}

/// `AbsCtorAt` and `RootTeleAt` of a root constructor.
fn root_ctor(s: &Structural, row: &RuleInstance, stores: &Stores<'_>) -> Result<()> {
    let n = |name| number(&row.fields, name);
    let (b, f) = (n("block"), n("first"));
    let (_, names, hi0) = ctx(s, row, stores)?;
    if row.rule == "np-walk-absctor" {
        let [n_f, nf, xs, rest, idx] = ["n_f", "nf", "xs", "rest", "idx"].map(n);
        let (nu, large) = (n("hnu"), n("hlarge"));
        s.np(NpFact::NpLpIn(nf, large, natural(nu + large)?))?;
        s.np(NpFact::NpOpen(nf, n_f, hi0, xs, rest))?;
        shape(row, snoc_of(stores, idx)?.is_none())?;
        return s.np(NpFact::NpFields(
            b,
            f,
            1,
            n("hisprop"),
            0,
            n("hsort"),
            hi0,
            xs,
            idx,
            0,
        ));
    }
    let [t, j, slot, nf, cty_r, crest, nil, ks, nds, cur, closed] = [
        "t", "j", "slot", "nf", "cty_r", "crest", "nil", "ks", "nds", "cur", "closed",
    ]
    .map(n);
    s.np(NpFact::NpCtorE(b, f, t, j, slot, nf, n("cty"), cty_r))?;
    s.np(NpFact::NpCrest(
        b,
        f,
        names,
        n("hshlv"),
        n("hparams"),
        n("hholes"),
        cty_r,
        crest,
    ))?;
    shape(row, snoc_of(stores, nil)?.is_none())?;
    s.np(NpFact::NpWalkTele(
        b,
        f,
        n("h"),
        n("m"),
        nil,
        nil,
        nil,
        nil,
        hi0,
        nf,
        0,
        crest,
        ks,
        nds,
        cur,
    ))?;
    s.np(NpFact::NpCloseT(nds, 0, hi0, cur, closed))?;
    s.np(NpFact::NpAbsCtor(b, f, slot, nf, closed))
}

/// `RootCertAt`: the fuel bounds, member walks, the per-constructor loop and the certificate.
fn root(s: &Structural, row: &RuleInstance, stores: &Stores<'_>) -> Result<()> {
    let n = |name| number(&row.fields, name);
    let (b, f) = (n("block"), n("first"));
    let member = |t| -> Result<(Id, u64, Id)> {
        let [slot, n_ctors, ty_r] = ["slot", "n_ctors", "ty_r"].map(n);
        s.np(NpFact::NpMem(
            b,
            f,
            t,
            slot,
            n("n_idx"),
            n_ctors,
            n("ty"),
            ty_r,
        ))?;
        Ok((slot, n_ctors, ty_r))
    };
    let root_crest = |t, j, names| -> Result<(Id, u64, Id)> {
        let [cslot, nf, cty_r, crest] = ["cslot", "nf", "cty_r", "crest"].map(n);
        s.np(NpFact::NpCtorE(b, f, t, j, cslot, nf, n("cty"), cty_r))?;
        s.np(NpFact::NpCrest(
            b,
            f,
            names,
            n("hshlv"),
            n("hparams"),
            n("hholes"),
            cty_r,
            crest,
        ))?;
        Ok((cslot, nf, crest))
    };
    match row.rule.as_str() {
        "np-walk-rootwalkall-nil" | "np-walk-rootloop-nil" => Ok(()),
        "np-walk-rootfuel-nil" => {
            let (_, n_ctors, _) = member(n("t"))?;
            require(
                n("j") == n_ctors,
                "np-walk-rootfuel-nil has a constructor left",
            )
        }
        "np-walk-rootfuel-step" => {
            let (_, names, _) = ctx(s, row, stores)?;
            let [t, j, fuel, dep] = ["t", "j", "n", "dep"].map(n);
            let (_, _, crest) = root_crest(t, j, names)?;
            s.np(NpFact::NpDepth(crest, dep))?;
            require(
                fuel <= dep + 1024,
                "np-walk-rootfuel-step exceeds the fuel bound",
            )?;
            s.np(NpFact::NpRootFuel(b, f, t, natural(j + 1)?, fuel))
        }
        "np-walk-rootwalk" => {
            let (_, names, hi0) = ctx(s, row, stores)?;
            let [t, cs, fuel, nil] = ["t", "cs", "n", "nil"].map(n);
            let (slot, n_ctors, _) = member(t)?;
            s.np(NpFact::NpCtorList(slot, n_ctors, cs))?;
            s.np(NpFact::NpRootFuel(b, f, t, 0, fuel))?;
            shape(row, snoc_of(stores, nil)?.is_none())?;
            s.np(NpFact::NpWalkCtors(
                b,
                f,
                n("h"),
                fuel,
                nil,
                nil,
                nil,
                nil,
                hi0,
                n("hshlv"),
                n("hparams"),
                names,
                n("hholes"),
                cs,
                0,
            ))
        }
        "np-walk-rootwalkall-step" => {
            s.np(NpFact::NpRootWalkAll(b, f, n("t")))?;
            s.np(NpFact::NpRootWalk(b, f, n("t")))
        }
        "np-walk-rootloop-step" => {
            let (_, names, hi0) = ctx(s, row, stores)?;
            let [t, j, fvs, rest, fuel] = ["t", "j", "fvs", "rest", "fuel"].map(n);
            s.np(NpFact::NpRootLoop(b, f, t, j))?;
            let (_, n_ctors, _) = member(t)?;
            require(
                j < n_ctors,
                "np-walk-rootloop-step is past the last constructor",
            )?;
            let (cslot, nf, crest) = root_crest(t, j, names)?;
            s.np(NpFact::NpUniform(b, f, cslot))?;
            s.np(NpFact::NpRootTele(b, f, t, j))?;
            s.np(NpFact::NpOpen(crest, nf, hi0, fvs, rest))?;
            s.np(NpFact::NpSites(b, f, fvs, fuel, 0))
        }
        "np-walk-rootloop-next" => {
            let [t, j] = ["t", "j"].map(n);
            s.np(NpFact::NpRootLoop(b, f, t, j))?;
            let (_, n_ctors, _) = member(t)?;
            require(j == n_ctors, "np-walk-rootloop-next has a constructor left")
        }
        _ => {
            let (n_p, names, _) = ctx(s, row, stores)?;
            let (_, _, ty_r) = member(0)?;
            s.np(NpFact::NpOpen(ty_r, n_p, 0, n("hparams"), n("body")))?;
            let members = len(stores, names)?;
            require(
                len(stores, n("hholes"))? == members,
                "np-walk-root has the wrong hole count",
            )?;
            s.np(NpFact::NpHoles(b, f, members))?;
            s.np(NpFact::NpRootWalkAll(b, f, members))?;
            s.np(NpFact::NpRootLoop(b, f, members, 0))
        }
    }
}
