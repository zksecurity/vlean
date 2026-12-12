//! Replay of the `infer` rules of the nested public certificate (`docs/nested-public/infer.md`).

use vlean_cert::{ExprNode, LevelNode, RuleInstance};
use vlean_hash as hash;

use super::NpFact;
use crate::structural::{Fact, Structural};
use crate::{natural, number, require, Error, Result, Stores};

/// The fact a `infer` row concludes.
pub(super) fn conclusion(row: &RuleInstance) -> Option<NpFact> {
    let n = |name| number(&row.fields, name);
    let block = || n("block");
    let first = || n("first");
    Some(match row.rule.as_str() {
        "np-infer-lams-nil" | "np-infer-lams-cons" => NpFact::NpInferLams(
            block(),
            first(),
            n("b"),
            n("h"),
            n("d"),
            n("vs"),
            n("e"),
            n("ds"),
            n("j"),
            n("ty"),
        ),
        "np-infer-lams" | "np-infer-sort" | "np-infer-fvar" | "np-infer-const" | "np-infer-app"
        | "np-infer-pi" | "np-infer-lam" | "np-infer-let" | "np-infer-nat" | "np-infer-string" => {
            NpFact::NpInfer(block(), first(), n("b"), n("h"), n("d"), n("e"), n("ty"))
        }
        "np-infer-spine-nil" | "np-infer-spine-cons" => NpFact::NpSpine(
            block(),
            first(),
            n("b"),
            n("h"),
            n("d"),
            n("ty"),
            n("args"),
            n("j"),
        ),
        "np-infer-hr-refl" => NpFact::NpHR(n("h"), n("e"), n("e")),
        "np-infer-hr-beta" | "np-infer-hr-zeta" | "np-infer-hr-app" | "np-infer-hr-trans" => {
            NpFact::NpHR(n("h"), n("e"), n("e2"))
        }
        "np-infer-inert-sort"
        | "np-infer-inert-pi"
        | "np-infer-inert-lam"
        | "np-infer-inert-fvar"
        | "np-infer-inert-family"
        | "np-infer-inert-const" => NpFact::NpInert(block(), first(), n("s"), n("ps"), n("e")),
        "np-infer-hn" => NpFact::NpHN(block(), first(), n("s"), n("ps"), n("h"), n("e"), n("nf")),
        "np-infer-rigid-pi" | "np-infer-rigid-fvar" | "np-infer-rigid-family" => {
            NpFact::NpRigid(block(), first(), n("s"), n("ps"), n("e"))
        }
        "np-infer-def-stop" => NpFact::NpDef(block(), first(), n("b"), n("h"), 0, n("e"), n("nf")),
        "np-infer-def-delta" => {
            NpFact::NpDef(block(), first(), n("b"), n("h"), n("n"), n("e"), n("nf"))
        }
        "np-infer-norm-hn" | "np-infer-norm-def" => {
            NpFact::NpNorm(block(), first(), n("b"), n("h"), n("e"), n("nf"))
        }
        "np-infer-nph-sort" | "np-infer-nph-pi" | "np-infer-nph-lit" => {
            NpFact::NpNonProof(block(), first(), n("b"), n("e"), 1)
        }
        "np-infer-nph-bvar" | "np-infer-nph-proj" => {
            NpFact::NpNonProof(block(), first(), n("b"), n("e"), 0)
        }
        "np-infer-nph-fvar" | "np-infer-nph-const" | "np-infer-nph-app" | "np-infer-nph-lam"
        | "np-infer-nph-let" => NpFact::NpNonProof(block(), first(), n("b"), n("e"), n("res")),
        "np-infer-ends-sort" => NpFact::NpEndsSort(n("e"), 1),
        "np-infer-ends-pi" => NpFact::NpEndsSort(n("e"), n("res")),
        "np-infer-ends-other" => NpFact::NpEndsSort(n("e"), 0),
        _ => return None,
    })
}

/// `stage(b)` (equal to `view(b)`) of a row carrying `ps = ps(b)` (`docs/nested-public/contract.md`
/// §0 "Bundles").
pub(crate) fn bundle(row: &RuleInstance) -> Result<u64> {
    let (b, ps) = (number(&row.fields, "b"), number(&row.fields, "ps"));
    require(
        (ps == 0 && b <= 2) || (ps == 1 && (3..=4).contains(&b)),
        &format!("{} has no bundle {b} with ps {ps}", row.rule),
    )?;
    Ok(b - ps)
}

/// Read the premise heights `names` of the row, each below its `h`.
pub(crate) fn below<const N: usize>(row: &RuleInstance, names: [&str; N]) -> Result<[u64; N]> {
    let h = number(&row.fields, "h");
    let heights = names.map(|name| number(&row.fields, name));
    require(
        heights.iter().all(|&h2| h2 < h),
        &format!("{} reads a premise at a height not below its own", row.rule),
    )?;
    Ok(heights)
}

/// The preimage guard of `encode ps` on `e` (the circuit's `guard`): the header `NpHdr`,
/// `ps ∈ {0, 1}`, and `allLevelParamsDefined ps e` as `NpLpIn(e, ps = 0 ? L : 0, nu + L)`.
fn guard(s: &Structural, row: &RuleInstance, e: u64, ps: u64) -> Result<()> {
    let n = |name| number(&row.fields, name);
    let (nu, large) = (n("nu"), n("large"));
    s.np(NpFact::NpHdr(
        n("block"),
        n("first"),
        n("q"),
        nu,
        n("n_p"),
        large,
        n("k"),
        n("n_recs"),
        n("n_aux"),
        n("n_slots"),
        n("n_cls"),
        n("n_minors"),
        n("n_rules_tot"),
        n("n_tbls"),
        n("rec_prefix"),
        n("sort"),
        n("is_prop"),
        n("recursive"),
    ))?;
    require(
        ps <= 1,
        &format!("{} has no level-name code {ps}", row.rule),
    )?;
    let lo = if ps == 0 { large } else { 0 };
    s.np(NpFact::NpLpIn(e, lo, natural(nu + large)?))
}

/// Check an unranked `infer` row: the constructor or case the rule names.
pub(super) fn validate(s: &Structural, row: &RuleInstance, stores: &Stores<'_>) -> Result<()> {
    let n = |name| number(&row.fields, name);
    let expr = |id| stores.expressions.get(id).map(|e| &e.node);
    let shape = |ok: bool| require(ok, &format!("{} shape mismatch", row.rule));
    // The key of a keyed row; the unkeyed relations (`NpHR`, `NpEndsSort`) never read it.
    let (block, first) = if row.fields.contains_key("block") {
        (n("block"), n("first"))
    } else {
        (0, 0)
    };
    let infer = |b, h, d, e, ty| s.np(NpFact::NpInfer(block, first, b, h, d, e, ty));
    let hn = |stage, ps, h, e, nf| s.np(NpFact::NpHN(block, first, stage, ps, h, e, nf));
    let cmp_at = |b, d, x, y| s.np(NpFact::NpCmpAt(block, first, b, d, x, y));
    let inst1 = |e, v, out| s.np(NpFact::NpInst1(e, v, 0, out));
    let la_len = |id| stores.level_arrays.get(id).map(|a| a.len);
    match row.rule.as_str() {
        "np-infer-sort" => {
            let (u, su) = (n("u"), n("su"));
            shape(*expr(n("e"))? == ExprNode::Sort { level: u })?;
            shape(stores.levels.get(su)?.node == LevelNode::Succ { level: u })?;
            shape(*expr(n("ty"))? == ExprNode::Sort { level: su })
        }
        "np-infer-fvar" => {
            let i = n("i");
            shape(
                *expr(n("e"))?
                    == ExprNode::Fvar {
                        level: i,
                        ty: n("ty"),
                    },
            )?;
            require(i < n("d"), "np-infer-fvar has a variable out of scope")
        }
        // The view's `type` is raw positional (`docs/nested-public/contract.md` §0, "View
        // representation"): `NpLInst(type, us)` instantiates it.
        "np-infer-const" => {
            let view = bundle(row)?;
            let [slot, us, lvl, arity, ty_c] = ["c", "us", "lvl", "arity", "type"].map(n);
            shape(*expr(n("e"))? == ExprNode::Const { slot, levels: us })?;
            shape(la_len(us)? == arity)?;
            require(lvl <= view, "np-infer-const reads a later view")?;
            s.np(NpFact::NpViewAny(block, first, lvl, slot, arity, ty_c))?;
            s.np(NpFact::NpLInst(ty_c, us, n("ty")))
        }
        "np-infer-app" => {
            let stage = bundle(row)?;
            let [h_f, h_n, h_a] = below(row, ["h_f", "h_n", "h_a"])?;
            let [b, d, f, a, tf, pi, dom, body, ta] =
                ["b", "d", "f", "a", "tf", "pi", "dom", "body", "ta"].map(n);
            shape(
                *expr(n("e"))?
                    == ExprNode::App {
                        function: f,
                        argument: a,
                    },
            )?;
            shape(*expr(pi)? == ExprNode::Pi { domain: dom, body })?;
            infer(b, h_f, d, f, tf)?;
            hn(stage, n("ps"), h_n, tf, pi)?;
            infer(b, h_a, d, a, ta)?;
            cmp_at(b, d, ta, dom)?;
            inst1(body, a, n("ty"))
        }
        "np-infer-pi" => {
            let stage = bundle(row)?;
            let [h_d, h_dn, h_r, h_rn] = below(row, ["h_d", "h_dn", "h_r", "h_rn"])?;
            let [b, d, dom, body, td, su, u, x, opened, tr, sv, v, m] = [
                "b", "d", "dom", "body", "td", "su", "u", "x", "opened", "tr", "sv", "v", "m",
            ]
            .map(n);
            shape(*expr(n("e"))? == ExprNode::Pi { domain: dom, body })?;
            shape(*expr(su)? == ExprNode::Sort { level: u })?;
            shape(*expr(x)? == ExprNode::Fvar { level: d, ty: dom })?;
            shape(*expr(sv)? == ExprNode::Sort { level: v })?;
            shape(stores.levels.get(m)?.node == LevelNode::Imax { left: u, right: v })?;
            shape(*expr(n("ty"))? == ExprNode::Sort { level: m })?;
            infer(b, h_d, d, dom, td)?;
            hn(stage, n("ps"), h_dn, td, su)?;
            inst1(body, x, opened)?;
            infer(b, h_r, natural(d + 1)?, opened, tr)?;
            hn(stage, n("ps"), h_rn, tr, sv)
        }
        "np-infer-lams" => {
            let [b, d, vs, e, ds, leaf, ty] = ["b", "d", "vs", "e", "ds", "leaf", "ty"].map(n);
            let [h_r] = below(row, ["h_r"])?;
            super::tele::nil(stores, vs, &row.rule)?;
            s.np(NpFact::NpInferLams(
                block, first, b, h_r, d, vs, e, ds, 0, leaf,
            ))?;
            s.np(NpFact::NpCloseT(ds, 0, d, leaf, ty))
        }
        "np-infer-lams-nil" => {
            let [h_r] = below(row, ["h_r"])?;
            shape(stores.expression_arrays.get(n("ds"))?.len <= n("j"))?;
            s.np(NpFact::NpInstL(n("e"), n("vs"), 0, n("opened")))?;
            infer(n("b"), h_r, n("d"), n("opened"), n("ty"))
        }
        "np-infer-lams-cons" => {
            let stage = bundle(row)?;
            let [h_d, h_dn, h_r] = below(row, ["h_d", "h_dn", "h_r"])?;
            let [b, d, vs, e, ds, j, ty, raw, body, dom, td, su, x, next] = [
                "b", "d", "vs", "e", "ds", "j", "ty", "raw", "body", "dom", "td", "su", "x", "next",
            ]
            .map(n);
            shape(*expr(e)? == ExprNode::Lam { domain: raw, body })?;
            s.np(NpFact::NpInstL(raw, vs, 0, dom))?;
            s.premise(Fact::Get(ds, j, dom))?;
            shape(matches!(*expr(su)?, ExprNode::Sort { .. }))?;
            shape(*expr(x)? == ExprNode::Fvar { level: d, ty: dom })?;
            infer(b, h_d, d, dom, td)?;
            hn(stage, n("ps"), h_dn, td, su)?;
            super::tele::cons(s, stores, [n("nil"), n("single"), x, vs, next], &row.rule)?;
            s.np(NpFact::NpInferLams(
                block,
                first,
                b,
                h_r,
                natural(d + 1)?,
                next,
                body,
                ds,
                natural(j + 1)?,
                ty,
            ))
        }
        "np-infer-lam" => {
            let stage = bundle(row)?;
            let [h_d, h_dn, h_r] = below(row, ["h_d", "h_dn", "h_r"])?;
            let [b, d, dom, body, td, su, x, opened, tb, closed] = [
                "b", "d", "dom", "body", "td", "su", "x", "opened", "tb", "closed",
            ]
            .map(n);
            shape(*expr(n("e"))? == ExprNode::Lam { domain: dom, body })?;
            shape(matches!(*expr(su)?, ExprNode::Sort { .. }))?;
            shape(*expr(x)? == ExprNode::Fvar { level: d, ty: dom })?;
            shape(
                *expr(n("ty"))?
                    == ExprNode::Pi {
                        domain: dom,
                        body: closed,
                    },
            )?;
            infer(b, h_d, d, dom, td)?;
            hn(stage, n("ps"), h_dn, td, su)?;
            inst1(body, x, opened)?;
            infer(b, h_r, natural(d + 1)?, opened, tb)?;
            s.np(NpFact::NpAbs1(tb, d, 0, closed))
        }
        "np-infer-let" => {
            let stage = bundle(row)?;
            let [h_t, h_tn, h_v, h_b] = below(row, ["h_t", "h_tn", "h_v", "h_b"])?;
            let [b, d, t, v, body, tt, su, tv, opened] =
                ["b", "d", "t", "v", "body", "tt", "su", "tv", "opened"].map(n);
            shape(
                *expr(n("e"))?
                    == ExprNode::Let {
                        ty: t,
                        value: v,
                        body,
                    },
            )?;
            shape(matches!(*expr(su)?, ExprNode::Sort { .. }))?;
            infer(b, h_t, d, t, tt)?;
            hn(stage, n("ps"), h_tn, tt, su)?;
            infer(b, h_v, d, v, tv)?;
            cmp_at(b, d, tv, t)?;
            inst1(body, v, opened)?;
            infer(b, h_b, d, opened, n("ty"))
        }
        "np-infer-nat" | "np-infer-string" => {
            let (slot, us) = (n("slot"), n("us"));
            let string = match expr(n("e"))? {
                ExprNode::Nat { digits } if row.rule == "np-infer-nat" => {
                    require(
                        hash::nat_words(digits) <= u64::from(hash::NAT_MAX_WORDS),
                        "np-infer-nat has a literal out of bounds",
                    )?;
                    0
                }
                ExprNode::Str { .. } if row.rule == "np-infer-string" => 1,
                _ => return shape(false),
            };
            shape(*expr(n("ty"))? == ExprNode::Const { slot, levels: us })?;
            shape(la_len(us)? == 0)?;
            s.np(NpFact::NpLit(block, first, string, slot))
        }
        "np-infer-spine-nil" => require(
            stores.expression_arrays.get(n("args"))?.len <= n("j"),
            "np-infer-spine-nil has arguments left",
        ),
        "np-infer-spine-cons" => {
            let [h_a, h_r] = below(row, ["h_a", "h_r"])?;
            let [b, d, ty, args, j, dom, body, a, ta, opened] = [
                "b", "d", "ty", "args", "j", "dom", "body", "a", "ta", "opened",
            ]
            .map(n);
            shape(*expr(ty)? == ExprNode::Pi { domain: dom, body })?;
            s.premise(Fact::Get(args, j, a))?;
            infer(b, h_a, d, a, ta)?;
            cmp_at(b, d, ta, dom)?;
            inst1(body, a, opened)?;
            s.np(NpFact::NpSpine(
                block,
                first,
                b,
                h_r,
                d,
                opened,
                args,
                natural(j + 1)?,
            ))
        }
        "np-infer-hr-refl" => Ok(()),
        "np-infer-hr-beta" => {
            let [e2, l, t, body, a] = ["e2", "l", "t", "body", "a"].map(n);
            shape(
                *expr(n("e"))?
                    == ExprNode::App {
                        function: l,
                        argument: a,
                    },
            )?;
            shape(*expr(l)? == ExprNode::Lam { domain: t, body })?;
            inst1(body, a, e2)
        }
        "np-infer-hr-zeta" => {
            let [e2, t, v, body] = ["e2", "t", "v", "body"].map(n);
            shape(
                *expr(n("e"))?
                    == ExprNode::Let {
                        ty: t,
                        value: v,
                        body,
                    },
            )?;
            inst1(body, v, e2)
        }
        "np-infer-hr-app" => {
            let [h_f] = below(row, ["h_f"])?;
            let [f, g, a] = ["f", "g", "a"].map(n);
            shape(
                *expr(n("e"))?
                    == ExprNode::App {
                        function: f,
                        argument: a,
                    },
            )?;
            shape(
                *expr(n("e2"))?
                    == ExprNode::App {
                        function: g,
                        argument: a,
                    },
            )?;
            s.np(NpFact::NpHR(h_f, f, g))
        }
        "np-infer-hr-trans" => {
            let [h_1, h_2] = below(row, ["h_1", "h_2"])?;
            s.np(NpFact::NpHR(h_1, n("e"), n("m")))?;
            s.np(NpFact::NpHR(h_2, n("m"), n("e2")))
        }
        "np-infer-inert-sort"
        | "np-infer-inert-pi"
        | "np-infer-inert-lam"
        | "np-infer-rigid-pi" => {
            let ok = match expr(n("e"))? {
                ExprNode::Sort { .. } => row.rule == "np-infer-inert-sort",
                ExprNode::Pi { .. } => row.rule.ends_with("-pi"),
                ExprNode::Lam { .. } => row.rule == "np-infer-inert-lam",
                _ => false,
            };
            shape(ok)?;
            head(s, row)
        }
        "np-infer-inert-fvar" | "np-infer-rigid-fvar" => {
            let head_e = n("head");
            s.premise(Fact::Spine(n("e"), head_e, n("args")))?;
            shape(matches!(*expr(head_e)?, ExprNode::Fvar { .. }))?;
            head(s, row)
        }
        "np-infer-inert-family" | "np-infer-inert-const" | "np-infer-rigid-family" => {
            let [head_e, slot, us] = ["head", "c", "us"].map(n);
            s.premise(Fact::Spine(n("e"), head_e, n("args")))?;
            shape(*expr(head_e)? == ExprNode::Const { slot, levels: us })?;
            let fam = u64::from(row.rule != "np-infer-inert-const");
            s.np(NpFact::NpStage(block, first, n("s"), slot, fam))?;
            head(s, row)
        }
        "np-infer-hn" => {
            let [h_r] = below(row, ["h_r"])?;
            let [stage, ps, e, nf] = ["s", "ps", "e", "nf"].map(n);
            s.np(NpFact::NpHR(h_r, e, nf))?;
            s.np(NpFact::NpInert(block, first, stage, ps, nf))
        }
        "np-infer-def-stop" => {
            let stage = bundle(row)?;
            let [h_r] = below(row, ["h_r"])?;
            s.np(NpFact::NpHR(h_r, n("e"), n("nf")))?;
            s.np(NpFact::NpRigid(block, first, stage, n("ps"), n("nf")))
        }
        "np-infer-def-delta" => {
            let view = bundle(row)?;
            let [h_r, h_n] = below(row, ["h_r", "h_n"])?;
            let [b, count, m, head_e, slot, us, args, lvl, arity, ty_c, value, unfolded, next] = [
                "b", "n", "m", "head", "c", "us", "args", "lvl", "arity", "type", "value",
                "unfolded", "next",
            ]
            .map(n);
            require(count > 0, "np-infer-def-delta concludes a path of no steps")?;
            s.np(NpFact::NpHR(h_r, n("e"), m))?;
            shape(*expr(head_e)? == ExprNode::Const { slot, levels: us })?;
            s.premise(Fact::Apps(head_e, args, m))?;
            require(lvl <= view, "np-infer-def-delta reads a later view")?;
            s.np(NpFact::NpViewDefn(
                block, first, lvl, slot, arity, ty_c, value,
            ))?;
            shape(la_len(us)? == arity)?;
            s.np(NpFact::NpLInst(value, us, unfolded))?;
            s.premise(Fact::Apps(unfolded, args, next))?;
            s.np(NpFact::NpDef(
                block,
                first,
                b,
                h_n,
                count - 1,
                next,
                n("nf"),
            ))
        }
        "np-infer-norm-hn" => {
            let stage = bundle(row)?;
            let [h_n] = below(row, ["h_n"])?;
            hn(stage, n("ps"), h_n, n("e"), n("nf"))
        }
        "np-infer-norm-def" => {
            let [h_d] = below(row, ["h_d"])?;
            let count = n("n");
            require(
                count <= 4096,
                "np-infer-norm-def exceeds the normalization limit",
            )?;
            s.np(NpFact::NpDef(
                block,
                first,
                n("b"),
                h_d,
                count,
                n("e"),
                n("nf"),
            ))
        }
        "np-infer-nph-sort" => shape(matches!(*expr(n("e"))?, ExprNode::Sort { .. })),
        "np-infer-nph-pi" => shape(matches!(*expr(n("e"))?, ExprNode::Pi { .. })),
        "np-infer-nph-lit" => shape(matches!(
            *expr(n("e"))?,
            ExprNode::Nat { .. } | ExprNode::Str { .. }
        )),
        "np-infer-nph-fvar" => {
            let t = n("t");
            shape(
                *expr(n("e"))?
                    == ExprNode::Fvar {
                        level: n("i"),
                        ty: t,
                    },
            )?;
            s.np(NpFact::NpEndsSort(t, n("res")))
        }
        "np-infer-nph-bvar" => shape(matches!(*expr(n("e"))?, ExprNode::Bvar { .. })),
        "np-infer-nph-proj" => shape(matches!(*expr(n("e"))?, ExprNode::Proj { .. })),
        "np-infer-nph-const" => {
            let view = bundle(row)?;
            let [slot, us, lvl, arity, ty_c, ends] =
                ["c", "us", "lvl", "arity", "type", "ends"].map(n);
            shape(*expr(n("e"))? == ExprNode::Const { slot, levels: us })?;
            require(lvl <= view, "np-infer-nph-const reads a later view")?;
            s.np(NpFact::NpViewAny(block, first, lvl, slot, arity, ty_c))?;
            s.np(NpFact::NpEndsSort(ty_c, ends))?;
            // `us.length == arity && endsInSort type`, computed arithmetically.
            require(
                n("res") == u64::from(la_len(us)? == arity) * ends,
                "np-infer-nph-const computes another result",
            )
        }
        "np-infer-nph-app" | "np-infer-nph-lam" | "np-infer-nph-let" => {
            let child = match (row.rule.as_str(), expr(n("e"))?) {
                ("np-infer-nph-app", &ExprNode::App { function, argument })
                    if function == n("f") && argument == n("a") =>
                {
                    function
                }
                ("np-infer-nph-lam", &ExprNode::Lam { domain, body })
                    if domain == n("t") && body == n("body") =>
                {
                    body
                }
                ("np-infer-nph-let", &ExprNode::Let { ty, value, body })
                    if ty == n("t") && value == n("v") && body == n("body") =>
                {
                    body
                }
                _ => return shape(false),
            };
            s.np(NpFact::NpNonProof(block, first, n("b"), child, n("res")))
        }
        "np-infer-ends-sort" => shape(matches!(*expr(n("e"))?, ExprNode::Sort { .. })),
        "np-infer-ends-pi" => {
            let body = n("body");
            shape(
                *expr(n("e"))?
                    == ExprNode::Pi {
                        domain: n("t"),
                        body,
                    },
            )?;
            s.np(NpFact::NpEndsSort(body, n("res")))
        }
        "np-infer-ends-other" => shape(!matches!(
            *expr(n("e"))?,
            ExprNode::Sort { .. } | ExprNode::Pi { .. }
        )),
        _ => Err(Error(format!("unsupported infer rule {}", row.rule))),
    }
}

/// The common part of the inert and rigid rows: the preimage guard, and `NpLBB(e, 0)` for
/// `EncodedRigid`.
fn head(s: &Structural, row: &RuleInstance) -> Result<()> {
    let e = number(&row.fields, "e");
    guard(s, row, e, number(&row.fields, "ps"))?;
    if row.rule.starts_with("np-infer-rigid-") {
        // `e.looseBVarsBounded 0 = true` (`NestedPublicNormalization.lean:40`).
        s.np(NpFact::NpLBB(e, 0))?;
    }
    Ok(())
}
