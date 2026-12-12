//! Replay of the `compare` rules of the nested public certificate (`docs/nested-public/compare.md`).

use vlean_cert::{ArrayNode, ExprNode, LevelNode, RuleInstance};

use super::infer::{below, bundle};
use super::NpFact;
use crate::structural::{Fact, Structural};
use crate::{natural, number, require, Error, Result, Stores};

/// The bound on a comparison derivation and on a `λ` telescope (`comparisonLimit`).
const COMPARISON_LIMIT: u64 = 4096;

/// The fact a `compare` row concludes.
pub(super) fn conclusion(row: &RuleInstance) -> Option<NpFact> {
    let n = |name| number(&row.fields, name);
    let block = || n("block");
    let first = || n("first");
    Some(match row.rule.as_str() {
        "np-compare-cmp-scalar" | "np-compare-cmp-pi" => NpFact::NpCmp(
            block(),
            first(),
            n("b"),
            n("h"),
            n("fuel"),
            n("d"),
            n("x"),
            n("y"),
        ),
        "np-compare-tele-next" | "np-compare-tele-last" => NpFact::NpTele(
            block(),
            first(),
            n("b"),
            n("h"),
            n("fuel"),
            n("d"),
            n("fvs"),
            n("a"),
            n("x"),
            n("a2"),
            n("y"),
        ),
        "np-compare-scalar-levels"
        | "np-compare-scalar-head-left"
        | "np-compare-scalar-head-right" => {
            NpFact::NpScalar(block(), first(), n("b"), n("h"), n("x"), n("y"))
        }
        "np-compare-scalar-wrapper" | "np-compare-scalar-wrapper-alias" => {
            NpFact::NpScalar(block(), first(), n("b"), n("h"), n("type"), n("wrapped"))
        }
        "np-compare-scalar-wrapper-rev" | "np-compare-scalar-wrapper-alias-rev" => {
            NpFact::NpScalar(block(), first(), n("b"), n("h"), n("wrapped"), n("type"))
        }
        "np-compare-scalar-alias" => {
            NpFact::NpScalar(block(), first(), n("b"), n("h"), n("cnst"), n("type"))
        }
        "np-compare-scalar-alias-rev" => {
            NpFact::NpScalar(block(), first(), n("b"), n("h"), n("type"), n("cnst"))
        }
        "np-compare-ls-refl" => NpFact::NpLS(n("e"), n("e")),
        "np-compare-ls-sort" | "np-compare-ls-pi" => NpFact::NpLS(n("x"), n("y")),
        "np-compare-at" => NpFact::NpCmpAt(block(), first(), n("b"), n("d"), n("x"), n("y")),
        "np-compare-stream-cmp" | "np-compare-stream-lam" => {
            NpFact::NpStream(block(), first(), n("b"), n("h"), n("d"), n("x"), n("y"))
        }
        "np-compare-lam-peel" => NpFact::NpLamTele(
            block(),
            first(),
            n("b"),
            n("h"),
            n("n"),
            n("d"),
            n("fvs"),
            n("t1"),
            n("x"),
            n("t2"),
            n("y"),
        ),
        "np-compare-lam-stop" => NpFact::NpLamTele(
            block(),
            first(),
            n("b"),
            n("h"),
            0,
            n("d"),
            n("fvs"),
            n("t1"),
            n("x"),
            n("t2"),
            n("y"),
        ),
        _ => return None,
    })
}

/// Check an unranked `compare` row: the constructor or disjunct the rule names.
pub(super) fn validate(s: &Structural, row: &RuleInstance, stores: &Stores<'_>) -> Result<()> {
    let n = |name| number(&row.fields, name);
    let expr = |id| stores.expressions.get(id).map(|e| &e.node);
    let shape = |ok: bool| require(ok, &format!("{} shape mismatch", row.rule));
    // The key of a keyed row; `NpLS` never reads it.
    let (block, first) = if row.fields.contains_key("block") {
        (n("block"), n("first"))
    } else {
        (0, 0)
    };
    let pi = |e, a, b| -> Result<()> { shape(*expr(e)? == ExprNode::Pi { domain: a, body: b }) };
    let lam = |e, a, b| -> Result<()> { shape(*expr(e)? == ExprNode::Lam { domain: a, body: b }) };
    let empty =
        |id| -> Result<()> { shape(stores.expression_arrays.get(id)?.node == ArrayNode::Nil) };
    let inst_l = |e, vs, out| s.np(NpFact::NpInstL(e, vs, 0, out));
    let rigid = |stage, ty| s.np(NpFact::NpRigid(block, first, stage, n("ps"), ty));
    // `.fvar d (t.instantiateList fvs) :: fvs` with `t` opened as `opened`.
    let open_cons = |t, fvs| -> Result<u64> {
        let [d, opened, fv, nil, one, out] =
            ["d", "opened", "fv", "nil", "one", "fvs_prime"].map(n);
        inst_l(t, fvs, opened)?;
        shape(
            *expr(fv)?
                == ExprNode::Fvar {
                    level: d,
                    ty: opened,
                },
        )?;
        empty(nil)?;
        shape(
            stores.expression_arrays.get(one)?.node
                == ArrayNode::Snoc {
                    prefix: nil,
                    entry: fv,
                },
        )?;
        s.premise(Fact::Concat(one, fvs, out))?;
        Ok(out)
    };
    let terminal = |x, y, both: fn(&ExprNode) -> bool| -> Result<()> {
        require(
            !(both(expr(x)?) && both(expr(y)?)),
            &format!("{} is not terminal", row.rule),
        )
    };
    match row.rule.as_str() {
        "np-compare-cmp-scalar" => {
            let [h_s] = below(row, ["h_s"])?;
            s.np(NpFact::NpScalar(block, first, n("b"), h_s, n("x"), n("y")))
        }
        "np-compare-cmp-pi" => {
            let [h_t] = below(row, ["h_t"])?;
            let [fuel, a, bx, a2, by, nil] = ["fuel", "a", "bx", "a2", "by", "nil"].map(n);
            require(fuel > 0, "np-compare-cmp-pi has no fuel")?;
            pi(n("x"), a, bx)?;
            pi(n("y"), a2, by)?;
            empty(nil)?;
            s.np(NpFact::NpTele(
                block,
                first,
                n("b"),
                h_t,
                fuel - 1,
                n("d"),
                nil,
                a,
                bx,
                a2,
                by,
            ))
        }
        "np-compare-tele-next" | "np-compare-tele-last" => {
            let next = row.rule == "np-compare-tele-next";
            let heights = below(row, ["h_d", if next { "h_r" } else { "h_b" }])?;
            let [b, fuel, d, fvs, a, x, a2, y, left] =
                ["b", "fuel", "d", "fvs", "a", "x", "a2", "y", "left"].map(n);
            inst_l(a, fvs, left)?;
            let out = open_cons(a2, fvs)?;
            s.np(NpFact::NpCmp(
                block,
                first,
                b,
                heights[0],
                fuel,
                d,
                left,
                n("opened"),
            ))?;
            let deeper = natural(d + 1)?;
            if next {
                require(fuel > 0, "np-compare-tele-next has no fuel")?;
                let [t, bx, t2, by] = ["t", "bx", "t2", "by"].map(n);
                pi(x, t, bx)?;
                pi(y, t2, by)?;
                s.np(NpFact::NpTele(
                    block,
                    first,
                    b,
                    heights[1],
                    fuel - 1,
                    deeper,
                    out,
                    t,
                    bx,
                    t2,
                    by,
                ))
            } else {
                terminal(x, y, |e| matches!(e, ExprNode::Pi { .. }))?;
                let (ox, oy) = (n("ox"), n("oy"));
                inst_l(x, out, ox)?;
                inst_l(y, out, oy)?;
                s.np(NpFact::NpCmp(
                    block, first, b, heights[1], fuel, deeper, ox, oy,
                ))
            }
        }
        "np-compare-scalar-levels" => s.np(NpFact::NpLS(n("x"), n("y"))),
        "np-compare-scalar-wrapper"
        | "np-compare-scalar-wrapper-rev"
        | "np-compare-scalar-wrapper-alias"
        | "np-compare-scalar-wrapper-alias-rev" => {
            let stage = bundle(row)?;
            let [ty, value, slot, us, nil, level, head, partial, wrapped] = [
                "type", "value", "c", "us", "nil", "level", "head", "partial", "wrapped",
            ]
            .map(n);
            let [lvl, cty, cvalue, a, pb, bb, sv, v, su, pu, inner, second, b1] = [
                "lvl", "ctype", "cvalue", "a", "pb", "bb", "sv", "v", "su", "pu", "inner",
                "second", "b1",
            ]
            .map(n);
            shape(
                *expr(wrapped)?
                    == ExprNode::App {
                        function: partial,
                        argument: value,
                    },
            )?;
            shape(
                *expr(partial)?
                    == ExprNode::App {
                        function: head,
                        argument: ty,
                    },
            )?;
            shape(*expr(head)? == ExprNode::Const { slot, levels: us })?;
            shape(
                stores.level_arrays.get(us)?.node
                    == ArrayNode::Snoc {
                        prefix: nil,
                        entry: level,
                    },
            )?;
            shape(stores.level_arrays.get(nil)?.node == ArrayNode::Nil)?;
            require(lvl <= stage, &format!("{} reads a later view", row.rule))?;
            s.np(NpFact::NpViewDefn(block, first, lvl, slot, 1, cty, cvalue))?;
            lam(cvalue, su, inner)?;
            shape(*expr(su)? == ExprNode::Sort { level: pu })?;
            shape(stores.levels.get(pu)?.node == LevelNode::Param { index: 0 })?;
            lam(inner, second, b1)?;
            shape(*expr(b1)? == ExprNode::Bvar { index: 1 })?;
            pi(cty, a, pb)?;
            pi(pb, bb, sv)?;
            shape(*expr(sv)? == ExprNode::Sort { level: v })?;
            if row.rule.starts_with("np-compare-scalar-wrapper-alias") {
                let [slot, lvl, cty, u, body] =
                    ["alias", "alias_lvl", "alias_type", "alias_sort", "body"].map(n);
                shape(*expr(ty)? == ExprNode::Const { slot, levels: nil })?;
                require(lvl <= stage, &format!("{} reads a later view", row.rule))?;
                s.np(NpFact::NpViewDefn(block, first, lvl, slot, 0, cty, body))?;
                shape(*expr(cty)? == ExprNode::Sort { level: u })?;
                rigid(stage, body)
            } else {
                rigid(stage, ty)
            }
        }
        "np-compare-scalar-alias" | "np-compare-scalar-alias-rev" => {
            let stage = bundle(row)?;
            let [ty, slot, nil, cnst, lvl, cty, u] =
                ["type", "c", "nil", "cnst", "lvl", "ctype", "u"].map(n);
            shape(*expr(cnst)? == ExprNode::Const { slot, levels: nil })?;
            shape(stores.level_arrays.get(nil)?.node == ArrayNode::Nil)?;
            require(lvl <= stage, &format!("{} reads a later view", row.rule))?;
            s.np(NpFact::NpViewDefn(block, first, lvl, slot, 0, cty, ty))?;
            shape(*expr(cty)? == ExprNode::Sort { level: u })?;
            rigid(stage, ty)
        }
        "np-compare-scalar-head-left" | "np-compare-scalar-head-right" => {
            let stage = bundle(row)?;
            let [h_x, h_y] = below(row, ["h_x", "h_y"])?;
            let [x, y, ty] = ["x", "y", "type"].map(n);
            rigid(stage, ty)?;
            s.np(NpFact::NpHR(h_x, x, ty))?;
            s.np(NpFact::NpHR(h_y, y, ty))?;
            // One arm of `Bool.or`: `true || _` reads `nonProofHead a = true`; `false || b` reads
            // `nonProofHead a = false` and `nonProofHead b = true`.
            if row.rule == "np-compare-scalar-head-right" {
                s.np(NpFact::NpNonProof(block, first, n("b"), x, 0))?;
                s.np(NpFact::NpNonProof(block, first, n("b"), y, 1))
            } else {
                s.np(NpFact::NpNonProof(block, first, n("b"), x, 1))
            }
        }
        "np-compare-ls-refl" => Ok(()),
        "np-compare-ls-sort" => {
            let (u, v) = (n("u"), n("v"));
            shape(*expr(n("x"))? == ExprNode::Sort { level: u })?;
            shape(*expr(n("y"))? == ExprNode::Sort { level: v })?;
            s.np(NpFact::ClEq(u, v, 2))
        }
        "np-compare-ls-pi" => {
            let [a, bx, a2, by] = ["a", "bx", "a2", "by"].map(n);
            pi(n("x"), a, bx)?;
            pi(n("y"), a2, by)?;
            s.np(NpFact::NpLS(a, a2))?;
            s.np(NpFact::NpLS(bx, by))
        }
        "np-compare-at" => {
            let fuel = n("fuel");
            require(
                fuel <= COMPARISON_LIMIT,
                "np-compare-at exceeds the comparison limit",
            )?;
            s.np(NpFact::NpCmp(
                block,
                first,
                n("b"),
                n("h_c"),
                fuel,
                n("d"),
                n("x"),
                n("y"),
            ))
        }
        "np-compare-stream-cmp" => s.np(NpFact::NpCmpAt(
            block,
            first,
            n("b"),
            n("d"),
            n("x"),
            n("y"),
        )),
        "np-compare-stream-lam" => {
            let [h_l] = below(row, ["h_l"])?;
            let [count, t, xb, t2, yb, nil] = ["n", "t", "xb", "t2", "yb", "nil"].map(n);
            require(
                count <= COMPARISON_LIMIT,
                "np-compare-stream-lam exceeds the comparison limit",
            )?;
            lam(n("x"), t, xb)?;
            lam(n("y"), t2, yb)?;
            empty(nil)?;
            s.np(NpFact::NpLamTele(
                block,
                first,
                n("b"),
                h_l,
                count,
                n("d"),
                nil,
                t,
                xb,
                t2,
                yb,
            ))
        }
        "np-compare-lam-peel" | "np-compare-lam-stop" => {
            let peel = row.rule == "np-compare-lam-peel";
            let [h_next] = below(row, [if peel { "h_r" } else { "h_i" }])?;
            let [b, d, fvs, t1, x, t2, y, left] =
                ["b", "d", "fvs", "t1", "x", "t2", "y", "left"].map(n);
            inst_l(t1, fvs, left)?;
            let out = open_cons(t2, fvs)?;
            s.np(NpFact::NpCmpAt(block, first, b, d, left, n("opened")))?;
            let deeper = natural(d + 1)?;
            if peel {
                let count = n("n");
                require(count > 0, "np-compare-lam-peel peels no binder")?;
                let [a, cx, a2, cy] = ["a", "cx", "a2", "cy"].map(n);
                lam(x, a, cx)?;
                lam(y, a2, cy)?;
                s.np(NpFact::NpLamTele(
                    block,
                    first,
                    b,
                    h_next,
                    count - 1,
                    deeper,
                    out,
                    a,
                    cx,
                    a2,
                    cy,
                ))
            } else {
                terminal(x, y, |e| matches!(e, ExprNode::Lam { .. }))?;
                let body = n("body");
                inst_l(x, out, body)?;
                inst_l(y, out, body)?;
                s.np(NpFact::NpInfer(
                    block,
                    first,
                    b,
                    h_next,
                    deeper,
                    body,
                    n("ty"),
                ))
            }
        }
        _ => Err(Error(format!("unsupported compare rule {}", row.rule))),
    }
}
