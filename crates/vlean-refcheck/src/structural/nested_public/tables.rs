//! Replay of the `tables` rules of the nested public certificate (`docs/nested-public/tables.md`).

use vlean_cert::{ArrayNode, ExprNode, RuleInstance};

use super::recursor::{Row, CTOR_VIEW};
use super::NpFact;
use crate::structural::{Fact, Structural};
use crate::{require, Error, Result, Stores};

/// The fact a `tables` row concludes.
pub(super) fn conclusion(row: &RuleInstance) -> Option<NpFact> {
    let w = Row(row);
    let n = |name| w.n(name);
    let [b, f] = w.key();
    Some(match row.rule.as_str() {
        "np-tables-tables-nil" => NpFact::NpTables(b, f, n("h_k"), n("h_n_tbls")),
        "np-tables-tables-struct"
        | "np-tables-tables-skip-index"
        | "np-tables-tables-skip-ctors" => NpFact::NpTables(b, f, n("t"), n("i")),
        "np-tables-pb-step" => NpFact::NpProjBodies(
            b,
            f,
            n("struct_c"),
            n("vs"),
            n("k"),
            n("i"),
            n("rest"),
            n("tb"),
        ),
        "np-tables-pb-nil" => {
            NpFact::NpProjBodies(b, f, n("struct_c"), n("vs"), 0, n("i"), n("rest"), n("tb"))
        }
        "np-tables-proj" => NpFact::NpProj(b, f, n("tb")),
        "np-tables-projbody-nil" => NpFact::NpProjBody(b, f, n("tb"), 0),
        "np-tables-projbody-step" => NpFact::NpProjBody(b, f, n("tb"), n("i").checked_add(1)?),
        "np-tables-projall-nil" => NpFact::NpProjAll(b, f, 0),
        "np-tables-projall-step" => NpFact::NpProjAll(b, f, n("tb").checked_add(1)?),
        "np-tables-done" => NpFact::NpTablesDone(b, f),
        rule if rule.starts_with("np-tables-res-") => NpFact::NpRes(b, f, n("lvl"), n("e")),
        _ => return None,
    })
}

/// Check an unranked `tables` row.
pub(super) fn validate(s: &Structural, row: &RuleInstance, stores: &Stores<'_>) -> Result<()> {
    let w = Row(row);
    let n = |name| w.n(name);
    let [b, f] = w.key();
    let np = |fact| s.np(fact);
    let rule = row.rule.as_str();
    let shape = |ok: bool| require(ok, &format!("{rule} shape mismatch"));
    let expr = |id| stores.expressions.get(id).map(|e| &e.node);
    let mem = |t| {
        w.fact(
            "NpMem",
            &[t],
            "m_",
            &["slot", "n_idx", "n_ctors", "ty", "ty_r"],
        )
    };
    // `NpViewAny` at a level `vl ≤ lvl`.
    let view_any = |lvl: u64, slot| -> Result<()> {
        require(n("vl") <= lvl, &format!("{rule} reads a later view"))?;
        np(NpFact::NpViewAny(b, f, n("vl"), slot, n("arity"), n("vty")))
    };
    let res = |e| np(NpFact::NpRes(b, f, n("lvl"), e));
    match rule {
        "np-tables-tables-nil" | "np-tables-done" => {
            np(w.hdr())?;
            if rule == "np-tables-done" {
                np(NpFact::NpTables(b, f, 0, 0))?;
                np(NpFact::NpProjAll(b, f, n("h_n_tbls")))?;
            }
            Ok(())
        }
        "np-tables-tables-struct" => {
            let (t, i) = (n("t"), n("i"));
            np(w.hdr())?;
            np(mem(t))?;
            require(
                n("m_n_ctors") == 1 && n("m_n_idx") == 0,
                "np-tables-tables-struct member is not structure-like",
            )?;
            let (c_slot, c_nf, n_p) = (n("c_slot"), n("c_nf"), n("h_n_p"));
            np(NpFact::NpCtorE(
                b,
                f,
                t,
                0,
                c_slot,
                c_nf,
                n("c_ty"),
                n("c_ty_r"),
            ))?;
            np(NpFact::NpTbl(b, f, i, t, c_slot, c_nf))?;
            np(NpFact::NpStrip(n("c_ty_r"), n_p, n("pre"), n("r")))?;
            shape(stores.expression_arrays.get(n("ps"))?.len == n_p)?;
            np(NpFact::NpBvarSeq(n("ps"), n_p + 1))?;
            s.premise(Fact::ArrayReverse(n("ps"), n("vs")))?;
            np(NpFact::NpProjBodies(
                b,
                f,
                n("m_slot"),
                n("vs"),
                c_nf,
                0,
                n("r"),
                i,
            ))?;
            np(NpFact::NpTables(b, f, t + 1, i + 1))
        }
        "np-tables-tables-skip-index" | "np-tables-tables-skip-ctors" => {
            let (t, i) = (n("t"), n("i"));
            np(mem(t))?;
            if rule == "np-tables-tables-skip-index" {
                require(
                    n("m_n_ctors") == 1 && n("m_n_idx") != 0,
                    "np-tables-tables-skip-index member is structure-like",
                )?;
            } else {
                require(
                    n("m_n_ctors") != 1,
                    "np-tables-tables-skip-ctors member has one constructor",
                )?;
            }
            np(NpFact::NpTables(b, f, t + 1, i))
        }
        "np-tables-pb-step" => {
            let (t, i, k, tb) = (n("struct_c"), n("i"), n("k"), n("tb"));
            shape(
                *expr(n("rest"))?
                    == ExprNode::Pi {
                        domain: n("fdom"),
                        body: n("body"),
                    },
            )?;
            shape(*expr(n("b0"))? == ExprNode::Bvar { index: 0 })?;
            shape(
                *expr(n("p"))?
                    == ExprNode::Proj {
                        structure: t,
                        index: i,
                        target: n("b0"),
                    },
            )?;
            let array = |name| stores.expression_arrays.get(n(name)).map(|a| &a.node);
            shape(*array("nil")? == ArrayNode::Nil)?;
            shape(
                *array("one")?
                    == ArrayNode::Snoc {
                        prefix: n("nil"),
                        entry: n("p"),
                    },
            )?;
            s.premise(Fact::Concat(n("one"), n("vs"), n("vs2")))?;
            let k = k
                .checked_sub(1)
                .ok_or_else(|| Error(format!("{rule} at no field")))?;
            np(NpFact::NpProjBodies(
                b,
                f,
                t,
                n("vs2"),
                k,
                i + 1,
                n("body"),
                tb,
            ))?;
            np(NpFact::NpInstLift(n("fdom"), n("vs"), 0, n("bd")))?;
            np(NpFact::NpTblBody(b, f, tb, i, n("bd")))
        }
        "np-tables-pb-nil" => np(NpFact::NpTbl(b, f, n("tb"), n("member"), n("ctor"), n("i"))),
        "np-tables-proj" => {
            let tb = n("tb");
            np(NpFact::NpTbl(b, f, tb, n("member"), n("ctor"), n("nf")))?;
            np(mem(n("member")))?;
            view_any(CTOR_VIEW, n("m_slot"))?;
            np(NpFact::NpProjBody(b, f, tb, n("nf")))
        }
        "np-tables-projbody-nil" | "np-tables-projall-nil" => Ok(()),
        "np-tables-projbody-step" => {
            let (tb, i, body) = (n("tb"), n("i"), n("body"));
            np(w.hdr())?;
            np(NpFact::NpProjBody(b, f, tb, i))?;
            np(NpFact::NpTblBody(b, f, tb, i, body))?;
            let node = stores.expressions.get(body)?;
            require(
                node.fvb == 0,
                "np-tables-projbody-step body has a free variable",
            )?;
            np(NpFact::NpLpLow(body, n("h_large")))?;
            require(
                node.lpb <= n("h_nu") + n("h_large"),
                "np-tables-projbody-step body has an undefined universe parameter",
            )?;
            require(
                node.lbr <= n("h_n_p") + 1,
                "np-tables-projbody-step body has a loose bound variable past the subject",
            )?;
            np(NpFact::NpRes(b, f, CTOR_VIEW, body))
        }
        "np-tables-projall-step" => {
            let tb = n("tb");
            np(NpFact::NpProjAll(b, f, tb))?;
            np(NpFact::NpProj(b, f, tb))
        }
        "np-tables-res-sort" => shape(matches!(expr(n("e"))?, ExprNode::Sort { .. })),
        "np-tables-res-bvar" => shape(matches!(expr(n("e"))?, ExprNode::Bvar { .. })),
        "np-tables-res-const" => {
            let ExprNode::Const { slot, .. } = *expr(n("e"))? else {
                return shape(false);
            };
            view_any(n("lvl"), slot)
        }
        "np-tables-res-app" | "np-tables-res-pi" | "np-tables-res-lam" => {
            let (a, c) = (n("a"), n("b"));
            let node = match rule {
                "np-tables-res-app" => ExprNode::App {
                    function: a,
                    argument: c,
                },
                "np-tables-res-pi" => ExprNode::Pi { domain: a, body: c },
                _ => ExprNode::Lam { domain: a, body: c },
            };
            shape(*expr(n("e"))? == node)?;
            res(a)?;
            res(c)
        }
        "np-tables-res-let" => {
            let (t, v, c) = (n("t"), n("v"), n("b"));
            shape(
                *expr(n("e"))?
                    == ExprNode::Let {
                        ty: t,
                        value: v,
                        body: c,
                    },
            )?;
            res(t)?;
            res(v)?;
            res(c)
        }
        "np-tables-res-proj" => {
            let x = n("x");
            let ExprNode::Proj {
                structure, target, ..
            } = *expr(n("e"))?
            else {
                return shape(false);
            };
            shape(target == x)?;
            view_any(n("lvl"), structure)?;
            res(x)
        }
        "np-tables-res-nat" | "np-tables-res-str" => {
            let nat = rule == "np-tables-res-nat";
            let node = expr(n("e"))?;
            shape(if nat {
                matches!(node, ExprNode::Nat { .. })
            } else {
                matches!(node, ExprNode::Str { .. })
            })?;
            np(NpFact::NpLit(b, f, u64::from(!nat), n("slot")))
        }
        _ => Err(Error(format!("unsupported tables rule {rule}"))),
    }
}
