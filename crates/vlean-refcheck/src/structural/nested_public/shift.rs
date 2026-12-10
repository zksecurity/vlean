//! Replay of the `shift` rules of the nested public certificate (`docs/nested-public/shift.md`).

use vlean_cert::{ExprNode, RuleInstance};

use super::NpFact;
use crate::structural::Structural;
use crate::{natural, number, require, Error, Result, Stores};

/// The fact a `shift` row concludes.
pub(super) fn conclusion(row: &RuleInstance) -> Option<NpFact> {
    let n = |name| number(&row.fields, name);
    Some(match row.rule.as_str() {
        "np-shift-inst1-skip" => NpFact::NpInst1(n("e"), n("v"), n("d"), n("e")),
        "np-shift-inst1-eq" => NpFact::NpInst1(n("e"), n("v"), n("d"), n("v")),
        "np-shift-inst1-gt"
        | "np-shift-inst1-app"
        | "np-shift-inst1-lam"
        | "np-shift-inst1-pi"
        | "np-shift-inst1-let"
        | "np-shift-inst1-proj" => NpFact::NpInst1(n("e"), n("v"), n("d"), n("out")),
        _ => return None,
    })
}

/// Check an unranked `shift` row: the case of `Expr.instantiate1` (con-leche
/// `Kernel/ExprOps.lean:28–40`) that the rule names.
pub(super) fn validate(s: &Structural, row: &RuleInstance, stores: &Stores<'_>) -> Result<()> {
    let n = |name| number(&row.fields, name);
    let expr = |name| stores.expressions.get(n(name)).map(|e| &e.node);
    let (v, d) = (n("v"), n("d"));
    let inst1 = |e, out, d| s.np(NpFact::NpInst1(e, v, d, out));
    let shape = |ok: bool| require(ok, &format!("{} shape mismatch", row.rule));
    match row.rule.as_str() {
        "np-shift-inst1-skip" => require(
            stores.expressions.get(n("e"))?.lbr <= d,
            "np-shift-inst1-skip has a loose bound variable at or above d",
        ),
        "np-shift-inst1-eq" => shape(*expr("e")? == ExprNode::Bvar { index: d }),
        "np-shift-inst1-gt" => {
            let i = n("i");
            shape(*expr("e")? == ExprNode::Bvar { index: i } && i > d)?;
            shape(*expr("out")? == ExprNode::Bvar { index: i - 1 })
        }
        "np-shift-inst1-app" => {
            let [f, a, f2, a2] = ["f", "a", "f_prime", "a_prime"].map(n);
            shape(
                *expr("e")?
                    == ExprNode::App {
                        function: f,
                        argument: a,
                    },
            )?;
            shape(
                *expr("out")?
                    == ExprNode::App {
                        function: f2,
                        argument: a2,
                    },
            )?;
            inst1(f, f2, d)?;
            inst1(a, a2, d)
        }
        "np-shift-inst1-lam" | "np-shift-inst1-pi" => {
            let [t, b, t2, b2] = ["t", "b", "t_prime", "b_prime"].map(n);
            let (node, image) = if row.rule == "np-shift-inst1-lam" {
                (
                    ExprNode::Lam { domain: t, body: b },
                    ExprNode::Lam {
                        domain: t2,
                        body: b2,
                    },
                )
            } else {
                (
                    ExprNode::Pi { domain: t, body: b },
                    ExprNode::Pi {
                        domain: t2,
                        body: b2,
                    },
                )
            };
            shape(*expr("e")? == node && *expr("out")? == image)?;
            inst1(t, t2, d)?;
            inst1(b, b2, natural(d + 1)?)
        }
        "np-shift-inst1-let" => {
            let [t, x, b, t2, x2, b2] = ["t", "x", "b", "t_prime", "x_prime", "b_prime"].map(n);
            shape(
                *expr("e")?
                    == ExprNode::Let {
                        ty: t,
                        value: x,
                        body: b,
                    },
            )?;
            shape(
                *expr("out")?
                    == ExprNode::Let {
                        ty: t2,
                        value: x2,
                        body: b2,
                    },
            )?;
            inst1(t, t2, d)?;
            inst1(x, x2, d)?;
            inst1(b, b2, natural(d + 1)?)
        }
        "np-shift-inst1-proj" => {
            let (t, t2) = (n("t"), n("t_prime"));
            let ExprNode::Proj {
                structure,
                index,
                target,
            } = *expr("e")?
            else {
                return shape(false);
            };
            shape(target == t)?;
            shape(
                *expr("out")?
                    == ExprNode::Proj {
                        structure,
                        index,
                        target: t2,
                    },
            )?;
            inst1(t, t2, d)
        }
        _ => Err(Error(format!("unsupported shift rule {}", row.rule))),
    }
}
