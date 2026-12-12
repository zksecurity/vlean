//! Replay of the `tele` rules of the nested public certificate (`docs/nested-public/tele.md`).

use vlean_cert::{ArrayNode, ExprNode, Id, LevelNode, RuleInstance};

use super::NpFact;
use crate::structural::{Fact, Structural};
use crate::{natural, number, require, Error, Result, Stores};

/// The fact a `tele` row concludes.
pub(super) fn conclusion(row: &RuleInstance) -> Option<NpFact> {
    let n = |name| number(&row.fields, name);
    Some(match row.rule.as_str() {
        "np-tele-take-zero" => NpFact::NpTake(n("xs"), 0, n("p")),
        "np-tele-take-nil" | "np-tele-take-cons" => NpFact::NpTake(n("xs"), n("n") + 1, n("p")),
        "np-tele-dropl-zero" => NpFact::NpDropL(n("xs"), 0, n("xs")),
        "np-tele-dropl-nil" | "np-tele-dropl-cons" => NpFact::NpDropL(n("xs"), n("n") + 1, n("ys")),
        "np-tele-strip-zero" => NpFact::NpStrip(n("e"), 0, n("ds"), n("e")),
        "np-tele-strip-step" => NpFact::NpStrip(n("e"), n("k") + 1, n("ds"), n("body")),
        "np-tele-stripl-zero" => NpFact::NpStripL(n("e"), 0, n("ds"), n("e")),
        "np-tele-stripl-step" => NpFact::NpStripL(n("e"), n("k") + 1, n("ds"), n("body")),
        "np-tele-piall-step" => NpFact::NpPiAll(n("e"), n("k") + 1, n("ds"), n("res")),
        "np-tele-piall-stop" => NpFact::NpPiAll(n("e"), 0, n("ds"), n("e")),
        "np-tele-open-zero" => NpFact::NpOpen(n("e"), 0, n("i"), n("fvs"), n("e")),
        "np-tele-open-step" => NpFact::NpOpen(n("e"), n("k") + 1, n("i"), n("fvs"), n("body")),
        "np-tele-instpis-nil" => NpFact::NpInstPis(n("xs"), n("e"), n("e")),
        "np-tele-instpis-step" => NpFact::NpInstPis(n("xs"), n("e"), n("out")),
        "np-tele-pdw-nil" => NpFact::NpPiDomsWith(n("xs"), n("e"), n("ds"), n("e")),
        "np-tele-pdw-step" => NpFact::NpPiDomsWith(n("xs"), n("e"), n("ds"), n("rest")),
        "np-tele-bvarseq-nil" | "np-tele-bvarseq-snoc" => NpFact::NpBvarSeq(n("xs"), n("top")),
        "np-tele-fvarseq-nil" | "np-tele-fvarseq-snoc" => NpFact::NpFvarSeq(n("xs"), n("base")),
        _ => return None,
    })
}

/// Require the array `a` to be `[]`.
pub(crate) fn nil(stores: &Stores<'_>, a: Id, rule: &str) -> Result<()> {
    require(
        stores.expression_arrays.get(a)?.node == ArrayNode::Nil,
        &format!("{rule} expects an empty array"),
    )
}

/// Require `out = x :: tail`: `single = [x]` over the empty array `nil` and
/// `Concat(single, tail) = out`.
pub(crate) fn cons(
    s: &Structural,
    stores: &Stores<'_>,
    [nil_, single, x, tail, out]: [Id; 5],
    rule: &str,
) -> Result<()> {
    nil(stores, nil_, rule)?;
    require(
        stores.expression_arrays.get(single)?.node
            == ArrayNode::Snoc {
                prefix: nil_,
                entry: x,
            },
        &format!("{rule} expects a one-entry array"),
    )?;
    s.premise(Fact::Concat(single, tail, out))
}

/// Check an unranked `tele` row: the case of the function (`docs/nested-public/contract.md` §1.4)
/// that the rule names.
pub(super) fn validate(s: &Structural, row: &RuleInstance, stores: &Stores<'_>) -> Result<()> {
    let n = |name| number(&row.fields, name);
    let rule = row.rule.as_str();
    let expr = |name| stores.expressions.get(n(name)).map(|e| &e.node);
    let shape = |ok: bool| require(ok, &format!("{rule} shape mismatch"));
    match rule {
        "np-tele-take-zero" => nil(stores, n("p"), rule),
        "np-tele-take-nil" => {
            nil(stores, n("xs"), rule)?;
            nil(stores, n("p"), rule)
        }
        "np-tele-take-cons" => {
            let [xs, a, nil_, single, tail, q, p] =
                ["xs", "a", "nil", "single", "tail", "q", "p"].map(n);
            cons(s, stores, [nil_, single, a, tail, xs], rule)?;
            s.np(NpFact::NpTake(tail, n("n"), q))?;
            cons(s, stores, [nil_, single, a, q, p], rule)
        }
        "np-tele-dropl-zero" => Ok(()),
        "np-tele-dropl-nil" => {
            nil(stores, n("xs"), rule)?;
            nil(stores, n("ys"), rule)
        }
        "np-tele-dropl-cons" => {
            let [xs, a, nil_, single, tail, ys] = ["xs", "a", "nil", "single", "tail", "ys"].map(n);
            cons(s, stores, [nil_, single, a, tail, xs], rule)?;
            s.np(NpFact::NpDropL(tail, n("n"), ys))
        }
        "np-tele-strip-zero" | "np-tele-stripl-zero" | "np-tele-piall-stop" => {
            if rule == "np-tele-piall-stop" {
                shape(!matches!(expr("e")?, ExprNode::Pi { .. }))?;
            }
            nil(stores, n("ds"), rule)
        }
        "np-tele-strip-step" | "np-tele-stripl-step" | "np-tele-piall-step" => {
            let [ty, b, bs, nil_, single, ds] = ["ty", "b", "bs", "nil", "single", "ds"].map(n);
            let (fact, node) = match rule {
                "np-tele-strip-step" => (
                    NpFact::NpStrip(b, n("k"), bs, n("body")),
                    ExprNode::Pi {
                        domain: ty,
                        body: b,
                    },
                ),
                "np-tele-stripl-step" => (
                    NpFact::NpStripL(b, n("k"), bs, n("body")),
                    ExprNode::Lam {
                        domain: ty,
                        body: b,
                    },
                ),
                _ => (
                    NpFact::NpPiAll(b, n("k"), bs, n("res")),
                    ExprNode::Pi {
                        domain: ty,
                        body: b,
                    },
                ),
            };
            shape(*expr("e")? == node)?;
            s.np(fact)?;
            cons(s, stores, [nil_, single, ty, bs, ds], rule)
        }
        "np-tele-open-zero" => nil(stores, n("fvs"), rule),
        "np-tele-open-step" => {
            let [i, dom, b, fv, b2, rest, nil_, single, fvs] = [
                "i", "dom", "b", "fv", "b_prime", "rest", "nil", "single", "fvs",
            ]
            .map(n);
            shape(
                *expr("e")?
                    == ExprNode::Pi {
                        domain: dom,
                        body: b,
                    },
            )?;
            shape(*expr("fv")? == ExprNode::Fvar { level: i, ty: dom })?;
            s.np(NpFact::NpInst1(b, fv, 0, b2))?;
            s.np(NpFact::NpOpen(b2, n("k"), i + 1, rest, n("body")))?;
            cons(s, stores, [nil_, single, fv, rest, fvs], rule)
        }
        "np-tele-instpis-nil" => nil(stores, n("xs"), rule),
        "np-tele-instpis-step" => {
            let [xs, a, tail, nil_, single, b, b2] =
                ["xs", "a", "tail", "nil", "single", "b", "b_prime"].map(n);
            cons(s, stores, [nil_, single, a, tail, xs], rule)?;
            shape(matches!(*expr("e")?, ExprNode::Pi { body, .. } if body == b))?;
            s.np(NpFact::NpInst1(b, a, 0, b2))?;
            s.np(NpFact::NpInstPis(tail, b2, n("out")))
        }
        "np-tele-pdw-nil" => {
            nil(stores, n("xs"), rule)?;
            nil(stores, n("ds"), rule)
        }
        "np-tele-pdw-step" => {
            let [xs, x, tail, nil_, single, d, b, b2, ws, rest, dsingle, ds] = [
                "xs", "x", "tail", "nil", "single", "d", "b", "b_prime", "ws", "rest", "d_single",
                "ds",
            ]
            .map(n);
            cons(s, stores, [nil_, single, x, tail, xs], rule)?;
            shape(*expr("e")? == ExprNode::Pi { domain: d, body: b })?;
            s.np(NpFact::NpInst1(b, x, 0, b2))?;
            s.np(NpFact::NpPiDomsWith(tail, b2, ws, rest))?;
            cons(s, stores, [nil_, dsingle, d, ws, ds], rule)
        }
        "np-tele-bvarseq-nil" | "np-tele-fvarseq-nil" => nil(stores, n("xs"), rule),
        "np-tele-bvarseq-snoc" | "np-tele-fvarseq-snoc" => {
            let [xs, p, x] = ["xs", "p", "x"].map(n);
            let array = stores.expression_arrays.get(xs)?;
            shape(
                array.node
                    == ArrayNode::Snoc {
                        prefix: p,
                        entry: x,
                    },
            )?;
            if rule == "np-tele-bvarseq-snoc" {
                let top = n("top");
                shape(array.len <= top)?;
                shape(
                    *expr("x")?
                        == ExprNode::Bvar {
                            index: top - array.len,
                        },
                )?;
                s.np(NpFact::NpBvarSeq(p, top))
            } else {
                let [base, sort, l] = ["base", "s", "l"].map(n);
                let level = natural(base + array.len - 1)?;
                shape(*expr("x")? == ExprNode::Fvar { level, ty: sort })?;
                shape(*expr("s")? == ExprNode::Sort { level: l })?;
                shape(stores.levels.get(l)?.node == LevelNode::Zero)?;
                s.np(NpFact::NpFvarSeq(p, base))
            }
        }
        _ => Err(Error(format!("unsupported tele rule {rule}"))),
    }
}
