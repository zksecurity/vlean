//! Replay of the `tele` rules of the nested public certificate (`docs/nested-public/tele.md`).

use vlean_cert::{ArrayNode, Id, RuleInstance};

use super::NpFact;
use crate::structural::{Fact, Structural};
use crate::{number, require, Error, Result, Stores};

/// The fact a `tele` row concludes.
pub(super) fn conclusion(row: &RuleInstance) -> Option<NpFact> {
    let n = |name| number(&row.fields, name);
    Some(match row.rule.as_str() {
        "np-tele-take-zero" => NpFact::NpTake(n("xs"), 0, n("p")),
        "np-tele-take-nil" | "np-tele-take-cons" => NpFact::NpTake(n("xs"), n("n") + 1, n("p")),
        "np-tele-dropl-zero" => NpFact::NpDropL(n("xs"), 0, n("xs")),
        "np-tele-dropl-nil" | "np-tele-dropl-cons" => NpFact::NpDropL(n("xs"), n("n") + 1, n("ys")),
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

/// Check an unranked `tele` row: the case of the function (N2 §1.4) that the rule names.
pub(super) fn validate(s: &Structural, row: &RuleInstance, stores: &Stores<'_>) -> Result<()> {
    let n = |name| number(&row.fields, name);
    let rule = row.rule.as_str();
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
        _ => Err(Error(format!("unsupported tele rule {rule}"))),
    }
}
