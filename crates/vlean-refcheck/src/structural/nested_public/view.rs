//! Replay of the `view` rules of the nested public certificate (`docs/nested-public/view.md`).

use vlean_cert::{ArrayNode, ExprNode, RuleInstance};

use super::NpFact;
use crate::structural::{Fact, Structural};
use crate::{number, require, Error, Result, Stores};

/// The fact a `view` row concludes.
pub(super) fn conclusion(row: &RuleInstance) -> Option<NpFact> {
    let n = |name| number(&row.fields, name);
    Some(match row.rule.as_str() {
        "np-view-ctorlist-nil" => NpFact::NpCtorList(n("c"), 0, n("cs")),
        "np-view-ctorlist-step" => NpFact::NpCtorList(n("c"), n("j").checked_add(1)?, n("cs")),
        _ => return None,
    })
}

/// Check an unranked `view` row.
pub(super) fn validate(s: &Structural, row: &RuleInstance, stores: &Stores<'_>) -> Result<()> {
    let n = |name| number(&row.fields, name);
    let array = |name| stores.expression_arrays.get(n(name)).map(|a| &a.node);
    let shape = |ok: bool| require(ok, &format!("{} shape mismatch", row.rule));
    match row.rule.as_str() {
        "np-view-ctorlist-nil" => shape(*array("cs")? == ArrayNode::Nil),
        "np-view-ctorlist-step" => {
            let [ind, j, p, k, x] = ["c", "j", "p", "k", "x"].map(n);
            s.np(NpFact::NpCtorList(ind, j, p))?;
            s.premise(Fact::CtorOf(k, ind, j))?;
            shape(stores.level_arrays.get(n("lnil"))?.node == ArrayNode::Nil)?;
            shape(
                stores.expressions.get(x)?.node
                    == ExprNode::Const {
                        slot: k,
                        levels: n("lnil"),
                    },
            )?;
            shape(
                *array("cs")?
                    == ArrayNode::Snoc {
                        prefix: p,
                        entry: x,
                    },
            )
        }
        _ => Err(Error(format!("unsupported view rule {}", row.rule))),
    }
}
