//! Replay of the `classes` rules of the nested public certificate (`docs/nested-public/classes.md`):
//! con-leche's class reader (`Kernel/Inductives/ClassRead.lean`) and the class checks C20–C24.

use vlean_cert::{ExprNode, Id, RuleInstance};

use super::NpFact;
use crate::structural::{Fact, Structural};
use crate::{natural, number, require, Error, Result, Stores};

/// The fact a `classes` row concludes.
pub(super) fn conclusion(row: &RuleInstance) -> Option<NpFact> {
    let n = |name| number(&row.fields, name);
    Some(match row.rule.as_str() {
        "np-classes-findn-miss-end" | "np-classes-findn-hit" => {
            NpFact::NpFindN(n("xs"), n("v"), n("j"), n("j"))
        }
        "np-classes-findn-step" => NpFact::NpFindN(n("xs"), n("v"), n("j"), n("idx")),
        _ => return None,
    })
}

/// The index of `bvar i`, or an error.
pub(crate) fn bvar_index(stores: &Stores<'_>, e: Id, rule: &str) -> Result<u64> {
    match stores.expressions.get(e)?.node {
        ExprNode::Bvar { index } => Ok(index),
        _ => Err(Error(format!("{rule}: {e} is not a bound variable"))),
    }
}

/// Check an unranked `classes` row: the case of the con-leche function that the rule names.
pub(super) fn validate(s: &Structural, row: &RuleInstance, stores: &Stores<'_>) -> Result<()> {
    let n = |name| number(&row.fields, name);
    let rule = row.rule.as_str();
    match rule {
        // `List.findIdx?`: `| [] => none`.
        "np-classes-findn-miss-end" => require(
            stores.expression_arrays.get(n("xs"))?.len == n("j"),
            "np-classes-findn-miss-end before the end of the list",
        ),
        // `| a :: l => if p a then some 0 else (findIdx? p l).map succ`.
        "np-classes-findn-hit" | "np-classes-findn-step" => {
            let (xs, v, j, x) = (n("xs"), n("v"), n("j"), n("x"));
            s.premise(Fact::Get(xs, j, x))?;
            let w = bvar_index(stores, x, rule)?;
            if rule == "np-classes-findn-hit" {
                return require(w == v, "np-classes-findn-hit at another value");
            }
            require(w != v, "np-classes-findn-step at a hit")?;
            s.np(NpFact::NpFindN(xs, v, natural(j + 1)?, n("idx")))
        }
        _ => Err(Error(format!("unsupported classes rule {rule}"))),
    }
}
