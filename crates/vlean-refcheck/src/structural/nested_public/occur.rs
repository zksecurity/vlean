//! Replay of the `occur` rules of the nested public certificate (`docs/nested-public/occur.md`).

use vlean_cert::{ExprNode, RuleInstance};

use super::NpFact;
use crate::structural::Structural;
use crate::{hash, number, require, Error, Result, Stores};

/// The fact a `occur` row concludes.
pub(super) fn conclusion(row: &RuleInstance) -> Option<NpFact> {
    let n = |name| number(&row.fields, name);
    let rule = row.rule.as_str();
    rule.starts_with("np-occur-neq-")
        .then(|| NpFact::NpNeq(n("x"), n("y")))
}

/// The constructor of con-leche `Expr` a stored node has: the two literal kinds are one `.lit`.
fn constructor(node: &ExprNode) -> u8 {
    match node {
        ExprNode::Bvar { .. } => 0,
        ExprNode::Fvar { .. } => 1,
        ExprNode::Sort { .. } => 2,
        ExprNode::Const { .. } => 3,
        ExprNode::App { .. } => 4,
        ExprNode::Lam { .. } => 5,
        ExprNode::Pi { .. } => 6,
        ExprNode::Let { .. } => 7,
        ExprNode::Nat { .. } | ExprNode::Str { .. } => 8,
        ExprNode::Proj { .. } => 9,
    }
}

/// The validated digest of a literal node (`ExprHash`), as `literal-hash` computes it.
fn literal_digest(node: &ExprNode) -> Result<hash::Digest> {
    let digest = match node {
        ExprNode::Nat { digits } => hash::expr_nat_digits(digits),
        ExprNode::Str { value } => hash::expr_str(value),
        _ => return Err(Error("not a literal".into())),
    };
    digest.map_err(|e| Error(format!("literal digest: {e:?}")))
}

/// Check an unranked `occur` row: the failing case of con-leche `Expr.decEq`
/// (`Kernel/Expr.lean:884`) or `Literal.decEq` (`:144`) that the rule names.
pub(super) fn validate(s: &Structural, row: &RuleInstance, stores: &Stores<'_>) -> Result<()> {
    let n = |name| number(&row.fields, name);
    let rule = row.rule.as_str();
    let shape = |ok: bool| require(ok, &format!("{rule} shape mismatch"));
    let neq = |a, b| s.np(NpFact::NpNeq(a, b));
    let Some(form) = rule.strip_prefix("np-occur-neq-") else {
        return Err(Error(format!("unsupported occur rule {rule}")));
    };
    let x = &stores.expressions.get(n("x"))?.node;
    let y = &stores.expressions.get(n("y"))?.node;
    use ExprNode::*;
    match (form, x, y) {
        ("bvar", Bvar { index: i }, Bvar { index: j }) => shape(i != j),
        ("fvar-level", Fvar { level: i, .. }, Fvar { level: j, .. }) => shape(i != j),
        ("fvar-type", Fvar { level: i, ty: t }, Fvar { level: j, ty: u }) => {
            shape(i == j)?;
            neq(*t, *u)
        }
        ("sort", Sort { level: l }, Sort { level: m }) => s.np(NpFact::ClNeq(*l, *m)),
        ("const-slot", Const { slot: a, .. }, Const { slot: b, .. }) => shape(a != b),
        (
            "const-levels",
            Const {
                slot: a,
                levels: us,
            },
            Const {
                slot: b,
                levels: vs,
            },
        ) => {
            shape(a == b)?;
            s.np(NpFact::NpLvNeqA(*us, *vs))
        }
        ("app-f", App { function: a, .. }, App { function: b, .. })
        | ("lam-d", Lam { domain: a, .. }, Lam { domain: b, .. })
        | ("pi-d", Pi { domain: a, .. }, Pi { domain: b, .. })
        | ("let-t", Let { ty: a, .. }, Let { ty: b, .. }) => neq(*a, *b),
        (
            "app-a",
            App {
                function: a0,
                argument: a1,
            },
            App {
                function: b0,
                argument: b1,
            },
        )
        | (
            "lam-b",
            Lam {
                domain: a0,
                body: a1,
            },
            Lam {
                domain: b0,
                body: b1,
            },
        )
        | (
            "pi-b",
            Pi {
                domain: a0,
                body: a1,
            },
            Pi {
                domain: b0,
                body: b1,
            },
        )
        | (
            "let-v",
            Let {
                ty: a0, value: a1, ..
            },
            Let {
                ty: b0, value: b1, ..
            },
        ) => {
            shape(a0 == b0)?;
            neq(*a1, *b1)
        }
        (
            "let-b",
            Let {
                ty: a0,
                value: a1,
                body: a2,
            },
            Let {
                ty: b0,
                value: b1,
                body: b2,
            },
        ) => {
            shape(a0 == b0 && a1 == b1)?;
            neq(*a2, *b2)
        }
        ("nat", Nat { .. }, Nat { .. }) | ("str", Str { .. }, Str { .. }) => require(
            literal_digest(x)? != literal_digest(y)?,
            &format!("{rule}: the literal digests are equal"),
        ),
        ("lit-kind", Nat { .. }, Str { .. }) | ("lit-kind", Str { .. }, Nat { .. }) => Ok(()),
        ("proj-slot", Proj { structure: a, .. }, Proj { structure: b, .. }) => shape(a != b),
        (
            "proj-idx",
            Proj {
                structure: a,
                index: i,
                ..
            },
            Proj {
                structure: b,
                index: j,
                ..
            },
        ) => shape(a == b && i != j),
        (
            "proj-e",
            Proj {
                structure: a,
                index: i,
                target: t,
            },
            Proj {
                structure: b,
                index: j,
                target: u,
            },
        ) => {
            shape(a == b && i == j)?;
            neq(*t, *u)
        }
        ("kind", x, y) => shape(constructor(x) != constructor(y)),
        _ => shape(false),
    }
}
