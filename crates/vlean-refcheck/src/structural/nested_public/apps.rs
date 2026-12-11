//! Replay of the `apps` rules of the nested public certificate (`docs/nested-public/apps.md`).

use vlean_cert::{ExprNode, Id, LevelNode, RuleInstance};

use super::NpFact;
use crate::structural::{Fact, Structural};
use crate::{natural, number, require, Error, Result, Stores};

/// The fact an `apps` row concludes.
pub(super) fn conclusion(row: &RuleInstance) -> Option<NpFact> {
    let n = |name| number(&row.fields, name);
    let (relation, case) = row.rule.strip_prefix("np-apps-")?.split_once('-')?;
    let keeps = matches!(
        case,
        "keep"
            | "high"
            | "const-nophapp"
            | "const-levels"
            | "const-member"
            | "miss-range"
            | "miss-member"
            | "miss-levels"
            | "bvar"
            | "sort"
            | "const"
            | "lit"
    ) || (case == "fvar" && relation != "erase");
    let out = if keeps {
        n("e")
    } else if relation == "repf" && case == "hit" {
        n("x")
    } else if relation == "phapp" {
        0
    } else {
        n("out")
    };
    Some(match relation {
        "repf" => NpFact::NpRepF(n("e"), n("f"), out),
        "erase" => NpFact::NpErase(n("e"), out),
        "phapp" => {
            let (count, result) = match case {
                "const" => (0, [1, n("c"), n("us")]),
                "step" => (n("k") + 1, [n("ok"), n("c"), n("us")]),
                "badidx" | "badkind" | "constn" => (n("k") + 1, [0; 3]),
                "zero" => (0, [0; 3]),
                _ => (n("n"), [0; 3]),
            };
            NpFact::NpPhApp(n("e"), n("b"), count, result[0], result[1], result[2])
        }
        "repapps" => NpFact::NpRepApps(n("e"), n("names"), n("us"), n("b"), n("n"), out),
        "repconst" => NpFact::NpRepConst(n("e"), n("names"), n("us"), n("holes"), out),
        _ => return None,
    })
}

/// Check the compound case `case` of a replacement whose fact on a child and its image is
/// `fact`: `e` and `out` have the same node with every child mapped.
fn compound(
    row: &RuleInstance,
    stores: &Stores<'_>,
    case: &str,
    fact: impl Fn(Id, Id) -> Result<()>,
) -> Result<()> {
    let n = |name| number(&row.fields, name);
    let expr = |name| stores.expressions.get(n(name)).map(|e| e.node.clone());
    let shape = |ok: bool| require(ok, &format!("{} shape mismatch", row.rule));
    let pairs: Vec<(Id, Id)> = match (expr("e")?, expr("out")?) {
        (
            ExprNode::App { function, argument },
            ExprNode::App {
                function: f2,
                argument: a2,
            },
        ) if case == "app" => {
            shape(function == n("h") && argument == n("a"))?;
            shape(f2 == n("h_prime") && a2 == n("a_prime"))?;
            vec![(function, f2), (argument, a2)]
        }
        (
            ExprNode::Lam { domain, body },
            ExprNode::Lam {
                domain: t2,
                body: b2,
            },
        ) if case == "lam" => {
            shape(domain == n("t") && body == n("body"))?;
            shape(t2 == n("t_prime") && b2 == n("body_prime"))?;
            vec![(domain, t2), (body, b2)]
        }
        (
            ExprNode::Pi { domain, body },
            ExprNode::Pi {
                domain: t2,
                body: b2,
            },
        ) if case == "pi" => {
            shape(domain == n("t") && body == n("body"))?;
            shape(t2 == n("t_prime") && b2 == n("body_prime"))?;
            vec![(domain, t2), (body, b2)]
        }
        (
            ExprNode::Let { ty, value, body },
            ExprNode::Let {
                ty: t2,
                value: x2,
                body: b2,
            },
        ) if case == "let" => {
            shape(ty == n("t") && value == n("x") && body == n("body"))?;
            shape(t2 == n("t_prime") && x2 == n("x_prime") && b2 == n("body_prime"))?;
            vec![(ty, t2), (value, x2), (body, b2)]
        }
        (
            ExprNode::Proj {
                structure,
                index,
                target,
            },
            ExprNode::Proj {
                structure: s2,
                index: i2,
                target: t2,
            },
        ) if case == "proj" => {
            shape(structure == s2 && index == i2)?;
            shape(target == n("t") && t2 == n("t_prime"))?;
            vec![(target, t2)]
        }
        _ => return shape(false),
    };
    pairs.into_iter().try_for_each(|(old, new)| fact(old, new))
}

/// Check that `x` is `fvar(index, s)` with `s = sort l`, `l = zero` (fields `s`, `l`).
fn sort_zero_fvar(row: &RuleInstance, stores: &Stores<'_>, x: Id, index: u64) -> Result<()> {
    let n = |name| number(&row.fields, name);
    let (s, l) = (n("s"), n("l"));
    require(
        stores.expressions.get(x)?.node
            == ExprNode::Fvar {
                level: index,
                ty: s,
            }
            && stores.expressions.get(s)?.node == ExprNode::Sort { level: l }
            && stores.levels.get(l)?.node == LevelNode::Zero,
        &format!("{} expects fvar {index} at sort zero", row.rule),
    )
}

/// Check `names.findIdx? (· == c) = some m` (fields `entry`, `pre`).
fn find_idx(s: &Structural, row: &RuleInstance, stores: &Stores<'_>, m: u64) -> Result<()> {
    let n = |name| number(&row.fields, name);
    let [names, slot, entry, pre] = ["names", "c", "entry", "pre"].map(n);
    s.premise(Fact::Get(names, m, entry))?;
    require(
        matches!(stores.expressions.get(entry)?.node, ExprNode::Const { slot: k, .. } if k == slot),
        &format!("{} expects names[m] to be the constant", row.rule),
    )?;
    s.np(NpFact::NpTake(names, m, pre))?;
    s.premise(Fact::Member(slot, pre, 0))
}

/// Check that `e` is a leaf of the case's kind (`.bvar`, `.fvar`, `.sort`, `.lit`).
fn identity(row: &RuleInstance, stores: &Stores<'_>, case: &str) -> Result<()> {
    let node = &stores.expressions.get(number(&row.fields, "e"))?.node;
    let ok = match case {
        "bvar" => matches!(node, ExprNode::Bvar { .. }),
        "fvar" => matches!(node, ExprNode::Fvar { .. }),
        "sort" => matches!(node, ExprNode::Sort { .. }),
        "const" => matches!(node, ExprNode::Const { .. }),
        "lit" => matches!(node, ExprNode::Nat { .. } | ExprNode::Str { .. }),
        _ => return Err(Error(format!("unsupported apps rule {}", row.rule))),
    };
    require(ok, &format!("{} shape mismatch", row.rule))
}

/// Check an unranked `apps` row: the case of the function (`docs/nested-public/contract.md` §1.2)
/// that the rule names.
pub(super) fn validate(s: &Structural, row: &RuleInstance, stores: &Stores<'_>) -> Result<()> {
    let n = |name| number(&row.fields, name);
    let rule = row.rule.as_str();
    let expr = |name| stores.expressions.get(n(name)).map(|e| e.node.clone());
    let shape = |ok: bool| require(ok, &format!("{rule} shape mismatch"));
    let unsupported = || Error(format!("unsupported apps rule {rule}"));
    let (relation, case) = rule
        .strip_prefix("np-apps-")
        .and_then(|rest| rest.split_once('-'))
        .ok_or_else(unsupported)?;
    let fvar_index = || match expr("e")? {
        ExprNode::Fvar { level, .. } => Ok(level),
        _ => Err(Error(format!("{rule} shape mismatch"))),
    };
    match (relation, case) {
        ("repf" | "erase", "bvar" | "sort" | "const" | "lit") => identity(row, stores, case),
        ("repf", "hit" | "keep") => {
            let (i, x) = (n("i"), n("x"));
            shape(fvar_index()? == i)?;
            s.premise(Fact::Get(n("f"), i, x))?;
            let sentinel = expr("x")? == ExprNode::Bvar { index: 0 };
            require(
                sentinel == (case == "keep"),
                &format!("{rule} misreads the sentinel"),
            )
        }
        ("repf", "high") => {
            let i = n("i");
            shape(fvar_index()? == i)?;
            require(
                stores.expression_arrays.get(n("f"))?.len <= i,
                &format!("{rule} index is below the map's length"),
            )
        }
        ("repf", _) => compound(row, stores, case, |e, out| {
            s.np(NpFact::NpRepF(e, n("f"), out))
        }),
        ("erase", "fvar") => {
            let i = n("i");
            shape(fvar_index()? == i)?;
            sort_zero_fvar(row, stores, n("out"), i)
        }
        ("erase", _) => compound(row, stores, case, |e, out| s.np(NpFact::NpErase(e, out))),
        ("phapp", _) => phapp(s, row, stores, case),
        ("repapps", _) => repapps(s, row, stores, case),
        ("repconst", _) => repconst(s, row, stores, case),
        _ => Err(unsupported()),
    }
}

/// `Expr.phApp? b e n` (con-leche `Kernel/Inductives/Positivity.lean:530`).
fn phapp(s: &Structural, row: &RuleInstance, stores: &Stores<'_>, case: &str) -> Result<()> {
    let n = |name| number(&row.fields, name);
    let rule = row.rule.as_str();
    let expr = |id| stores.expressions.get(id).map(|e| e.node.clone());
    let shape = |ok: bool| require(ok, &format!("{rule} shape mismatch"));
    let (e, b) = (n("e"), n("b"));
    let app = || match expr(e)? {
        ExprNode::App { function, argument } => {
            shape(function == n("f") && argument == n("x"))?;
            expr(argument)
        }
        _ => Err(Error(format!("{rule} shape mismatch"))),
    };
    match case {
        "const" => shape(
            expr(e)?
                == ExprNode::Const {
                    slot: n("c"),
                    levels: n("us"),
                },
        ),
        "step" => {
            let k = n("k");
            shape(matches!(app()?, ExprNode::Fvar { level, .. } if level == b + k))?;
            s.np(NpFact::NpPhApp(n("f"), b, k, n("ok"), n("c"), n("us")))
        }
        "badidx" => {
            let (k, j) = (n("k"), n("j"));
            shape(matches!(app()?, ExprNode::Fvar { level, .. } if level == j))?;
            require(j != b + k, &format!("{rule} index is b + n"))
        }
        "badkind" => shape(!matches!(app()?, ExprNode::Fvar { .. })),
        "zero" => shape(matches!(expr(e)?, ExprNode::App { .. })),
        "constn" => shape(matches!(expr(e)?, ExprNode::Const { .. })),
        "other" => shape(!matches!(
            expr(e)?,
            ExprNode::Const { .. } | ExprNode::App { .. }
        )),
        _ => Err(Error(format!("unsupported apps rule {rule}"))),
    }
}

/// `Expr.replaceApps (nestCanonSub names us n) b n e` (con-leche
/// `Kernel/Inductives/Positivity.lean:545`, `:565`).
fn repapps(s: &Structural, row: &RuleInstance, stores: &Stores<'_>, case: &str) -> Result<()> {
    let n = |name| number(&row.fields, name);
    let rule = row.rule.as_str();
    let shape = |ok: bool| require(ok, &format!("{rule} shape mismatch"));
    let [e, names, us, b, count] = ["e", "names", "us", "b", "n"].map(n);
    let fact = |e, out| s.np(NpFact::NpRepApps(e, names, us, b, count, out));
    let node = stores.expressions.get(e)?.node.clone();
    let (kind, hole) = case.split_once('-').unwrap_or((case, ""));
    match (kind, hole) {
        ("app" | "const", _) => {
            let is_app = matches!(node, ExprNode::App { .. });
            let is_const = matches!(node, ExprNode::Const { .. });
            shape(if kind == "app" { is_app } else { is_const })?;
            match hole {
                "hit" => {
                    let m = n("m");
                    s.np(NpFact::NpPhApp(e, b, count, 1, n("c"), us))?;
                    find_idx(s, row, stores, m)?;
                    return sort_zero_fvar(row, stores, n("out"), natural(count + m)?);
                }
                "nophapp" => s.np(NpFact::NpPhApp(e, b, count, 0, 0, 0))?,
                "levels" => {
                    s.np(NpFact::NpPhApp(e, b, count, 1, n("c"), n("v")))?;
                    s.np(NpFact::NpLvNeqA(n("v"), us))?;
                }
                "member" => {
                    s.np(NpFact::NpPhApp(e, b, count, 1, n("c"), us))?;
                    s.premise(Fact::Member(n("c"), names, 0))?;
                }
                _ => return Err(Error(format!("unsupported apps rule {rule}"))),
            }
            if kind == "app" {
                compound(row, stores, "app", fact)
            } else {
                Ok(())
            }
        }
        ("lam" | "pi" | "let" | "proj", _) => compound(row, stores, case, fact),
        _ => identity(row, stores, case),
    }
}

/// `targetAbs names lvls holes e` (con-leche `Kernel/Inductives/RecCheck.lean:68`).
fn repconst(s: &Structural, row: &RuleInstance, stores: &Stores<'_>, case: &str) -> Result<()> {
    let n = |name| number(&row.fields, name);
    let rule = row.rule.as_str();
    let [e, names, us, holes] = ["e", "names", "us", "holes"].map(n);
    let node = stores.expressions.get(e)?.node.clone();
    let constant = |levels| {
        require(
            node == ExprNode::Const {
                slot: n("c"),
                levels,
            },
            &format!("{rule} shape mismatch"),
        )
    };
    match case {
        "hit" | "miss-range" => {
            let t = n("t");
            constant(us)?;
            find_idx(s, row, stores, t)?;
            let len = stores.expression_arrays.get(holes)?.len;
            if case == "hit" {
                require(t < len, &format!("{rule} index is past the holes"))?;
                s.premise(Fact::Get(holes, t, n("out")))
            } else {
                require(
                    len <= t,
                    &format!("{rule} index is below the holes' length"),
                )
            }
        }
        "miss-member" => {
            constant(us)?;
            s.premise(Fact::Member(n("c"), names, 0))
        }
        "miss-levels" => {
            let v = n("v");
            require(
                matches!(node, ExprNode::Const { levels, .. } if levels == v),
                &format!("{rule} shape mismatch"),
            )?;
            s.np(NpFact::NpLvNeqA(v, us))
        }
        "app" | "lam" | "pi" | "let" | "proj" => compound(row, stores, case, |e, out| {
            s.np(NpFact::NpRepConst(e, names, us, holes, out))
        }),
        _ => identity(row, stores, case),
    }
}
