//! Replay of the `level` rules of the nested public certificate (`docs/nested-public/level.md`).

use vlean_cert::{ArrayNode, LevelNode, RuleInstance};

use super::NpFact;
use crate::structural::{Fact, Structural};
use crate::{number, require, Error, Result, Stores};

/// The fact a `level` row concludes.
pub(super) fn conclusion(row: &RuleInstance) -> Option<NpFact> {
    let n = |name| number(&row.fields, name);
    let rule = row.rule.as_str();
    Some(if rule.starts_with("np-level-neq-") {
        NpFact::ClNeq(n("l"), n("r"))
    } else if rule.starts_with("np-level-lvneqa-") {
        NpFact::NpLvNeqA(n("us"), n("vs"))
    } else if rule.starts_with("np-level-subst-") {
        NpFact::NpLSubst(n("l"), n("us"), n("out"))
    } else if rule.starts_with("np-level-substa-") {
        NpFact::NpLSubstA(n("vs"), n("us"), n("out"))
    } else if rule == "np-level-subst1-hit" {
        NpFact::NpLSubst1(n("l"), n("p"), n("v"), n("v"))
    } else if rule.starts_with("np-level-subst1-") {
        NpFact::NpLSubst1(n("l"), n("p"), n("v"), n("out"))
    } else {
        return None;
    })
}

/// The two children of a `succ`, `max` or `imax` node of `kind`, if `node` is one.
fn children(node: &LevelNode, kind: &str) -> Option<[u64; 2]> {
    match (node, kind) {
        (LevelNode::Succ { level }, "succ") => Some([*level, 0]),
        (LevelNode::Max { left, right }, "max") | (LevelNode::Imax { left, right }, "imax") => {
            Some([*left, *right])
        }
        _ => None,
    }
}

/// Check an unranked `level` row: the case of the con-leche function (`Kernel/Level.lean`) or
/// of the structural disequality that the rule names.
pub(super) fn validate(s: &Structural, row: &RuleInstance, stores: &Stores<'_>) -> Result<()> {
    let n = |name| number(&row.fields, name);
    let level = |name| stores.levels.get(n(name)).map(|l| &l.node);
    let array = |name| stores.level_arrays.get(n(name));
    let shape = |ok: bool| require(ok, &format!("{} shape mismatch", row.rule));
    let rule = row.rule.as_str();
    let case = rule.rsplit_once('-').map_or("", |(_, case)| case);
    if let Some(case) = rule.strip_prefix("np-level-neq-") {
        // `Level.decEq`'s `isFalse` cases (`Kernel/Expr.lean:53–75`).
        let (a, b) = (level("l")?, level("r")?);
        return match case {
            "kind" => require(
                std::mem::discriminant(a) != std::mem::discriminant(b),
                "np-level-neq-kind on levels of one constructor",
            ),
            "param" => match (a, b) {
                (LevelNode::Param { index: i }, LevelNode::Param { index: j }) => {
                    require(i != j, "np-level-neq-param on one parameter")
                }
                _ => shape(false),
            },
            _ => {
                let (kind, side) = case.split_once('-').unwrap_or((case, "l"));
                let side = usize::from(side == "r");
                let (Some(x), Some(y)) = (children(a, kind), children(b, kind)) else {
                    return shape(false);
                };
                s.np(NpFact::ClNeq(x[side], y[side]))
            }
        };
    }
    if rule.starts_with("np-level-lvneqa-") {
        let (us, vs) = (n("us"), n("vs"));
        return if case == "len" {
            require(
                array("us")?.len != array("vs")?.len,
                "np-level-lvneqa-len on lists of one length",
            )
        } else {
            let (i, a, b) = (n("i"), n("a"), n("b"));
            s.premise(Fact::LGet(us, i, a))?;
            s.premise(Fact::LGet(vs, i, b))?;
            s.np(NpFact::ClNeq(a, b))
        };
    }
    if rule.starts_with("np-level-subst-") {
        // `Level.subst` (`Kernel/Level.lean:33–42`) at the positional names.
        let (us, out) = (n("us"), n("out"));
        let subst = |l, out| s.np(NpFact::NpLSubst(l, us, out));
        let (l, image) = (level("l")?, level("out")?);
        return match case {
            "zero" => shape(*l == LevelNode::Zero && *image == LevelNode::Zero),
            "succ" | "max" | "imax" => {
                let (Some(x), Some(y)) = (children(l, case), children(image, case)) else {
                    return shape(false);
                };
                subst(x[0], y[0])?;
                if case == "succ" {
                    Ok(())
                } else {
                    subst(x[1], y[1])
                }
            }
            "hit" => {
                let LevelNode::Param { index } = *l else {
                    return shape(false);
                };
                s.premise(Fact::LGet(us, index, out))
            }
            "keep" => {
                let LevelNode::Param { index } = *l else {
                    return shape(false);
                };
                require(
                    array("us")?.len <= index,
                    "np-level-subst-keep at a substituted position",
                )?;
                shape(*image == LevelNode::Param { index })
            }
            _ => Err(Error(format!("unsupported level rule {rule}"))),
        };
    }
    if rule.starts_with("np-level-substa-") {
        let us = n("us");
        let (vs, out) = (&array("vs")?.node, &array("out")?.node);
        return match (case, vs, out) {
            ("nil", ArrayNode::Nil, ArrayNode::Nil) => Ok(()),
            (
                "snoc",
                ArrayNode::Snoc { prefix, entry },
                ArrayNode::Snoc {
                    prefix: prefix2,
                    entry: entry2,
                },
            ) => {
                s.np(NpFact::NpLSubstA(*prefix, us, *prefix2))?;
                s.np(NpFact::NpLSubst(*entry, us, *entry2))
            }
            _ => shape(false),
        };
    }
    if rule.starts_with("np-level-subst1-") {
        // `Level.subst [param p] [v]` (`Kernel/Level.lean:33–42`).
        let (p, v) = (n("p"), n("v"));
        let subst1 = |l, out| s.np(NpFact::NpLSubst1(l, p, v, out));
        let l = level("l")?;
        return match case {
            "hit" => shape(*l == LevelNode::Param { index: p }),
            "keep" => {
                let LevelNode::Param { index } = *l else {
                    return shape(false);
                };
                require(
                    index != p,
                    "np-level-subst1-keep at the substituted parameter",
                )?;
                shape(*level("out")? == LevelNode::Param { index })
            }
            "zero" => shape(*l == LevelNode::Zero && *level("out")? == LevelNode::Zero),
            _ => {
                let (Some(x), Some(y)) = (children(l, case), children(level("out")?, case)) else {
                    return shape(false);
                };
                subst1(x[0], y[0])?;
                if case == "succ" {
                    Ok(())
                } else {
                    subst1(x[1], y[1])
                }
            }
        };
    }
    Err(Error(format!("unsupported level rule {rule}")))
}
