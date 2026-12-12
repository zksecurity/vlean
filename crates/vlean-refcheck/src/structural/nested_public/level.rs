//! Replay of the `level` rules of the nested public certificate (`docs/nested-public/level.md`).

use vlean_cert::{ArrayNode, ExprNode, LevelNode, RuleInstance};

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
    } else if rule == "np-level-lconcat-nil" {
        NpFact::LConcat(n("a"), n("b"), n("a"))
    } else if rule == "np-level-lconcat-snoc" {
        NpFact::LConcat(n("a"), n("b"), n("out"))
    } else if rule == "np-level-subst1-hit" {
        NpFact::NpLSubst1(n("l"), n("p"), n("v"), n("v"))
    } else if rule.starts_with("np-level-subst1-") {
        NpFact::NpLSubst1(n("l"), n("p"), n("v"), n("out"))
    } else if rule == "np-level-comb-zl" {
        NpFact::ClComb(n("a"), n("b"), n("b"))
    } else if rule == "np-level-comb-zr" {
        NpFact::ClComb(n("a"), n("b"), n("a"))
    } else if rule.starts_with("np-level-comb-") {
        NpFact::ClComb(n("a"), n("b"), n("out"))
    } else if rule.starts_with("np-level-bc-") {
        NpFact::ClByCases(n("f"), n("p"), n("l"), n("r"), n("diff"), n("res"))
    } else if rule == "np-level-leqtop" {
        NpFact::ClLeqTop(n("l"), n("r"), n("res"))
    } else if rule == "np-level-eq-id" || rule == "np-level-eq-simp" {
        NpFact::ClEq(n("l"), n("r"), 2)
    } else if rule.starts_with("np-level-eq-") {
        NpFact::ClEq(n("l"), n("r"), n("res"))
    } else if rule == "np-level-eql-both-end" {
        NpFact::ClEqL(n("us"), n("vs"), n("j"), 2)
    } else if rule == "np-level-eql-one-end" {
        NpFact::ClEqL(n("us"), n("vs"), n("j"), 1)
    } else if rule.starts_with("np-level-eql-") {
        NpFact::ClEqL(n("us"), n("vs"), n("j"), n("res"))
    } else if rule == "np-level-never" {
        NpFact::ClNever(n("l"), n("bit"))
    } else if rule.starts_with("np-level-lvleq-") {
        NpFact::NpLvlEq(n("a"), n("b"))
    } else if rule == "np-level-leq-fuel0" {
        NpFact::ClLeq(0, n("l"), n("r"), n("diff"), 0)
    } else if let Some(case) = rule.strip_prefix("np-level-leq-") {
        let res = match case {
            "ztrue" | "pmax-t" | "zmax-t" | "imaxeq" => 2,
            "zfalse" | "pz" | "maxl-f" => 1,
            "maxl-n" | "pmax-n" | "zmax-n" | "ir-none" => 0,
            _ => n("res"),
        };
        NpFact::ClLeq(n("f"), n("l"), n("r"), n("diff"), res)
    } else if rule == "np-level-simp-imax-z" || rule == "np-level-simp-imax-one" {
        NpFact::ClSimp(n("l"), n("rs"))
    } else if rule.starts_with("np-level-simp-") {
        NpFact::ClSimp(n("l"), n("out"))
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
                // `(isFalse h, _)` is tried first: the right case has the left sides equal.
                if side == 1 {
                    shape(x[0] == y[0])?;
                }
                s.np(NpFact::ClNeq(x[side], y[side]))
            }
        };
    }
    // `out = x :: tail`: `single = [x]` over the empty `nil`, `LConcat(single, tail) = out`.
    let cons = |[nil, single, x, tail, out]: [u64; 5]| -> Result<()> {
        shape(stores.level_arrays.get(nil)?.node == ArrayNode::Nil)?;
        shape(
            stores.level_arrays.get(single)?.node
                == ArrayNode::Snoc {
                    prefix: nil,
                    entry: x,
                },
        )?;
        s.np(NpFact::LConcat(single, tail, out))
    };
    if let Some(case) = rule.strip_prefix("np-level-lvneqa-") {
        // The `isFalse` cases of core `List.hasDecEq` (= the `false` cases of `List.beq`).
        let (us, vs) = (n("us"), n("vs"));
        let empty = |name| array(name).map(|a| a.node == ArrayNode::Nil);
        return match case {
            "nil-cons" => shape(empty("us")? && !empty("vs")?),
            "cons-nil" => shape(!empty("us")? && empty("vs")?),
            "head" => {
                let [nil, a, b, su, sv, ru, rv] = ["nil", "a", "b", "su", "sv", "ru", "rv"].map(n);
                cons([nil, su, a, ru, us])?;
                cons([nil, sv, b, rv, vs])?;
                s.np(NpFact::ClNeq(a, b))
            }
            "tail" => {
                let [nil, a, single, ru, rv] = ["nil", "a", "single", "ru", "rv"].map(n);
                cons([nil, single, a, ru, us])?;
                cons([nil, single, a, rv, vs])?;
                s.np(NpFact::NpLvNeqA(ru, rv))
            }
            _ => Err(Error(format!("unsupported level rule {rule}"))),
        };
    }
    if rule.starts_with("np-level-lconcat-") {
        // `a ++ b` by the snoc structure of `b`, as the expression-array `Concat`.
        return if case == "nil" {
            shape(array("b")?.node == ArrayNode::Nil)
        } else {
            let (p, q, x) = (n("p"), n("q"), n("x"));
            shape(
                array("b")?.node
                    == ArrayNode::Snoc {
                        prefix: p,
                        entry: x,
                    }
                    && array("out")?.node
                        == ArrayNode::Snoc {
                            prefix: q,
                            entry: x,
                        },
            )?;
            s.np(NpFact::LConcat(n("a"), p, q))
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
        // Core `List.map`: `| [] => []`, `| a :: as => f a :: map f as`.
        let us = n("us");
        if case == "nil" {
            return shape(
                array("vs")?.node == ArrayNode::Nil && array("out")?.node == ArrayNode::Nil,
            );
        }
        let [nil, a, single, rest, a2, single2, rest2] = [
            "nil",
            "a",
            "single",
            "rest",
            "a_prime",
            "single_prime",
            "rest_prime",
        ]
        .map(n);
        cons([nil, single, a, rest, n("vs")])?;
        s.np(NpFact::NpLSubst(a, us, a2))?;
        s.np(NpFact::NpLSubstA(rest, us, rest2))?;
        return cons([nil, single2, a2, rest2, n("out")]);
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
    if rule.starts_with("np-level-comb-") {
        // `combining` (`Kernel/Level.lean:63–67`).
        let (a, b) = (level("a")?, level("b")?);
        let earlier = |ok: bool| require(ok, &format!("{rule} where an earlier case applies"));
        return match case {
            "zl" => shape(*a == LevelNode::Zero),
            "zr" => {
                earlier(*a != LevelNode::Zero)?;
                shape(*b == LevelNode::Zero)
            }
            "succ" => {
                let (Some(x), Some(y), Some(z)) = (
                    children(a, "succ"),
                    children(b, "succ"),
                    children(level("out")?, "succ"),
                ) else {
                    return shape(false);
                };
                s.np(NpFact::ClComb(x[0], y[0], z[0]))
            }
            _ => {
                earlier(*a != LevelNode::Zero && *b != LevelNode::Zero)?;
                earlier(!matches!(
                    (a, b),
                    (LevelNode::Succ { .. }, LevelNode::Succ { .. })
                ))?;
                shape(
                    *level("out")?
                        == LevelNode::Max {
                            left: n("a"),
                            right: n("b"),
                        },
                )
            }
        };
    }
    if let Some(case) = rule.strip_prefix("np-level-simp-") {
        // `simplify` (`Kernel/Level.lean:70–82`).
        let earlier = |ok: bool| require(ok, &format!("{rule} where an earlier case applies"));
        let l = level("l")?;
        return match case {
            "zero" => shape(*l == LevelNode::Zero && *level("out")? == LevelNode::Zero),
            "param" => {
                let LevelNode::Param { index } = *l else {
                    return shape(false);
                };
                shape(*level("out")? == LevelNode::Param { index })
            }
            "succ" => {
                let (Some(x), Some(y)) = (children(l, "succ"), children(level("out")?, "succ"))
                else {
                    return shape(false);
                };
                s.np(NpFact::ClSimp(x[0], y[0]))
            }
            "max" => {
                let Some([x, y]) = children(l, "max") else {
                    return shape(false);
                };
                let (xs, ys) = (n("xs"), n("ys"));
                s.np(NpFact::ClSimp(x, xs))?;
                s.np(NpFact::ClSimp(y, ys))?;
                s.np(NpFact::ClComb(xs, ys, n("out")))
            }
            _ => {
                let Some([x, y]) = children(l, "imax") else {
                    return shape(false);
                };
                let (ls, rs) = (n("ls"), n("rs"));
                s.np(NpFact::ClSimp(x, ls))?;
                s.np(NpFact::ClSimp(y, rs))?;
                let (lsn, rsn) = (level("ls")?, level("rs")?);
                let one = match lsn {
                    LevelNode::Succ { level: child } => {
                        stores.levels.get(*child)?.node == LevelNode::Zero
                    }
                    _ => false,
                };
                let zero_or_one = *lsn == LevelNode::Zero || one;
                match case {
                    "imax-z" => shape(*lsn == LevelNode::Zero),
                    "imax-one" => shape(one),
                    _ => {
                        earlier(!zero_or_one)?;
                        match case {
                            "imax-rz" => {
                                shape(*rsn == LevelNode::Zero && *level("out")? == LevelNode::Zero)
                            }
                            "imax-rsucc" => {
                                shape(matches!(rsn, LevelNode::Succ { .. }))?;
                                s.np(NpFact::ClComb(ls, rs, n("out")))
                            }
                            _ => {
                                earlier(!matches!(rsn, LevelNode::Zero | LevelNode::Succ { .. }))?;
                                shape(
                                    *level("out")?
                                        == LevelNode::Imax {
                                            left: ls,
                                            right: rs,
                                        },
                                )
                            }
                        }
                    }
                }
            }
        };
    }
    if let Some(case) = rule.strip_prefix("np-level-leq-") {
        return leq(s, row, stores, case);
    }
    if rule == "np-level-never" {
        // `isNeverZero` (`Kernel/Level.lean:55–60`) is the store's `positive` attribute.
        let (_, positive) = stores.level_flags(n("l"))?;
        return shape(n("bit") == u64::from(positive));
    }
    if let Some(case) = rule.strip_prefix("np-level-lvleq-") {
        // `Expr.lvlEq` (`Kernel/Inductives/IotaRead.lean:102–112`).
        let (a, b) = (n("a"), n("b"));
        // `a == b ||` (`IotaRead.lean:103`): the definition tests `a == b` first.
        if case == "id" {
            return shape(a == b);
        }
        let lvl_eq = |x, y| s.np(NpFact::NpLvlEq(x, y));
        let (x, y) = (
            &stores.expressions.get(a)?.node,
            &stores.expressions.get(b)?.node,
        );
        return match (case, x, y) {
            ("sort", ExprNode::Sort { level: u }, ExprNode::Sort { level: v }) => {
                s.np(NpFact::ClEq(*u, *v, 2))
            }
            (
                "const",
                ExprNode::Const {
                    slot: c,
                    levels: us,
                },
                ExprNode::Const {
                    slot: d,
                    levels: vs,
                },
            ) => {
                shape(c == d)?;
                s.np(NpFact::ClEqL(*us, *vs, 0, 2))
            }
            (
                "app",
                ExprNode::App {
                    function: f,
                    argument: x,
                },
                ExprNode::App {
                    function: g,
                    argument: y,
                },
            ) => {
                lvl_eq(*f, *g)?;
                lvl_eq(*x, *y)
            }
            ("lam", ExprNode::Lam { domain: t, body: x }, ExprNode::Lam { domain: u, body: y })
            | ("pi", ExprNode::Pi { domain: t, body: x }, ExprNode::Pi { domain: u, body: y }) => {
                lvl_eq(*t, *u)?;
                lvl_eq(*x, *y)
            }
            (
                "let",
                ExprNode::Let {
                    ty: t,
                    value: v,
                    body: x,
                },
                ExprNode::Let {
                    ty: u,
                    value: w,
                    body: y,
                },
            ) => {
                lvl_eq(*t, *u)?;
                lvl_eq(*v, *w)?;
                lvl_eq(*x, *y)
            }
            (
                "proj",
                ExprNode::Proj {
                    structure: s1,
                    index: i,
                    target: x,
                },
                ExprNode::Proj {
                    structure: s2,
                    index: j,
                    target: y,
                },
            ) => {
                shape(s1 == s2 && i == j)?;
                lvl_eq(*x, *y)
            }
            _ => shape(false),
        };
    }
    if let Some(case) = rule.strip_prefix("np-level-bc-") {
        // `byCases` (`Kernel/Level.lean:128–135`): both calls at the row's fuel `f`.
        let [f, p, l, r, d, res] = ["f", "p", "l", "r", "diff", "res"].map(n);
        let [z, l0, r0, ls0, rs0] = ["z", "l0", "r0", "ls0", "rs0"].map(n);
        shape(*level("z")? == LevelNode::Zero)?;
        s.np(NpFact::NpLSubst1(l, p, z, l0))?;
        s.np(NpFact::NpLSubst1(r, p, z, r0))?;
        s.np(NpFact::ClSimp(l0, ls0))?;
        s.np(NpFact::ClSimp(r0, rs0))?;
        if case == "first-stop" {
            shape(res <= 1)?;
            return s.np(NpFact::ClLeq(f, ls0, rs0, d, res));
        }
        let [sp, l1, r1, ls1, rs1] = ["sp", "l1", "r1", "ls1", "rs1"].map(n);
        s.np(NpFact::ClLeq(f, ls0, rs0, d, 2))?;
        let LevelNode::Succ { level: q } = *level("sp")? else {
            return shape(false);
        };
        shape(stores.levels.get(q)?.node == LevelNode::Param { index: p })?;
        s.np(NpFact::NpLSubst1(l, p, sp, l1))?;
        s.np(NpFact::NpLSubst1(r, p, sp, r1))?;
        s.np(NpFact::ClSimp(l1, ls1))?;
        s.np(NpFact::ClSimp(r1, rs1))?;
        return s.np(NpFact::ClLeq(f, ls1, rs1, d, res));
    }
    if rule == "np-level-leqtop" {
        // `leq l r = leqCore defaultFuel (simplify l) (simplify r) 0` (`Kernel/Level.lean:146`).
        let (ls, rs) = (n("ls"), n("rs"));
        s.np(NpFact::ClSimp(n("l"), ls))?;
        s.np(NpFact::ClSimp(n("r"), rs))?;
        return s.np(NpFact::ClLeq(10000, ls, rs, BIAS, n("res")));
    }
    if let Some(case) = rule.strip_prefix("np-level-eq-") {
        // `isEquiv` (`Kernel/Level.lean:164–167`).
        let (l, r) = (n("l"), n("r"));
        return match case {
            // `if l == r then pure true` (`:165`) and `else if simplify l = simplify r` (`:166`):
            // the definition tests both before comparing.
            "id" => shape(l == r),
            "simp" => {
                s.np(NpFact::ClSimp(l, n("s")))?;
                s.np(NpFact::ClSimp(r, n("s")))
            }
            _ => {
                let (ls, rs, res) = (n("ls"), n("rs"), n("res"));
                s.np(NpFact::ClSimp(l, ls))?;
                s.np(NpFact::ClSimp(r, rs))?;
                s.np(NpFact::ClNeq(ls, rs))?;
                if case == "leq-t" {
                    s.np(NpFact::ClLeqTop(l, r, 2))?;
                    s.np(NpFact::ClLeqTop(r, l, res))
                } else {
                    shape(res <= 1)?;
                    s.np(NpFact::ClLeqTop(l, r, res))
                }
            }
        };
    }
    if let Some(case) = rule.strip_prefix("np-level-eql-") {
        // `isEquivList (us.drop j) (vs.drop j)` (`Kernel/Level.lean:171–175`).
        let (us, vs, j) = (n("us"), n("vs"), n("j"));
        let (m, k) = (array("us")?.len, array("vs")?.len);
        return match case {
            "both-end" => shape(m <= j && k <= j),
            "one-end" => shape(match n("side") {
                0 => m <= j && j < k,
                1 => j < m && k <= j,
                _ => false,
            }),
            _ => {
                let (a, b, res) = (n("a"), n("b"), n("res"));
                s.premise(Fact::LGet(us, j, a))?;
                s.premise(Fact::LGet(vs, j, b))?;
                if case == "step-t" {
                    s.np(NpFact::ClEq(a, b, 2))?;
                    s.np(NpFact::ClEqL(us, vs, j + 1, res))
                } else {
                    shape(res <= 1)?;
                    s.np(NpFact::ClEq(a, b, res))
                }
            }
        };
    }
    Err(Error(format!("unsupported level rule {rule}")))
}

/// The offset of the `Int` encoding (`docs/nested-public/contract.md` §0).
const BIAS: u64 = 1 << 20;

/// `leqCore f l r diff` (`Kernel/Level.lean:87–125`): the case the `np-level-leq-` rule names.
fn leq(s: &Structural, row: &RuleInstance, stores: &Stores<'_>, case: &str) -> Result<()> {
    let n = |name| number(&row.fields, name);
    let node = |id| stores.levels.get(id).map(|l| &l.node);
    let shape = |ok: bool| require(ok, &format!("{} shape mismatch", row.rule));
    let guard = |ok: bool| require(ok, &format!("{} guard fails", row.rule));
    let d = n("diff");
    require(
        0 < d && d < 2 * BIAS,
        &format!("{} diff outside the Int encoding", row.rule),
    )?;
    if case == "fuel0" {
        return Ok(());
    }
    let f = n("f");
    require(f >= 1, &format!("{} at fuel 0", row.rule))?;
    let call = |a, b, d, res| s.np(NpFact::ClLeq(f - 1, a, b, d, res));
    let nonneg = d >= BIAS;
    let (lid, rid) = (n("l"), n("r"));
    let (l, r) = (node(lid)?, node(rid)?);
    let (lzero, rzero) = (*l == LevelNode::Zero, *r == LevelNode::Zero);
    match case {
        "ztrue" => {
            shape(lzero)?;
            guard(nonneg)
        }
        "zfalse" => {
            shape(rzero)?;
            guard(!nonneg)
        }
        "pp" => {
            let (LevelNode::Param { index: a }, LevelNode::Param { index: x }) = (l, r) else {
                return shape(false);
            };
            shape(n("res") == 1 + u64::from(a == x && nonneg))
        }
        "pz" => {
            shape(matches!(l, LevelNode::Param { .. }) && rzero)?;
            guard(nonneg)
        }
        "zp" => {
            shape(lzero && matches!(r, LevelNode::Param { .. }))?;
            guard(!nonneg)?;
            shape(n("res") == 1 + u64::from(nonneg))
        }
        "succl" => {
            let LevelNode::Succ { level: x } = *l else {
                return shape(false);
            };
            guard(!rzero || nonneg)?;
            call(x, rid, d - 1, n("res"))
        }
        "succr" => {
            guard(!matches!(l, LevelNode::Succ { .. }))?;
            guard(!lzero || !nonneg)?;
            let LevelNode::Succ { level: y } = *r else {
                return shape(false);
            };
            call(lid, y, d + 1, n("res"))
        }
        "maxl-t" | "maxl-f" | "maxl-n" => {
            let LevelNode::Max { left: a, right: b } = *l else {
                return shape(false);
            };
            guard(!matches!(r, LevelNode::Succ { .. }))?;
            guard(!rzero || nonneg)?;
            match case {
                "maxl-t" => {
                    call(a, rid, d, 2)?;
                    call(b, rid, d, n("res"))
                }
                "maxl-f" => call(a, rid, d, 1),
                _ => call(a, rid, d, 0),
            }
        }
        "pmax-t" | "pmax-f" | "pmax-n" | "zmax-t" | "zmax-f" | "zmax-n" => {
            if case.starts_with('p') {
                shape(matches!(l, LevelNode::Param { .. }))?;
            } else {
                shape(lzero)?;
                guard(!nonneg)?;
            }
            let LevelNode::Max { left: x, right: y } = *r else {
                return shape(false);
            };
            match &case[5..] {
                "t" => call(lid, x, d, 2),
                "f" => {
                    call(lid, x, d, 1)?;
                    call(lid, y, d, n("res"))
                }
                _ => call(lid, x, d, 0),
            }
        }
        "imaxeq" => {
            let (LevelNode::Imax { left: a, right: b }, LevelNode::Imax { left: x, right: y }) =
                (l, r)
            else {
                return shape(false);
            };
            shape(a == x && b == y)?;
            guard(nonneg)
        }
        _ => {
            // No case of `rest` before `| _, _` (`:97–108`) applies.
            guard(!matches!(l, LevelNode::Succ { .. } | LevelNode::Max { .. }))?;
            guard(!matches!(r, LevelNode::Succ { .. }))?;
            guard(
                !matches!(l, LevelNode::Zero | LevelNode::Param { .. })
                    || matches!(r, LevelNode::Imax { .. }),
            )?;
            guard(!lzero || !nonneg)?;
            guard(!rzero || nonneg)?;
            // For two `imax`, `a = x && b = y && diff ≥ 0` (`:112`) fails at the conjunct `w`.
            let w = n("w");
            match (l, r) {
                (LevelNode::Imax { left: a, right: b }, LevelNode::Imax { left: x, right: y }) => {
                    match w {
                        1 => s.np(NpFact::ClNeq(*a, *x))?,
                        2 => s.np(NpFact::ClNeq(*b, *y))?,
                        3 => guard(!nonneg)?,
                        _ => guard(false)?,
                    }
                }
                _ => guard(!(1..=3).contains(&w))?,
            }
            let right = |node: &LevelNode| match *node {
                LevelNode::Imax { left, right } => {
                    Ok(Some((left, right, stores.levels.get(right)?)))
                }
                _ => Ok::<_, Error>(None),
            };
            let (lr, rr) = (right(l)?, right(r)?);
            let deep = |side: &Option<(u64, u64, &vlean_cert::Level)>| {
                side.as_ref().is_some_and(|(_, _, child)| {
                    matches!(
                        child.node,
                        LevelNode::Param { .. } | LevelNode::Imax { .. } | LevelNode::Max { .. }
                    )
                })
            };
            let right_param = rr
                .as_ref()
                .is_some_and(|(_, _, child)| matches!(child.node, LevelNode::Param { .. }));
            // `.max (.imax p q) (.imax s t)`, checked node by node.
            let pair = |id, [p, q, t, u]: [u64; 4]| -> Result<()> {
                let LevelNode::Max { left, right } = *node(id)? else {
                    return shape(false);
                };
                shape(*node(left)? == LevelNode::Imax { left: p, right: q })?;
                shape(*node(right)? == LevelNode::Imax { left: t, right: u })
            };
            match case {
                // `| .imax _ (.param p), _ => byCases fuel p l r diff`, and the same on the right
                // when the first case does not apply.
                "ir-pl" | "ir-pr" => {
                    let param = |side: &Option<(u64, u64, &vlean_cert::Level)>| match side {
                        Some((_, _, child)) => match child.node {
                            LevelNode::Param { index } => Some(index),
                            _ => None,
                        },
                        None => None,
                    };
                    let p = if case == "ir-pl" {
                        param(&lr)
                    } else {
                        guard(param(&lr).is_none())?;
                        param(&rr)
                    };
                    let Some(p) = p else {
                        return shape(false);
                    };
                    s.np(NpFact::ClByCases(f - 1, p, lid, rid, d, n("res")))
                }
                "ir-ii" | "ir-im" => {
                    let Some((a, _, child)) = lr else {
                        return shape(false);
                    };
                    guard(!right_param)?;
                    match (case, &child.node) {
                        ("ir-ii", LevelNode::Imax { left: x, right: y }) => {
                            pair(n("l2"), [a, *y, *x, *y])?;
                            call(n("l2"), rid, d, n("res"))
                        }
                        ("ir-im", LevelNode::Max { left: x, right: y }) => {
                            pair(n("m"), [a, *x, a, *y])?;
                            s.np(NpFact::ClSimp(n("m"), n("ms")))?;
                            call(n("ms"), rid, d, n("res"))
                        }
                        _ => shape(false),
                    }
                }
                "ir-rii" | "ir-rim" => {
                    guard(!deep(&lr))?;
                    let Some((x, _, child)) = rr else {
                        return shape(false);
                    };
                    match (case, &child.node) {
                        ("ir-rii", LevelNode::Imax { left: j, right: k }) => {
                            pair(n("r2"), [x, *k, *j, *k])?;
                            call(lid, n("r2"), d, n("res"))
                        }
                        ("ir-rim", LevelNode::Max { left: j, right: k }) => {
                            pair(n("m"), [x, *j, x, *k])?;
                            s.np(NpFact::ClSimp(n("m"), n("ms")))?;
                            call(lid, n("ms"), d, n("res"))
                        }
                        _ => shape(false),
                    }
                }
                "ir-none" => guard(!deep(&lr) && !deep(&rr)),
                _ => Err(Error(format!("unsupported level rule {}", row.rule))),
            }
        }
    }
}
