//! Replay of the `occur` rules of the nested public certificate (`docs/nested-public/occur.md`).

use vlean_cert::{ArrayNode, ExprNode, LevelNode, RuleInstance};

use super::NpFact;
use crate::structural::{Fact, Structural};
use crate::{hash, number, require, Error, Result, Stores};

/// The relation of an `occur` rule and the case it names (`np-occur-<relation>-<case>`).
fn split(rule: &str) -> Option<(&str, &str)> {
    rule.strip_prefix("np-occur-")?.split_once('-')
}

/// The fact a `occur` row concludes.
pub(super) fn conclusion(row: &RuleInstance) -> Option<NpFact> {
    let n = |name| number(&row.fields, name);
    let (relation, case) = split(&row.rule)?;
    Some(match relation {
        "occ" => {
            let bit = match case {
                "bvar" | "sort" | "lit" => 0,
                _ => n("bit"),
            };
            NpFact::NpOcc(n("e"), n("names"), n("lo"), n("hi"), bit)
        }
        "occany" => {
            let bit = if case == "end" { 0 } else { n("bit") };
            NpFact::NpOccAny(n("xs"), n("names"), n("lo"), n("hi"), n("j"), bit)
        }
        "ment" => {
            let bit = if case == "leaf" { 0 } else { n("bit") };
            NpFact::NpMent(n("e"), n("slots"), bit)
        }
        "pdm" => {
            let bit = if case == "other" { 0 } else { n("bit") };
            NpFact::NpPiDomMent(n("e"), n("slots"), bit)
        }
        "pdo" => {
            let (count, bit) = match case {
                "zero" => (0, 0),
                "short" => (n("n"), 0),
                _ => (n("n"), n("bit")),
            };
            NpFact::NpPiDomsOcc(n("e"), n("names"), n("lo"), n("hi"), count, bit)
        }
        "bocc" => {
            let bit = match case {
                "skip" | "fvar" | "sort" | "const" | "lit" => 0,
                _ => n("bit"),
            };
            NpFact::NpBOcc(n("e"), n("i"), bit)
        }
        "depth" => NpFact::NpDepth(n("e"), if case == "leaf" { 1 } else { n("n") }),
        "wsc" => NpFact::NpWsc(n("e"), n("d")),
        "wsca" => NpFact::NpWscA(n("xs"), n("d"), n("j")),
        "lplow" => NpFact::NpLpIn(n("e"), n("lo"), n("hi")),
        "lvlow" => NpFact::NpLvIn(n("l"), n("lo"), n("hi")),
        "lvlowa" => NpFact::NpLvInA(n("us"), n("lo"), n("hi")),
        "lbb" => NpFact::NpLBB(n("e"), n("k")),
        "nofv" => NpFact::NpNoFv(n("e")),
        "scopea" => NpFact::NpScopeA(n("xs"), n("d"), n("j")),
        "neq" => NpFact::NpNeq(n("x"), n("y")),
        _ => return None,
    })
}

/// Check an unranked `occur` row against the case of the function its rule names.
pub(super) fn validate(s: &Structural, row: &RuleInstance, stores: &Stores<'_>) -> Result<()> {
    let unsupported = || Err(Error(format!("unsupported occur rule {}", row.rule)));
    let Some((relation, case)) = split(&row.rule) else {
        return unsupported();
    };
    match relation {
        "occ" => occ(s, row, case, stores),
        "occany" => occany(s, row, case, stores),
        "ment" => ment(s, row, case, stores),
        "pdm" => pdm(s, row, case, stores),
        "pdo" => pdo(s, row, case, stores),
        "bocc" => bocc(s, row, case, stores),
        "depth" => depth(s, row, case, stores),
        "wsc" => wsc(s, row, case, stores),
        "wsca" => wsca(s, row, case, stores),
        "lplow" => lplow(s, row, case, stores),
        "lvlow" => lvlow(s, row, case, stores),
        "lvlowa" => lvlowa(s, row, case, stores),
        "lbb" => lbb(s, row, case, stores),
        "nofv" => nofv(s, row, case, stores),
        "scopea" => scopea(s, row, case, stores),
        "neq" => neq(s, row, case, stores),
        _ => unsupported(),
    }
}

/// The expression children of a compound node, in field order (a projection's target only).
fn children(node: &ExprNode) -> Option<Vec<u64>> {
    use ExprNode::*;
    Some(match *node {
        App { function, argument } => vec![function, argument],
        Lam { domain, body } | Pi { domain, body } => vec![domain, body],
        Let { ty, value, body } => vec![ty, value, body],
        Proj { target, .. } => vec![target],
        _ => return None,
    })
}

/// The constructor name of `node` as the rule cases spell it.
fn case_of(node: &ExprNode) -> &'static str {
    use ExprNode::*;
    match node {
        Bvar { .. } => "bvar",
        Fvar { .. } => "fvar",
        Sort { .. } => "sort",
        Const { .. } => "const",
        App { .. } => "app",
        Lam { .. } => "lam",
        Pi { .. } => "pi",
        Let { .. } => "let",
        Proj { .. } => "proj",
        Nat { .. } | Str { .. } => "lit",
    }
}

/// The child bits `b0, b1, …` of a row with `count` children, each 0 or 1, and their `||`.
fn any_bit(row: &RuleInstance, count: usize) -> Result<(Vec<u64>, u64)> {
    let bits: Vec<u64> = (0..count)
        .map(|k| number(&row.fields, &format!("b{k}")))
        .collect();
    require(bits.iter().all(|&b| b <= 1), "a child bit is not 0 or 1")?;
    let any = bits.contains(&1);
    Ok((bits, u64::from(any)))
}

/// `NpOcc`: con-leche `Expr.nestOcc names lo hi` (`Kernel/Inductives/Positivity.lean:259`).
fn occ(s: &Structural, row: &RuleInstance, case: &str, stores: &Stores<'_>) -> Result<()> {
    let n = |name| number(&row.fields, name);
    let shape = |ok: bool| require(ok, &format!("{} shape mismatch", row.rule));
    let node = &stores.expressions.get(n("e"))?.node;
    shape(case_of(node) == case)?;
    let (names, lo, hi) = (n("names"), n("lo"), n("hi"));
    match *node {
        ExprNode::Bvar { .. }
        | ExprNode::Sort { .. }
        | ExprNode::Nat { .. }
        | ExprNode::Str { .. } => Ok(()),
        ExprNode::Fvar { level, .. } => shape(n("bit") == u64::from(lo <= level && level < hi)),
        ExprNode::Const { slot, .. } => s.premise(Fact::Member(slot, names, n("bit"))),
        _ => {
            let kids = children(node).expect("a compound node");
            let (bits, any) = any_bit(row, kids.len())?;
            for (child, bit) in kids.into_iter().zip(bits) {
                s.np(NpFact::NpOcc(child, names, lo, hi, bit))?;
            }
            shape(n("bit") == any)
        }
    }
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

/// `NpOccAny`: `List.any` of `nestOcc names lo hi` over `xs.drop j`.
fn occany(s: &Structural, row: &RuleInstance, case: &str, stores: &Stores<'_>) -> Result<()> {
    let n = |name| number(&row.fields, name);
    let (xs, names, lo, hi, j) = (n("xs"), n("names"), n("lo"), n("hi"), n("j"));
    match case {
        "end" => require(
            stores.expression_arrays.get(xs)?.len <= j,
            "np-occur-occany-end before the end of the list",
        ),
        "step" => {
            let (bits, any) = any_bit(row, 2)?;
            s.premise(Fact::Get(xs, j, n("e")))?;
            s.np(NpFact::NpOcc(n("e"), names, lo, hi, bits[0]))?;
            s.np(NpFact::NpOccAny(xs, names, lo, hi, j + 1, bits[1]))?;
            require(n("bit") == any, "np-occur-occany-step shape mismatch")
        }
        _ => Err(Error(format!("unsupported occur rule {}", row.rule))),
    }
}

/// `NpMent`: `mentionsAny slots` (`fv/Spec/Rules/Families/NestedPublicLayout.lean:64`).
fn ment(s: &Structural, row: &RuleInstance, case: &str, stores: &Stores<'_>) -> Result<()> {
    let n = |name| number(&row.fields, name);
    let shape = |ok: bool| require(ok, &format!("{} shape mismatch", row.rule));
    let node = &stores.expressions.get(n("e"))?.node;
    let slots = n("slots");
    let named = case_of(node);
    match *node {
        _ if case == "leaf" => shape(matches!(named, "bvar" | "sort" | "lit")),
        ExprNode::Const { slot, .. } if case == "const" => {
            s.premise(Fact::Member(slot, slots, n("bit")))
        }
        ExprNode::Fvar { ty, .. } if case == "fvar" => s.np(NpFact::NpMent(ty, slots, n("bit"))),
        ExprNode::Proj {
            structure, target, ..
        } if case == "proj" => {
            let (bits, any) = any_bit(row, 2)?;
            s.premise(Fact::Member(structure, slots, bits[0]))?;
            s.np(NpFact::NpMent(target, slots, bits[1]))?;
            shape(n("bit") == any)
        }
        ExprNode::App { .. }
        | ExprNode::Lam { .. }
        | ExprNode::Pi { .. }
        | ExprNode::Let { .. }
            if case == named =>
        {
            let kids = children(node).expect("a compound node");
            let (bits, any) = any_bit(row, kids.len())?;
            for (child, bit) in kids.into_iter().zip(bits) {
                s.np(NpFact::NpMent(child, slots, bit))?;
            }
            shape(n("bit") == any)
        }
        _ => shape(false),
    }
}

/// `NpPiDomMent`: `piDomainsMention slots` (`NestedPublicLayout.lean:72`).
fn pdm(s: &Structural, row: &RuleInstance, case: &str, stores: &Stores<'_>) -> Result<()> {
    let n = |name| number(&row.fields, name);
    let shape = |ok: bool| require(ok, &format!("{} shape mismatch", row.rule));
    let slots = n("slots");
    match (case, &stores.expressions.get(n("e"))?.node) {
        ("pi", &ExprNode::Pi { domain, body }) => {
            let (bits, any) = any_bit(row, 2)?;
            s.np(NpFact::NpMent(domain, slots, bits[0]))?;
            s.np(NpFact::NpPiDomMent(body, slots, bits[1]))?;
            shape(n("bit") == any)
        }
        ("other", node) => shape(!matches!(node, ExprNode::Pi { .. })),
        _ => shape(false),
    }
}

/// `NpPiDomsOcc`: con-leche `Expr.piDomsOcc names lo hi n` (`Kernel/Inductives/Positivity.lean:1000`).
fn pdo(s: &Structural, row: &RuleInstance, case: &str, stores: &Stores<'_>) -> Result<()> {
    let n = |name| number(&row.fields, name);
    let shape = |ok: bool| require(ok, &format!("{} shape mismatch", row.rule));
    let (names, lo, hi) = (n("names"), n("lo"), n("hi"));
    let node = &stores.expressions.get(n("e"))?.node;
    match (case, node) {
        // `| 0, _ => false`: nothing inspected; `e` is a stored `Expr`, read above.
        ("zero", _) => Ok(()),
        ("pi", &ExprNode::Pi { domain, body }) => {
            let count = n("n");
            shape(count >= 1)?;
            let (bits, any) = any_bit(row, 2)?;
            s.np(NpFact::NpOcc(domain, names, lo, hi, bits[0]))?;
            s.np(NpFact::NpPiDomsOcc(body, names, lo, hi, count - 1, bits[1]))?;
            shape(n("bit") == any)
        }
        ("short", node) => shape(n("n") >= 1 && !matches!(node, ExprNode::Pi { .. })),
        _ => shape(false),
    }
}

/// `NpBOcc`: con-leche `Expr.hasLooseBVarB i e` (`Kernel/CoreDefs.lean:878–891`).
fn bocc(s: &Structural, row: &RuleInstance, case: &str, stores: &Stores<'_>) -> Result<()> {
    let n = |name| number(&row.fields, name);
    let shape = |ok: bool| require(ok, &format!("{} shape mismatch", row.rule));
    let i = n("i");
    let expr = stores.expressions.get(n("e"))?;
    if case == "skip" {
        return require(
            expr.lbr <= i,
            "np-occur-bocc-skip: a loose bound variable at or above i",
        );
    }
    require(
        expr.lbr > i,
        &format!("{}: no loose bound variable at or above i", row.rule),
    )?;
    let node = &expr.node;
    shape(case_of(node) == case)?;
    match *node {
        ExprNode::Bvar { index } => shape(n("bit") == u64::from(i == index)),
        ExprNode::Fvar { .. }
        | ExprNode::Sort { .. }
        | ExprNode::Const { .. }
        | ExprNode::Nat { .. }
        | ExprNode::Str { .. } => Ok(()),
        _ => {
            let kids = children(node).expect("a compound node");
            let count = kids.len();
            let binder = matches!(
                node,
                ExprNode::Lam { .. } | ExprNode::Pi { .. } | ExprNode::Let { .. }
            );
            let (bits, any) = any_bit(row, count)?;
            for (k, (child, bit)) in kids.into_iter().zip(bits).enumerate() {
                let depth = if binder && k + 1 == count { i + 1 } else { i };
                s.np(NpFact::NpBOcc(child, depth, bit))?;
            }
            shape(n("bit") == any)
        }
    }
}

/// `NpDepth`: con-leche `Expr.depth` (`Kernel/Inductives/Positivity.lean:319`).
fn depth(s: &Structural, row: &RuleInstance, case: &str, stores: &Stores<'_>) -> Result<()> {
    let n = |name| number(&row.fields, name);
    let shape = |ok: bool| require(ok, &format!("{} shape mismatch", row.rule));
    let node = &stores.expressions.get(n("e"))?.node;
    match children(node) {
        None => shape(case == "leaf"),
        Some(kids) => {
            shape(case_of(node) == case)?;
            let mut deepest = 0;
            for (k, child) in kids.into_iter().enumerate() {
                let d = number(&row.fields, &format!("n{k}"));
                s.np(NpFact::NpDepth(child, d))?;
                deepest = deepest.max(d);
            }
            shape(n("n") == deepest + 1)
        }
    }
}

/// `NpWsc`: con-leche `WScoped d e` (`Verify/Shift.lean:93`).
fn wsc(s: &Structural, row: &RuleInstance, case: &str, stores: &Stores<'_>) -> Result<()> {
    let n = |name| number(&row.fields, name);
    let shape = |ok: bool| require(ok, &format!("{} shape mismatch", row.rule));
    let d = n("d");
    let node = &stores.expressions.get(n("e"))?.node;
    match *node {
        ExprNode::Fvar { level, ty } if case == "fvar" => {
            require(level < d, "np-occur-wsc-fvar: the variable is out of scope")?;
            s.np(NpFact::NpWsc(ty, level))
        }
        ExprNode::Bvar { .. }
        | ExprNode::Sort { .. }
        | ExprNode::Const { .. }
        | ExprNode::Nat { .. }
        | ExprNode::Str { .. } => shape(case_of(node) == case),
        ExprNode::Fvar { .. } => shape(false),
        _ => {
            shape(case_of(node) == case)?;
            for child in children(node).expect("a compound node") {
                s.np(NpFact::NpWsc(child, d))?;
            }
            Ok(())
        }
    }
}

/// `NpWscA`: `WScoped d` for every entry of `xs.drop j`.
fn wsca(s: &Structural, row: &RuleInstance, case: &str, stores: &Stores<'_>) -> Result<()> {
    let n = |name| number(&row.fields, name);
    let (xs, d, j) = (n("xs"), n("d"), n("j"));
    match case {
        "end" => require(
            stores.expression_arrays.get(xs)?.len <= j,
            "np-occur-wsca-end before the end of the list",
        ),
        "step" => {
            s.premise(Fact::Get(xs, j, n("e")))?;
            s.np(NpFact::NpWsc(n("e"), d))?;
            s.np(NpFact::NpWscA(xs, d, j + 1))
        }
        _ => Err(Error(format!("unsupported occur rule {}", row.rule))),
    }
}

/// `NpLpIn`: con-leche `Expr.allLevelParamsDefined` (`Kernel/Level.lean:254–265`) at the
/// positional range `[lo, hi)`.
fn lplow(s: &Structural, row: &RuleInstance, case: &str, stores: &Stores<'_>) -> Result<()> {
    let n = |name| number(&row.fields, name);
    let shape = |ok: bool| require(ok, &format!("{} shape mismatch", row.rule));
    let (lo, hi) = (n("lo"), n("hi"));
    if case == "bound" {
        let node = stores.expressions.get(number(&row.fields, "e"))?;
        return shape(lo == 0 && node.lpb <= hi);
    }
    let node = &stores.expressions.get(n("e"))?.node;
    shape(case_of(node) == case)?;
    match *node {
        ExprNode::Bvar { .. } | ExprNode::Nat { .. } | ExprNode::Str { .. } => Ok(()),
        ExprNode::Fvar { ty, .. } => s.np(NpFact::NpLpIn(ty, lo, hi)),
        ExprNode::Sort { level } => s.np(NpFact::NpLvIn(level, lo, hi)),
        ExprNode::Const { levels, .. } => s.np(NpFact::NpLvInA(levels, lo, hi)),
        _ => {
            for child in children(node).expect("a compound node") {
                s.np(NpFact::NpLpIn(child, lo, hi))?;
            }
            Ok(())
        }
    }
}

/// `NpLvIn`: con-leche `Level.allParamsDefined` (`Kernel/Level.lean:45–49`) at `[lo, hi)`.
fn lvlow(s: &Structural, row: &RuleInstance, case: &str, stores: &Stores<'_>) -> Result<()> {
    let n = |name| number(&row.fields, name);
    let shape = |ok: bool| require(ok, &format!("{} shape mismatch", row.rule));
    let (lo, hi) = (n("lo"), n("hi"));
    match (case, &stores.levels.get(n("l"))?.node) {
        ("zero", LevelNode::Zero) => Ok(()),
        ("succ", &LevelNode::Succ { level }) => s.np(NpFact::NpLvIn(level, lo, hi)),
        ("max", &LevelNode::Max { left, right }) | ("imax", &LevelNode::Imax { left, right }) => {
            s.np(NpFact::NpLvIn(left, lo, hi))?;
            s.np(NpFact::NpLvIn(right, lo, hi))
        }
        ("param", &LevelNode::Param { index }) => require(
            lo <= index && index < hi,
            "np-occur-lvlow-param: a parameter outside lo..hi",
        ),
        _ => shape(false),
    }
}

/// `NpLvInA`: core `List.all` of `Level.allParamsDefined` at `[lo, hi)`, by `[]` and `a :: as`.
fn lvlowa(s: &Structural, row: &RuleInstance, case: &str, stores: &Stores<'_>) -> Result<()> {
    let n = |name| number(&row.fields, name);
    let (us, lo, hi) = (n("us"), n("lo"), n("hi"));
    match case {
        "nil" => require(
            stores.level_arrays.get(us)?.node == ArrayNode::Nil,
            "np-occur-lvlowa-nil on a nonempty list",
        ),
        "cons" => {
            let (nil, single, a, rest) = (n("nil"), n("single"), n("a"), n("rest"));
            require(
                stores.level_arrays.get(nil)?.node == ArrayNode::Nil
                    && stores.level_arrays.get(single)?.node
                        == ArrayNode::Snoc {
                            prefix: nil,
                            entry: a,
                        },
                "np-occur-lvlowa-cons shape mismatch",
            )?;
            s.np(NpFact::LConcat(single, rest, us))?;
            s.np(NpFact::NpLvIn(a, lo, hi))?;
            s.np(NpFact::NpLvInA(rest, lo, hi))
        }
        _ => Err(Error(format!("unsupported occur rule {}", row.rule))),
    }
}

/// `NpLBB`: con-leche `looseBVarsBounded k e` (`Kernel/ExprOps.lean:47–56`).
fn lbb(s: &Structural, row: &RuleInstance, case: &str, stores: &Stores<'_>) -> Result<()> {
    let n = |name| number(&row.fields, name);
    let shape = |ok: bool| require(ok, &format!("{} shape mismatch", row.rule));
    let k = n("k");
    if case == "bound" {
        let node = stores.expressions.get(number(&row.fields, "e"))?;
        return shape(node.lbr <= k);
    }
    let node = &stores.expressions.get(n("e"))?.node;
    shape(case_of(node) == case)?;
    match *node {
        ExprNode::Bvar { index } => require(index < k, "np-occur-lbb-bvar: a loose bound variable"),
        ExprNode::Fvar { .. }
        | ExprNode::Sort { .. }
        | ExprNode::Const { .. }
        | ExprNode::Nat { .. }
        | ExprNode::Str { .. } => Ok(()),
        _ => {
            let binder = matches!(
                node,
                ExprNode::Lam { .. } | ExprNode::Pi { .. } | ExprNode::Let { .. }
            );
            let kids = children(node).expect("a compound node");
            let count = kids.len();
            for (j, child) in kids.into_iter().enumerate() {
                let depth = if binder && j + 1 == count { k + 1 } else { k };
                s.np(NpFact::NpLBB(child, depth))?;
            }
            Ok(())
        }
    }
}

/// `NpNoFv`: con-leche `hasFvar e = false` (`Kernel/ExprOps.lean:61–67`).
fn nofv(s: &Structural, row: &RuleInstance, case: &str, stores: &Stores<'_>) -> Result<()> {
    let shape = |ok: bool| require(ok, &format!("{} shape mismatch", row.rule));
    if case == "bound" {
        let node = stores.expressions.get(number(&row.fields, "e"))?;
        return shape(node.fvb == 0);
    }
    let node = &stores.expressions.get(number(&row.fields, "e"))?.node;
    shape(case_of(node) == case && case != "fvar")?;
    for child in children(node).unwrap_or_default() {
        s.np(NpFact::NpNoFv(child))?;
    }
    Ok(())
}

/// `NpScopeA`: `(xs.drop j).all (fun x => x.bvarB == 0 && x.fvarB ≤ d)`.
fn scopea(s: &Structural, row: &RuleInstance, case: &str, stores: &Stores<'_>) -> Result<()> {
    let n = |name| number(&row.fields, name);
    let (xs, d, j) = (n("xs"), n("d"), n("j"));
    match case {
        "nil" => require(
            stores.expression_arrays.get(xs)?.len <= j,
            "np-occur-scopea-nil before the end of the list",
        ),
        "cons" => {
            let x = n("x");
            s.premise(Fact::Get(xs, j, x))?;
            let entry = stores.expressions.get(x)?;
            require(
                entry.lbr == 0 && entry.fvb <= d,
                "np-occur-scopea-cons: an entry out of scope",
            )?;
            s.np(NpFact::NpScopeA(xs, d, j + 1))
        }
        _ => Err(Error(format!("unsupported occur rule {}", row.rule))),
    }
}

/// `NpNeq`: the failing case of con-leche `Expr.decEq` (`Kernel/Expr.lean:884`) or
/// `Literal.decEq` (`:144`) that the rule names.
fn neq(s: &Structural, row: &RuleInstance, form: &str, stores: &Stores<'_>) -> Result<()> {
    let n = |name| number(&row.fields, name);
    let rule = row.rule.as_str();
    let shape = |ok: bool| require(ok, &format!("{rule} shape mismatch"));
    let neq = |a, b| s.np(NpFact::NpNeq(a, b));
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
