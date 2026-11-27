//! The kernel's level order and normal form (`docs/rules.md` section 5).
//!
//! `LLt` is `is_norm_lt` of `kernel/level.cpp` with universe parameters ordered by position,
//! `LNorm` is `normalize`. A prover's sorted order and normal form are checked here: an `LLt`
//! fact is the only evidence that two levels differ, identifier equality the only evidence that
//! they agree. Recursion is well founded: order facts by the identifier of their first argument,
//! then for a `max` node `LDom` before `LNList` before `LNorm`, and for any other node `LNorm`
//! before `LDom` (`crates/vlean-circuit/src/rule/order.rs` gives the argument).

use vlean_cert::{ArrayNode, LevelNode, RuleInstance};

use super::{Fact, LevelShape, Structural};
use crate::{number, require, Error, Result, Stores};

pub(super) fn is_order(rule: &str) -> bool {
    ["llt-", "lflat-", "lnorm-", "lnlist-", "ldom-", "ldomn-"]
        .iter()
        .any(|prefix| rule.starts_with(prefix))
}

/// The kernel's `level_kind` order: zero, succ, max, imax, param.
fn kind_rank(node: &LevelNode) -> u8 {
    match node {
        LevelNode::Zero => 0,
        LevelNode::Succ { .. } => 1,
        LevelNode::Max { .. } => 2,
        LevelNode::Imax { .. } => 3,
        LevelNode::Param { .. } => 4,
    }
}

impl Structural {
    pub(super) fn validate_order(&self, row: &RuleInstance, stores: &Stores<'_>) -> Result<()> {
        use Fact::*;
        let rule = row.rule.as_str();
        let n = |name| number(&row.fields, name);
        let level = |name| stores.levels.get(n(name)).map(|l| &l.node);
        let node = |id| stores.levels.get(id).map(|l| &l.node);
        let is_max = |id| node(id).map(|l| matches!(l, LevelNode::Max { .. }));
        let is_zero = |id| node(id).map(|l| *l == LevelNode::Zero);
        let premise = |fact| self.premise(fact);
        match rule {
            r if r.starts_with("llt-") => {
                let (a, b, ka, kb) = (n("a"), n("b"), n("ka"), n("kb"));
                let (x, y) = if rule == "llt-offset" {
                    (n("base"), n("base"))
                } else {
                    (n("x"), n("y"))
                };
                premise(LOffset(a, x, ka))?;
                premise(LOffset(b, y, kb))?;
                let (left, right) = (node(x)?, node(y)?);
                match rule {
                    "llt-offset" => require(ka < kb, "equal bases need a smaller offset")?,
                    "llt-zero" | "llt-max" | "llt-imax" => {
                        let expected = match rule {
                            "llt-zero" => 0,
                            "llt-max" => 2,
                            _ => 3,
                        };
                        require(
                            kind_rank(left) == expected && kind_rank(left) < kind_rank(right),
                            "base kinds are not in the kernel's order",
                        )?;
                    }
                    "llt-param" => require(
                        *left == LevelNode::Param { index: n("i") }
                            && *right == LevelNode::Param { index: n("j") }
                            && n("i") < n("j"),
                        "parameters are not in order",
                    )?,
                    "llt-lhs" | "llt-rhs" => {
                        let (p, q, q_prime) = (n("p"), n("q"), n("q_prime"));
                        let p_prime = if rule == "llt-lhs" { n("p_prime") } else { p };
                        let shape = match left {
                            LevelNode::Max { .. } => LevelShape::Max,
                            LevelNode::Imax { .. } => LevelShape::Imax,
                            _ => {
                                return Err(Error(
                                    "order of binary levels needs binary bases".into(),
                                ))
                            }
                        };
                        require(
                            *left == shape.node(p, q) && *right == shape.node(p_prime, q_prime),
                            "binary level order shape mismatch",
                        )?;
                        premise(if rule == "llt-lhs" {
                            LLt(p, p_prime)
                        } else {
                            LLt(q, q_prime)
                        })?;
                    }
                    _ => return Err(Error("unsupported level order rule".into())),
                }
            }
            "lflat-leaf" => require(!is_max(n("t"))?, "a maximum is not a leaf")?,
            "lflat-l" | "lflat-r" => {
                let (a, b) = (n("a"), n("b"));
                require(
                    *level("m")? == LevelShape::Max.node(a, b),
                    "leaf step needs a maximum",
                )?;
                premise(LFlat(if rule == "lflat-l" { a } else { b }, n("t")))?;
            }
            "lnorm-arg" => {
                require(is_max(n("r"))?, "arguments of a non-maximum")?;
                premise(LFlat(n("r"), n("t")))?;
                premise(LNorm(n("t"), n("nt")))?;
                premise(LFlat(n("nt"), n("x")))?;
            }
            "lnorm-atom" | "lnorm-imax" | "lnorm-max" => {
                let (l, r, k) = (n("l"), n("r"), n("k"));
                premise(LOffset(l, r, k))?;
                match rule {
                    "lnorm-atom" => require(
                        matches!(node(r)?, LevelNode::Zero | LevelNode::Param { .. }),
                        "only zero and parameters are atoms",
                    )?,
                    "lnorm-imax" => {
                        let (a, b) = (n("a"), n("b"));
                        require(
                            *node(r)? == LevelShape::Imax.node(a, b),
                            "normal form of a non-imax",
                        )?;
                        premise(LNorm(a, n("a_prime")))?;
                        premise(LNorm(b, n("b_prime")))?;
                        premise(LIMaxS(n("a_prime"), n("b_prime"), n("m")))?;
                        premise(LOffset(n("m"), n("base"), n("km")))?;
                        premise(LOffset(n("n"), n("base"), n("km") + k))?;
                    }
                    _ => {
                        require(is_max(r)?, "normal form of a non-maximum")?;
                        premise(LNList(r, k, n("args"), n("n"), n("first"), n("maxoff")))?;
                        premise(LDom(r, n("args")))?;
                    }
                }
            }
            "lnlist-one" | "lnlist-snoc" => {
                let (r, k, x, base, kx) = (n("r"), n("k"), n("x"), n("base"), n("kx"));
                premise(LArg(r, x))?;
                premise(LOffset(x, base, kx))?;
                let prefix = if rule == "lnlist-one" {
                    n("nil")
                } else {
                    n("p")
                };
                require(
                    stores.level_arrays.get(n("args"))?.node
                        == ArrayNode::Snoc { prefix, entry: x },
                    "argument list does not end in its least argument",
                )?;
                if rule == "lnlist-one" {
                    require(
                        stores.level_arrays.get(prefix)?.node == ArrayNode::Nil,
                        "single argument list has a prefix",
                    )?;
                    premise(LOffset(n("out"), base, kx + k))?;
                } else {
                    let (y, base_y, m) = (n("y"), n("base_y"), n("m"));
                    require(
                        stores.level_arrays.get(prefix)?.node != ArrayNode::Nil,
                        "argument list step needs a nonempty prefix",
                    )?;
                    premise(LNList(r, k, prefix, n("o"), y, m))?;
                    premise(LOffset(y, base_y, n("ky")))?;
                    premise(LLt(base, base_y))?;
                    premise(LOffset(n("xs"), base, kx + k))?;
                    premise(LMaxS(n("xs"), n("o"), n("out")))?;
                    require(n("maxoff") == kx.max(m), "wrong largest offset")?;
                    require(
                        !is_zero(base)? || m < kx,
                        "a numeral is kept although another offset subsumes it",
                    )?;
                }
            }
            "ldom-max" | "ldomn-max" => {
                let (a, b, args) = (n("a"), n("b"), n("args"));
                require(
                    *level("m")? == LevelShape::Max.node(a, b),
                    "domination step needs a maximum",
                )?;
                for child in [a, b] {
                    premise(if rule == "ldom-max" {
                        LDom(child, args)
                    } else {
                        LDomN(child, args)
                    })?;
                }
            }
            "ldom-leaf" => {
                require(!is_max(n("t"))?, "a maximum is not a leaf")?;
                premise(LNorm(n("t"), n("nt")))?;
                premise(LDomN(n("nt"), n("args")))?;
            }
            "ldomn-leaf" => {
                let (a, x, base_a, base_x) = (n("a"), n("x"), n("base_a"), n("base_x"));
                require(!is_max(a)?, "a maximum is not a leaf")?;
                premise(LGet(n("args"), n("i"), x))?;
                premise(LOffset(a, base_a, n("ka")))?;
                premise(LOffset(x, base_x, n("kx")))?;
                require(
                    n("ka") <= n("kx") && (base_a == base_x || is_zero(base_a)?),
                    "argument is not dominated",
                )?;
            }
            _ => return Err(Error("unsupported level order rule".into())),
        }
        Ok(())
    }
}
