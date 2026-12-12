//! Replay of the `shift` rules of the nested public certificate (`docs/nested-public/shift.md`).

use vlean_cert::{ArrayNode, ExprNode, Id, LevelNode, RuleInstance};

use super::NpFact;
use crate::structural::{Fact, Structural};
use crate::{natural, number, require, Error, Result, Stores};

/// The fact a `shift` row concludes.
pub(super) fn conclusion(row: &RuleInstance) -> Option<NpFact> {
    let n = |name| number(&row.fields, name);
    // The cases that return their input have no `out` field.
    let out = || {
        if row.fields.contains_key("out") {
            n("out")
        } else {
            n("e")
        }
    };
    Some(match row.rule.as_str() {
        "np-shift-reverse-nil" => NpFact::NpReverse(n("nil"), n("nil")),
        "np-shift-reverse-cons" => NpFact::NpReverse(n("vs"), n("xs")),
        "np-shift-inst1-eq" => NpFact::NpInst1(n("e"), n("v"), n("d"), n("v")),
        rule if rule.starts_with("np-shift-inst1-") => {
            NpFact::NpInst1(n("e"), n("v"), n("d"), out())
        }
        rule if rule.starts_with("np-shift-instl-") => {
            NpFact::NpInstL(n("e"), n("vs"), n("d"), out())
        }
        rule if rule.starts_with("np-shift-lift-") => NpFact::NpLift(n("e"), n("n"), n("c"), out()),
        rule if rule.starts_with("np-shift-instlift-") => {
            NpFact::NpInstLift(n("e"), n("vs"), n("d"), out())
        }
        "np-shift-drop-zero" => NpFact::NpDrop(n("e"), 0, n("e")),
        "np-shift-drop-step" => NpFact::NpDrop(n("e"), n("n"), n("out")),
        rule if rule.starts_with("np-shift-abs1-") => NpFact::NpAbs1(n("e"), n("i"), n("k"), out()),
        "np-shift-abspre-zero" => NpFact::NpAbsPre(0, n("c"), n("e"), n("e")),
        rule if rule.starts_with("np-shift-range-") => {
            NpFact::NpRange(n("e"), n("i"), n("n"), n("c"), out())
        }
        "np-shift-abspre-step" | "np-shift-abspre-range" => {
            NpFact::NpAbsPre(n("n"), n("c"), n("e"), n("out"))
        }
        rule if rule.starts_with("np-shift-linst-") => NpFact::NpLInst(n("e"), n("us"), out()),
        "np-shift-map-go-nil" | "np-shift-map-hole-go-nil" => {
            let op = if row.rule == "np-shift-map-go-nil" {
                3
            } else {
                12
            };
            NpFact::NpMap(op, n("n1"), 0, n("n3"), n("ea"), n("la"), n("xs"), n("ea"))
        }
        "np-shift-map-go-cons" | "np-shift-map-hole-go-cons" => {
            let op = if row.rule == "np-shift-map-go-cons" {
                3
            } else {
                12
            };
            NpFact::NpMap(op, n("n1"), 0, n("n3"), n("ea"), n("la"), n("xs"), n("ys"))
        }
        "np-shift-map-nil" => NpFact::NpMap(
            n("op"),
            n("n1"),
            n("n2"),
            n("n3"),
            n("ea"),
            n("la"),
            n("xs"),
            n("ys"),
        ),
        rule if rule.starts_with("np-shift-map-") => NpFact::NpMap(
            map_code(rule.strip_prefix("np-shift-map-")?)?,
            n("n1"),
            n("n2"),
            n("n3"),
            n("ea"),
            n("la"),
            n("xs"),
            n("ys"),
        ),
        "np-shift-closet-nil" => NpFact::NpCloseT(n("ds"), n("j"), n("i"), n("body"), n("out")),
        "np-shift-closet-cons" => NpFact::NpCloseT(n("ds"), n("j"), n("i"), n("body"), n("out")),
        "np-shift-closel-nil" => NpFact::NpCloseL(n("ds"), n("j"), n("i"), n("body"), n("out")),
        "np-shift-closel-cons" => NpFact::NpCloseL(n("ds"), n("j"), n("i"), n("body"), n("out")),
        _ => return None,
    })
}

/// Check an unranked `shift` row: the case of the con-leche or core function
/// (`docs/nested-public/contract.md` §1.1) that the rule names.
pub(super) fn validate(s: &Structural, row: &RuleInstance, stores: &Stores<'_>) -> Result<()> {
    if let Some((rel, case)) = row
        .rule
        .strip_prefix("np-shift-")
        .and_then(|r| r.split_once('-'))
    {
        let r = Row { row, stores };
        if case == "skip" {
            let e = stores.expressions.get(r.n("e"))?;
            let ok = match rel {
                "inst1" | "instl" | "instlift" => e.lbr <= r.n("d"),
                "lift" => e.lbr <= r.n("c"),
                "abs1" | "range" => e.fvb <= r.n("i"),
                "linst" => e.lpb == 0,
                _ => false,
            };
            return require(ok, &format!("{} shift bound", row.rule));
        }
        match (rel, case) {
            ("inst1" | "instl" | "lift" | "instlift", "fvar" | "sort" | "const" | "lit")
            | ("abs1", "bvar" | "sort" | "const" | "lit")
            | ("linst", "bvar" | "lit") => return r.same(case),
            ("inst1", "below") => return r.below("i", "d"),
            ("lift", "below") => return r.below("i", "c"),
            ("instl" | "instlift", "below") => return r.below("j", "d"),
            _ => {}
        }
    }
    if row.rule == "np-shift-reverse-nil" {
        return super::tele::nil(stores, number(&row.fields, "nil"), &row.rule);
    }
    if row.rule == "np-shift-reverse-cons" {
        let r = Row { row, stores };
        let [vs, xs, x, tail, p, nil, single] =
            ["vs", "xs", "x", "tail", "p", "nil", "single"].map(|k| r.n(k));
        super::tele::cons(s, stores, [nil, single, x, tail, vs], &row.rule)?;
        r.shape(
            stores.expression_arrays.get(xs)?.node
                == ArrayNode::Snoc {
                    prefix: p,
                    entry: x,
                },
        )?;
        return s.np(NpFact::NpReverse(tail, p));
    }
    if row.rule == "np-shift-instl-fvhit" {
        let r = Row { row, stores };
        let [j, d] = ["j", "d"].map(|k| r.n(k));
        r.shape(
            *r.expr("e")? == ExprNode::Bvar { index: j }
                && d <= j
                && matches!(r.expr("out")?, ExprNode::Fvar { .. }),
        )?;
        let xs = r.n("xs");
        s.np(NpFact::NpReverse(r.n("vs"), xs))?;
        let len = stores.expression_arrays.get(xs)?.len;
        r.shape(j - d < len)?;
        return s.premise(Fact::Get(xs, len - 1 - (j - d), r.n("out")));
    }
    if let Some(case) = row.rule.strip_prefix("np-shift-instl-") {
        return instl(s, row, stores, case);
    }
    if let Some(case) = row.rule.strip_prefix("np-shift-lift-") {
        return lift(s, row, stores, case);
    }
    if let Some(case) = row.rule.strip_prefix("np-shift-instlift-") {
        return instlift(s, row, stores, case);
    }
    if let Some(case) = row.rule.strip_prefix("np-shift-drop-") {
        return drop(s, row, stores, case);
    }
    if let Some(case) = row.rule.strip_prefix("np-shift-abs1-") {
        return abs1(s, row, stores, case);
    }
    if let Some(case) = row.rule.strip_prefix("np-shift-range-") {
        let r = Row { row, stores };
        let [i, n, c] = ["i", "n", "c"].map(|k| r.n(k));
        if matches!(case, "keep" | "hit") {
            let ExprNode::Fvar { level, .. } = *r.expr("e")? else {
                return r.shape(false);
            };
            r.shape(level == r.n("idx"))?;
            if case == "keep" {
                return r.shape(level >= i + n);
            }
            r.shape(i <= level && level < i + n)?;
            return r.shape(
                *r.expr("out")?
                    == ExprNode::Bvar {
                        index: natural(c + i + n - 1 - level)?,
                    },
            );
        }
        return r.congruence(s, case, |x, under, y| {
            Ok(NpFact::NpRange(x, i, n, natural(c + under)?, y))
        });
    }
    if row.rule == "np-shift-abspre-range" {
        let r = Row { row, stores };
        return s.np(NpFact::NpRange(r.n("e"), 0, r.n("n"), r.n("c"), r.n("out")));
    }
    if let Some(case) = row.rule.strip_prefix("np-shift-abspre-") {
        return abspre(s, row, stores, case);
    }
    if let Some(case) = row.rule.strip_prefix("np-shift-linst-") {
        return linst(s, row, stores, case);
    }
    if let Some(case) = row.rule.strip_prefix("np-shift-map-") {
        return map(s, row, stores, case);
    }
    if let Some(case) = row.rule.strip_prefix("np-shift-closet-") {
        return close(s, row, stores, case, NpFact::NpCloseT, true);
    }
    if let Some(case) = row.rule.strip_prefix("np-shift-closel-") {
        return close(s, row, stores, case, NpFact::NpCloseL, false);
    }
    let n = |name| number(&row.fields, name);
    let expr = |name| stores.expressions.get(n(name)).map(|e| &e.node);
    let (v, d) = (n("v"), n("d"));
    let inst1 = |e, out, d| s.np(NpFact::NpInst1(e, v, d, out));
    let shape = |ok: bool| require(ok, &format!("{} shape mismatch", row.rule));
    match row.rule.as_str() {
        "np-shift-inst1-eq" => shape(*expr("e")? == ExprNode::Bvar { index: d }),
        "np-shift-inst1-gt" => {
            let i = n("i");
            shape(*expr("e")? == ExprNode::Bvar { index: i } && i > d)?;
            shape(*expr("out")? == ExprNode::Bvar { index: i - 1 })
        }
        "np-shift-inst1-app" => {
            let [f, a, f2, a2] = ["f", "a", "f_prime", "a_prime"].map(n);
            shape(
                *expr("e")?
                    == ExprNode::App {
                        function: f,
                        argument: a,
                    },
            )?;
            shape(
                *expr("out")?
                    == ExprNode::App {
                        function: f2,
                        argument: a2,
                    },
            )?;
            inst1(f, f2, d)?;
            inst1(a, a2, d)
        }
        "np-shift-inst1-lam" | "np-shift-inst1-pi" => {
            let [t, b, t2, b2] = ["t", "b", "t_prime", "b_prime"].map(n);
            let (node, image) = if row.rule == "np-shift-inst1-lam" {
                (
                    ExprNode::Lam { domain: t, body: b },
                    ExprNode::Lam {
                        domain: t2,
                        body: b2,
                    },
                )
            } else {
                (
                    ExprNode::Pi { domain: t, body: b },
                    ExprNode::Pi {
                        domain: t2,
                        body: b2,
                    },
                )
            };
            shape(*expr("e")? == node && *expr("out")? == image)?;
            inst1(t, t2, d)?;
            inst1(b, b2, natural(d + 1)?)
        }
        "np-shift-inst1-let" => {
            let [t, x, b, t2, x2, b2] = ["t", "x", "b", "t_prime", "x_prime", "b_prime"].map(n);
            shape(
                *expr("e")?
                    == ExprNode::Let {
                        ty: t,
                        value: x,
                        body: b,
                    },
            )?;
            shape(
                *expr("out")?
                    == ExprNode::Let {
                        ty: t2,
                        value: x2,
                        body: b2,
                    },
            )?;
            inst1(t, t2, d)?;
            inst1(x, x2, d)?;
            inst1(b, b2, natural(d + 1)?)
        }
        "np-shift-inst1-proj" => {
            let (t, t2) = (n("t"), n("t_prime"));
            let ExprNode::Proj {
                structure,
                index,
                target,
            } = *expr("e")?
            else {
                return shape(false);
            };
            shape(target == t)?;
            shape(
                *expr("out")?
                    == ExprNode::Proj {
                        structure,
                        index,
                        target: t2,
                    },
            )?;
            inst1(t, t2, d)
        }
        _ => Err(Error(format!("unsupported shift rule {}", row.rule))),
    }
}

/// The fields of a row, the store record of an expression field, and a shape check.
struct Row<'r, 's> {
    row: &'r RuleInstance,
    stores: &'r Stores<'s>,
}

impl Row<'_, '_> {
    fn n(&self, name: &str) -> u64 {
        number(&self.row.fields, name)
    }

    fn expr(&self, name: &str) -> Result<&ExprNode> {
        self.stores.expressions.get(self.n(name)).map(|e| &e.node)
    }

    fn shape(&self, ok: bool) -> Result<()> {
        require(ok, &format!("{} shape mismatch", self.row.rule))
    }

    /// A case that returns its input, at a term of the kind `case` names (`lit`: a natural or
    /// string literal).
    fn same(&self, case: &str) -> Result<()> {
        let node = self.expr("e")?;
        self.shape(match case {
            "bvar" => matches!(node, ExprNode::Bvar { .. }),
            "fvar" => matches!(node, ExprNode::Fvar { .. }),
            "sort" => matches!(node, ExprNode::Sort { .. }),
            "const" => matches!(node, ExprNode::Const { .. }),
            _ => matches!(node, ExprNode::Nat { .. } | ExprNode::Str { .. }),
        })
    }

    /// The case `.bvar i` with `i` (the field `index`) below the field `cutoff`.
    fn below(&self, index: &str, cutoff: &str) -> Result<()> {
        let i = self.n(index);
        self.shape(*self.expr("e")? == ExprNode::Bvar { index: i } && i < self.n(cutoff))
    }

    /// The congruence case `case` (`app`, `lam`, `pi`, `let`, `proj`) of a walk: `e` and `out`
    /// have that shape, every child `x` has the image `x'`, and `fact(x, under, x')` holds for the
    /// child under `under` more binders.
    fn congruence(
        &self,
        s: &Structural,
        case: &str,
        fact: impl Fn(Id, u64, Id) -> Result<NpFact>,
    ) -> Result<()> {
        let n = |name| self.n(name);
        let (node, image, children): (ExprNode, ExprNode, &[(&str, &str, u64)]) = match case {
            "app" => (
                ExprNode::App {
                    function: n("f"),
                    argument: n("a"),
                },
                ExprNode::App {
                    function: n("f_prime"),
                    argument: n("a_prime"),
                },
                &[("f", "f_prime", 0), ("a", "a_prime", 0)],
            ),
            "lam" => (
                ExprNode::Lam {
                    domain: n("t"),
                    body: n("b"),
                },
                ExprNode::Lam {
                    domain: n("t_prime"),
                    body: n("b_prime"),
                },
                &[("t", "t_prime", 0), ("b", "b_prime", 1)],
            ),
            "pi" => (
                ExprNode::Pi {
                    domain: n("t"),
                    body: n("b"),
                },
                ExprNode::Pi {
                    domain: n("t_prime"),
                    body: n("b_prime"),
                },
                &[("t", "t_prime", 0), ("b", "b_prime", 1)],
            ),
            "let" => (
                ExprNode::Let {
                    ty: n("t"),
                    value: n("x"),
                    body: n("b"),
                },
                ExprNode::Let {
                    ty: n("t_prime"),
                    value: n("x_prime"),
                    body: n("b_prime"),
                },
                &[
                    ("t", "t_prime", 0),
                    ("x", "x_prime", 0),
                    ("b", "b_prime", 1),
                ],
            ),
            "proj" => {
                let ExprNode::Proj {
                    structure, index, ..
                } = *self.expr("e")?
                else {
                    return self.shape(false);
                };
                (
                    ExprNode::Proj {
                        structure,
                        index,
                        target: n("t"),
                    },
                    ExprNode::Proj {
                        structure,
                        index,
                        target: n("t_prime"),
                    },
                    &[("t", "t_prime", 0)],
                )
            }
            _ => return Err(Error(format!("unsupported shift rule {}", self.row.rule))),
        };
        self.shape(*self.expr("e")? == node && *self.expr("out")? == image)?;
        for &(x, y, under) in children {
            s.np(fact(n(x), under, n(y))?)?;
        }
        Ok(())
    }

    /// The `bvar j` cases of `instantiateList` and `instantiateLift` with `d <= j`: the length of
    /// `vs`, after checking `e = bvar j`.
    fn list_var(&self) -> Result<u64> {
        let (j, d) = (self.n("j"), self.n("d"));
        self.shape(*self.expr("e")? == ExprNode::Bvar { index: j } && d <= j)?;
        Ok(self.stores.expression_arrays.get(self.n("vs"))?.len)
    }

    /// `… else .bvar (j - vs.length)`, for `j - d >= vs.length`.
    fn list_high(&self) -> Result<()> {
        let (len, j, d) = (self.list_var()?, self.n("j"), self.n("d"));
        self.shape(len <= j - d && *self.expr("out")? == ExprNode::Bvar { index: j - len })
    }
}

/// Check a row of `Expr.instantiateList` (con-leche `Kernel/ExprOps.lean:552–571`).
fn instl(s: &Structural, row: &RuleInstance, stores: &Stores<'_>, case: &str) -> Result<()> {
    let r = Row { row, stores };
    let (vs, d) = (r.n("vs"), r.n("d"));
    match case {
        "hit" => {
            let (len, j, x, p) = (r.list_var()?, r.n("j"), r.n("x"), r.n("p"));
            r.shape(j - d < len)?;
            s.premise(Fact::Get(vs, j - d, x))?;
            s.np(NpFact::NpTake(vs, j - d, p))?;
            s.np(NpFact::NpInstL(x, p, d, r.n("out")))
        }
        "high" => r.list_high(),
        _ => r.congruence(s, case, |x, under, y| {
            Ok(NpFact::NpInstL(x, vs, natural(d + under)?, y))
        }),
    }
}

/// Check a row of `Expr.liftLooseBVars` (con-leche `Kernel/ExprOps.lean:678`).
fn lift(s: &Structural, row: &RuleInstance, stores: &Stores<'_>, case: &str) -> Result<()> {
    let r = Row { row, stores };
    let (n, cutoff) = (r.n("n"), r.n("c"));
    match case {
        "var" => {
            let i = r.n("i");
            r.shape(*r.expr("e")? == ExprNode::Bvar { index: i } && cutoff <= i)?;
            r.shape(
                *r.expr("out")?
                    == ExprNode::Bvar {
                        index: natural(i + n)?,
                    },
            )
        }
        _ => r.congruence(s, case, |x, under, y| {
            Ok(NpFact::NpLift(x, n, natural(cutoff + under)?, y))
        }),
    }
}

/// Check a row of `Expr.instantiateLift` (con-leche `Kernel/ExprOps.lean:943–961`).
fn instlift(s: &Structural, row: &RuleInstance, stores: &Stores<'_>, case: &str) -> Result<()> {
    let r = Row { row, stores };
    let (vs, d) = (r.n("vs"), r.n("d"));
    match case {
        "hit" => {
            let (len, j, x) = (r.list_var()?, r.n("j"), r.n("x"));
            r.shape(j - d < len)?;
            s.premise(Fact::Get(vs, j - d, x))?;
            s.np(NpFact::NpLift(x, d, 0, r.n("out")))
        }
        "high" => r.list_high(),
        _ => r.congruence(s, case, |x, under, y| {
            Ok(NpFact::NpInstLift(x, vs, natural(d + under)?, y))
        }),
    }
}

/// Check a row of `Expr.dropVars` (con-leche `Kernel/ExprOps.lean:1161`).
fn drop(s: &Structural, row: &RuleInstance, stores: &Stores<'_>, case: &str) -> Result<()> {
    let r = Row { row, stores };
    match case {
        "zero" => Ok(()),
        "step" => {
            let (e, n, z, e2) = (r.n("e"), r.n("n"), r.n("z"), r.n("e_prime"));
            let ExprNode::Sort { level } = *r.expr("z")? else {
                return r.shape(false);
            };
            r.shape(n >= 1 && stores.levels.get(level)?.node == LevelNode::Zero)?;
            s.np(NpFact::NpInst1(e, z, 0, e2))?;
            s.np(NpFact::NpDrop(e2, n - 1, r.n("out")))
        }
        _ => Err(Error(format!("unsupported shift rule {}", row.rule))),
    }
}

/// Check a row of `Expr.abstract1` (con-leche `Kernel/ExprOps.lean:740`).
fn abs1(s: &Structural, row: &RuleInstance, stores: &Stores<'_>, case: &str) -> Result<()> {
    let r = Row { row, stores };
    let (i, k) = (r.n("i"), r.n("k"));
    match case {
        "hit" => {
            let ExprNode::Fvar { level, .. } = *r.expr("e")? else {
                return r.shape(false);
            };
            r.shape(level == i && *r.expr("out")? == ExprNode::Bvar { index: k })
        }
        "keep" => {
            let ExprNode::Fvar { level, .. } = *r.expr("e")? else {
                return r.shape(false);
            };
            r.shape(level == r.n("idx") && level != i)
        }
        _ => r.congruence(s, case, |x, under, y| {
            Ok(NpFact::NpAbs1(x, i, natural(k + under)?, y))
        }),
    }
}

/// Check a row of `Expr.abstractPrefix` (con-leche `Kernel/Inductives/RecCheck.lean:431`).
fn abspre(s: &Structural, row: &RuleInstance, stores: &Stores<'_>, case: &str) -> Result<()> {
    let r = Row { row, stores };
    match case {
        "zero" => Ok(()),
        "step" => {
            let (n, cursor, e, e2) = (r.n("n"), r.n("c"), r.n("e"), r.n("e_prime"));
            r.shape(n >= 1)?;
            s.np(NpFact::NpAbs1(e, n - 1, cursor, e2))?;
            s.np(NpFact::NpAbsPre(
                n - 1,
                natural(cursor + 1)?,
                e2,
                r.n("out"),
            ))
        }
        _ => Err(Error(format!("unsupported shift rule {}", row.rule))),
    }
}

/// Check a row of `Expr.instantiateLevelParams` at the positional parameters (con-leche
/// `Kernel/Level.lean:234`).
fn linst(s: &Structural, row: &RuleInstance, stores: &Stores<'_>, case: &str) -> Result<()> {
    let r = Row { row, stores };
    let us = r.n("us");
    match case {
        "fvar" => {
            let (t, t2) = (r.n("t"), r.n("t_prime"));
            let ExprNode::Fvar { level, ty } = *r.expr("e")? else {
                return r.shape(false);
            };
            r.shape(ty == t && *r.expr("out")? == ExprNode::Fvar { level, ty: t2 })?;
            s.np(NpFact::NpLInst(t, us, t2))
        }
        "sort" => {
            let (u, u2) = (r.n("u"), r.n("u_prime"));
            r.shape(*r.expr("e")? == ExprNode::Sort { level: u })?;
            r.shape(*r.expr("out")? == ExprNode::Sort { level: u2 })?;
            s.np(NpFact::NpLSubst(u, us, u2))
        }
        "const" => {
            let (ls, ls2) = (r.n("ls"), r.n("ls_prime"));
            let ExprNode::Const { slot, levels } = *r.expr("e")? else {
                return r.shape(false);
            };
            r.shape(levels == ls && *r.expr("out")? == ExprNode::Const { slot, levels: ls2 })?;
            s.np(NpFact::NpLSubstA(ls, us, ls2))
        }
        _ => r.congruence(s, case, |x, _, y| Ok(NpFact::NpLInst(x, us, y))),
    }
}

/// The `NpMap` operation of a `cons` rule (operation 3 has the `go-*` rules instead).
fn map_code(case: &str) -> Option<u64> {
    Some(match case {
        "inst1" => 1,
        "lift" => 2,
        "drop" => 4,
        "droplift" => 5,
        "abspre" => 6,
        "repf" => 7,
        "linst" => 8,
        "fvtype-fvar" | "fvtype-other" => 9,
        "instlift" => 10,
        "erase" => 11,
        _ => return None,
    })
}

/// Check a row of `List.map` at an operation of `NpMap` (`docs/nested-public/contract.md` §1.1).
fn map(s: &Structural, row: &RuleInstance, stores: &Stores<'_>, case: &str) -> Result<()> {
    let r = Row { row, stores };
    let [n1, n3, ea, la, xs] = ["n1", "n3", "ea", "la", "xs"].map(|k| r.n(k));
    let array = |id| stores.expression_arrays.get(id).map(|a| &a.node);
    match case {
        "nil" => {
            let (op, ys) = (r.n("op"), r.n("ys"));
            return r.shape(
                op != 3
                    && op != 12
                    && *array(xs)? == ArrayNode::Nil
                    && *array(ys)? == ArrayNode::Nil,
            );
        }
        // `mapIdx.go`, `| [], acc => acc.toList` (operation 3; 12 for `hole-`).
        "go-nil" | "hole-go-nil" => return r.shape(stores.expression_arrays.get(xs)?.len <= n3),
        // `mapIdx.go`, `| a :: as, acc => go as (acc.push (f acc.size a))`.
        "go-cons" | "hole-go-cons" => {
            let op = if case == "go-cons" { 3 } else { 12 };
            let [x, y, acc2] = ["x", "y", "ea_prime"].map(|k| r.n(k));
            r.shape(
                *array(acc2)?
                    == ArrayNode::Snoc {
                        prefix: ea,
                        entry: y,
                    },
            )?;
            let ys = r.n("ys");
            s.premise(Fact::Get(xs, n3, x))?;
            let size = stores.expression_arrays.get(ea)?.len;
            if op == 3 {
                // `f i d = d.liftLooseBVars n1 i`.
                s.np(NpFact::NpLift(x, n1, size, y))?;
            } else {
                // `f i ty = .fvar (n1 + i) ty`.
                let level = natural(n1 + size)?;
                r.shape(*r.expr("y")? == ExprNode::Fvar { level, ty: x })?;
            }
            return s.np(NpFact::NpMap(op, n1, 0, natural(n3 + 1)?, acc2, la, xs, ys));
        }
        _ => {}
    }
    let (n2, ys) = (r.n("n2"), r.n("ys"));
    let Some(op) = map_code(case) else {
        return Err(Error(format!("unsupported shift rule {}", row.rule)));
    };
    let [x, y, xt, yt, nil, xh, yh] = ["x", "y", "xt", "yt", "nil", "xh", "yh"].map(|k| r.n(k));
    r.shape(
        *array(nil)? == ArrayNode::Nil
            && *array(xh)?
                == ArrayNode::Snoc {
                    prefix: nil,
                    entry: x,
                }
            && *array(yh)?
                == ArrayNode::Snoc {
                    prefix: nil,
                    entry: y,
                },
    )?;
    s.premise(Fact::Concat(xh, xt, xs))?;
    s.premise(Fact::Concat(yh, yt, ys))?;
    s.np(NpFact::NpMap(op, n1, n2, n3, ea, la, xt, yt))?;
    match case {
        "inst1" => {
            let v = r.n("v");
            s.premise(Fact::Get(ea, 0, v))?;
            s.np(NpFact::NpInst1(x, v, n1, y))
        }
        "lift" => s.np(NpFact::NpLift(x, n1, n2, y)),
        "drop" => s.np(NpFact::NpDrop(x, n1, y)),
        "droplift" => {
            let z = r.n("z");
            s.np(NpFact::NpDrop(x, n1, z))?;
            s.np(NpFact::NpLift(z, n2, n3, y))
        }
        "abspre" => s.np(NpFact::NpAbsPre(n1, n2, x, y)),
        "repf" => s.np(NpFact::NpRepF(x, ea, y)),
        "linst" => s.np(NpFact::NpLInst(x, la, y)),
        "fvtype-fvar" => r.shape(matches!(*r.expr("x")?, ExprNode::Fvar { ty, .. } if ty == y)),
        "fvtype-other" => r.shape(!matches!(*r.expr("x")?, ExprNode::Fvar { .. }) && y == x),
        "instlift" => s.np(NpFact::NpInstLift(x, ea, n1, y)),
        _ => s.np(NpFact::NpErase(x, y)),
    }
}

/// Check a row of `closeTelescope` (con-leche `Kernel/Inductives/Positivity.lean:56`) or of
/// `closeLams` (`Kernel/Inductives/GenRec.lean:87`), whose bus is `bus` and whose binders are Π
/// binders when `pi`, λ binders otherwise.
fn close(
    s: &Structural,
    row: &RuleInstance,
    stores: &Stores<'_>,
    case: &str,
    bus: fn(Id, u64, u64, Id, Id) -> NpFact,
    pi: bool,
) -> Result<()> {
    let r = Row { row, stores };
    let [ds, j, i, body] = ["ds", "j", "i", "body"].map(|k| r.n(k));
    match case {
        "nil" => {
            r.shape(stores.expression_arrays.get(ds)?.len <= j)?;
            s.np(NpFact::NpRange(body, i, j, 0, r.n("out")))
        }
        "cons" => {
            let [dom, inner, abs] = ["dom", "inner", "abs"].map(|k| r.n(k));
            let image = if pi {
                ExprNode::Pi {
                    domain: abs,
                    body: inner,
                }
            } else {
                ExprNode::Lam {
                    domain: abs,
                    body: inner,
                }
            };
            r.shape(*r.expr("out")? == image)?;
            s.premise(Fact::Get(ds, j, dom))?;
            s.np(bus(ds, natural(j + 1)?, i, body, inner))?;
            s.np(NpFact::NpRange(dom, i, j, 0, abs))
        }
        _ => Err(Error(format!("unsupported shift rule {}", row.rule))),
    }
}
