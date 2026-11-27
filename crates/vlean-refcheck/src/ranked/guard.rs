//! The kernel's evaluation guards (`docs/rules.md` section 7.4).
use super::*;
use vlean_hash::reserved::{nat_primitive_class, NAT_SUCC_CLASS};

/// The largest class of a binary primitive.
const BINARY_CLASSES: u32 = 14;

impl Replay<'_, '_> {
    /// The class of a slot among the primitives `reduce_nat` evaluates, or 0.
    pub(super) fn primitive_class(&self, slot: Id, hashes: &mut Digests<'_>) -> Result<u32> {
        let class = nat_primitive_class(&hashes.address(self.stores, slot)?);
        require(
            class == 0 || !self.stores.slots.get(slot)?.role.is_private(),
            "Nat primitive slots must be public",
        )?;
        Ok(class)
    }

    /// `Stuck(w, n)`: the kernel's `whnf(w)` is `w` and not a literal or `Nat.zero`; `n = 1`
    /// also excludes a constructor application.
    pub(super) fn stuck(&self, hashes: &mut Digests<'_>) -> Result<Fact> {
        use StructuralFact::{Concat, Spine};
        let n = |field| self.n(field);
        let w = n("w");
        require(
            self.stores.expressions.get(w)?.lbr == 0,
            "stuck term has loose bound variables",
        )?;
        let form = self.row.rule.strip_prefix("stuck-").unwrap();
        if form == "succ" {
            self.expr(
                "w",
                ExprNode::App {
                    function: n("head"),
                    argument: n("v"),
                },
            )?;
            let ExprNode::Const { slot, levels } = self.stores.expressions.get(n("head"))?.node
            else {
                return Err(Error("stuck successor needs a constant head".into()));
            };
            require(
                slot == n("c")
                    && self.stores.level_arrays.get(levels)?.node == ArrayNode::Nil
                    && self.primitive_class(slot, hashes)? == NAT_SUCC_CLASS,
                "stuck successor needs the pinned Nat.succ",
            )?;
            require(n("m_neutral") <= 1, "non-Boolean neutral flag")?;
            self.optional_red(0, n("v"), n("m"))?;
            self.premise(1, Fact::Stuck(n("m"), n("m_neutral")))?;
            return Ok(Fact::Stuck(w, 0));
        }
        self.structural.premise(Spine(w, n("head"), n("args")))?;
        match form {
            "fvar" => require(
                matches!(
                    self.stores.expressions.get(n("head"))?.node,
                    ExprNode::Fvar { .. }
                ),
                "expected a free-variable head",
            )?,
            "const" => {
                self.expr(
                    "head",
                    ExprNode::Const {
                        slot: n("c"),
                        levels: n("us"),
                    },
                )?;
                require(
                    matches!(
                        self.stores.slots.get(n("c"))?.kind,
                        SlotKind::Axiom | SlotKind::Opaque
                    ),
                    "stuck constant must be an axiom or opaque",
                )?;
            }
            "proj" => {
                self.expr(
                    "head",
                    ExprNode::Proj {
                        structure: n("c"),
                        index: n("i"),
                        target: n("x"),
                    },
                )?;
                self.optional_red(0, n("x"), n("m"))?;
                self.premise(1, Fact::Stuck(n("m"), 1))?;
            }
            "rec" => {
                let rec = n("r");
                self.expr(
                    "head",
                    ExprNode::Const {
                        slot: rec,
                        levels: n("us"),
                    },
                )?;
                let slot = self.stores.slots.get(rec)?;
                require(
                    slot.kind == SlotKind::Recursor && !slot.role.is_private(),
                    "stuck recursor head must be a public recursor",
                )?;
                let len = |field| Ok::<_, Error>(self.stores.expression_arrays.get(n(field))?.len);
                self.premise(0, Fact::RecData(rec, len("prefix")?, len("indices")?))?;
                require(
                    self.stores.expression_arrays.get(n("through_major"))?.node
                        == (ArrayNode::Snoc {
                            prefix: n("before_major"),
                            entry: n("major"),
                        }),
                    "stuck major premise is at a different position",
                )?;
                for fact in [
                    Concat(n("prefix"), n("indices"), n("before_major")),
                    Concat(n("through_major"), n("tail"), n("args")),
                ] {
                    self.structural.premise(fact)?;
                }
                self.optional_red(1, n("major"), n("m"))?;
                self.premise(2, Fact::Stuck(n("m"), 1))?;
                // Two constructors or more: neither the K rule nor structure eta applies.
                self.premise(3, Fact::Infer(n("major"), n("major_type")))?;
                self.optional_red(4, n("major_type"), n("family"))?;
                self.structural
                    .premise(Spine(n("family"), n("family_head"), n("family_args")))?;
                self.expr(
                    "family_head",
                    ExprNode::Const {
                        slot: n("I"),
                        levels: n("ls"),
                    },
                )?;
                let ind = self.stores.slots.get(n("I"))?;
                require(
                    ind.kind == SlotKind::Inductive && !ind.role.is_private() && n("nc") >= 2,
                    "stuck recursor needs a public inductive with two constructors",
                )?;
                self.premise(
                    5,
                    Fact::IndData(n("I"), [n("np"), n("ni"), n("nc"), n("recursive")]),
                )?;
            }
            _ => return Err(Error("unsupported stuck rule".into())),
        }
        Ok(Fact::Stuck(w, 1))
    }

    /// `NatSafe(e, w)`: the kernel's `reduce_nat(e)` returns without refusing.
    pub(super) fn nat_safe(&self) -> Result<Fact> {
        let (e, w) = (self.n("e"), self.n("w"));
        for id in [e, w] {
            require(
                self.stores.expressions.get(id)?.lbr == 0,
                "evaluation witness has loose bound variables",
            )?;
        }
        if self.row.rule == "nat-safe-stuck" {
            self.expr(
                "e",
                ExprNode::App {
                    function: self.n("head"),
                    argument: w,
                },
            )?;
            self.premise(0, Fact::Stuck(e, 0))?;
        } else {
            self.premise(0, Fact::Red(e, w))?;
        }
        Ok(Fact::NatSafe(e, w))
    }

    /// Unfold a binary primitive applied to two arguments where `reduce_nat` returns no result.
    pub(super) fn delta_nat(&self, hashes: &mut Digests<'_>) -> Result<Id> {
        let n = |field| self.n(field);
        self.expr(
            "e",
            ExprNode::App {
                function: n("f"),
                argument: n("b"),
            },
        )?;
        self.expr(
            "f",
            ExprNode::App {
                function: n("op"),
                argument: n("a"),
            },
        )?;
        let levels = self.nil_levels(n("op"))?;
        self.expr(
            "op",
            ExprNode::Const {
                slot: n("c"),
                levels,
            },
        )?;
        let class = self.primitive_class(n("c"), hashes)?;
        require(
            (1..=BINARY_CLASSES).contains(&class),
            "red-delta-nat needs a pinned binary primitive",
        )?;
        self.premise(0, Fact::ConstValue(n("c"), n("v")))?;
        self.premise(1, Fact::ConstType(n("c"), 0, n("t")))?;
        require(
            self.premise_rank(0) == self.premise_rank(1),
            "delta constant-fact ranks disagree",
        )?;
        self.structural
            .premise(StructuralFact::LInstS(n("v"), levels, n("v")))?;
        self.expr(
            "f_prime",
            ExprNode::App {
                function: n("v"),
                argument: n("a"),
            },
        )?;
        self.expr(
            "e_prime",
            ExprNode::App {
                function: n("f_prime"),
                argument: n("b"),
            },
        )?;
        require(n("n") <= 1, "non-Boolean neutral flag")?;
        if self.row.rule == "red-delta-nat-right" {
            crate::structural::nat_digits(self.stores, n("A"))?;
            self.optional_red(2, n("a"), n("a_whnf"))?;
            self.optional_red(3, n("A"), n("a_whnf"))?;
            self.optional_red(4, n("b"), n("w"))?;
            self.premise(5, Fact::Stuck(n("w"), n("n")))?;
        } else {
            self.optional_red(2, n("a"), n("w"))?;
            self.premise(3, Fact::Stuck(n("w"), n("n")))?;
        }
        Ok(n("e_prime"))
    }

    /// The empty level list of a constant expression.
    fn nil_levels(&self, op: Id) -> Result<Id> {
        let ExprNode::Const { levels, .. } = self.stores.expressions.get(op)?.node else {
            return Err(Error("expected a constant".into()));
        };
        require(
            self.stores.level_arrays.get(levels)?.node == ArrayNode::Nil,
            "primitive constant has universe levels",
        )?;
        Ok(levels)
    }

    /// Whether `e` is a primitive application: `Some(false)` for a binary primitive applied
    /// to two arguments, `Some(true)` for `Nat.succ` applied to one.
    fn primitive(&self, e: Id, hashes: &mut Digests<'_>) -> Result<Option<bool>> {
        let ExprNode::App { function, .. } = self.stores.expressions.get(e)?.node else {
            return Ok(None);
        };
        let (head, binary) = match self.stores.expressions.get(function)?.node {
            ExprNode::App { function, .. } => (function, true),
            _ => (function, false),
        };
        let ExprNode::Const { slot, levels } = self.stores.expressions.get(head)?.node else {
            return Ok(None);
        };
        if self.stores.level_arrays.get(levels)?.node != ArrayNode::Nil {
            return Ok(None);
        }
        let class = self.primitive_class(slot, hashes)?;
        Ok(match (binary, class) {
            (true, 1..=BINARY_CLASSES) => Some(false),
            (false, NAT_SUCC_CLASS) => Some(true),
            _ => None,
        })
    }

    /// Premise `NatSafe(subject, safe)` at `index`, present when `safe` differs from `subject`
    /// and required when `need` holds.
    fn safe_premise(&self, index: usize, subject: Id, safe: Id, need: bool) -> Result<()> {
        require(
            !need || safe != subject,
            "primitive application needs evaluation evidence",
        )?;
        if safe != subject {
            self.premise(index, Fact::NatSafe(subject, safe))?;
        }
        Ok(())
    }

    /// `defeq-app` relates no primitive application except two `Nat.succ` applications;
    /// `defeq-app-nat` carries `NatSafe` for each one.
    pub(super) fn congruence_sides(&self, a: Id, b: Id, hashes: &mut Digests<'_>) -> Result<()> {
        let (ka, kb) = (self.primitive(a, hashes)?, self.primitive(b, hashes)?);
        let offset = ka == Some(true) && kb == Some(true);
        let (need_a, need_b) = (ka.is_some() && !offset, kb.is_some() && !offset);
        if self.row.rule == "defeq-app-nat" {
            self.safe_premise(2, a, self.n("a_safe"), need_a)?;
            self.safe_premise(3, b, self.n("b_safe"), need_b)
        } else {
            require(
                !need_a && !need_b,
                "congruence on a primitive application needs evaluation evidence",
            )
        }
    }

    /// The other side of `defeq-red`: `defeq-red-nat` exactly when it is a primitive
    /// application that `is_def_eq_offset` does not compare with a positive literal `a`.
    pub(super) fn other_side(&self, a: Id, b: Id, hashes: &mut Digests<'_>) -> Result<()> {
        let kind = self.primitive(b, hashes)?;
        let positive = matches!(
            &self.stores.expressions.get(a)?.node,
            ExprNode::Nat { digits } if !digits.is_empty()
        );
        let need = kind.is_some() && !(kind == Some(true) && positive);
        if self.row.rule == "defeq-red-nat" {
            require(need, "defeq-red-nat needs a primitive application")?;
            self.premise(2, Fact::NatSafe(b, self.n("b_safe")))
        } else {
            require(
                !need,
                "reduction beside a primitive application needs evaluation evidence",
            )
        }
    }

    /// `red-iota` takes a `Nat.succ` constructor only from a literal major, which the kernel
    /// expands without evaluating. `red-iota-succ` requires it, with `NatSafe` evidence.
    pub(super) fn successor_major(&self, ctor: Id, hashes: &mut Digests<'_>) -> Result<()> {
        let succ = self.primitive_class(ctor, hashes)? == NAT_SUCC_CLASS;
        if self.row.rule == "red-iota-succ" {
            require(succ, "red-iota-succ needs the Nat.succ constructor")?;
            self.premise(
                2,
                Fact::NatSafe(self.n("major_reduced"), self.n("major_safe")),
            )
        } else {
            require(
                !succ
                    || matches!(
                        self.stores.expressions.get(self.n("major"))?.node,
                        ExprNode::Nat { .. }
                    ),
                "iota on a Nat.succ major needs evaluation evidence",
            )
        }
    }
}
