//! The kernel's evaluation guards (`docs/rules.md` section 7.4).
use super::*;
use vlean_hash::reserved::{nat_primitive_class, NAT_SUCC_CLASS};

/// The largest class of a binary primitive.
const BINARY_CLASSES: u32 = 14;

impl Replay<'_, '_> {
    /// The class of a slot among the primitives `reduce_nat` evaluates, or 0.
    pub(super) fn primitive_class(&self, slot: Id, hashes: &mut Digests<'_>) -> Result<u32> {
        Ok(nat_primitive_class(&hashes.address(self.stores, slot)?))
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
                require(
                    self.stores.slots.get(rec)?.kind == SlotKind::Recursor,
                    "stuck recursor head must be a recursor",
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
                require(
                    self.stores.slots.get(n("I"))?.kind == SlotKind::Inductive && n("nc") >= 2,
                    "stuck recursor needs an inductive with two constructors",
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
        self.expr(
            "op",
            ExprNode::Const {
                slot: n("c"),
                levels: self.nil_levels(n("op"))?,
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
}
