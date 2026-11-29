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
            "rec" | "rec-one" => {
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
                    ind.kind == SlotKind::Inductive && !ind.role.is_private(),
                    "stuck recursor needs a public inductive",
                )?;
                self.premise(
                    5,
                    Fact::IndData(n("I"), [n("np"), n("ni"), n("nc"), n("recursive")]),
                )?;
                if form == "rec" {
                    // Not exactly one constructor: neither the K rule nor structure eta applies.
                    require(
                        n("nc") != 1,
                        "stuck recursor needs other than one constructor",
                    )?;
                } else {
                    // One constructor with a field: not K-like. Structure eta needs no indices,
                    // no recursion and a type outside `Prop`.
                    require(n("nc") == 1, "stuck-rec-one needs one constructor")?;
                    self.structural
                        .premise(StructuralFact::CtorOf(n("k"), n("I"), 0))?;
                    require(
                        !self.stores.slots.get(n("k"))?.role.is_private(),
                        "stuck-rec-one needs a public constructor",
                    )?;
                    self.premise(6, Fact::CtorData(n("k"), n("np"), n("nf")))?;
                    require(
                        n("nf") > 0,
                        "a one-constructor recursor without fields can be K",
                    )?;
                    let structure = n("ni") == 0 && n("recursive") == 0;
                    self.flagged_premise(
                        7,
                        "structure",
                        structure,
                        Fact::Infer(n("family"), n("S")),
                    )?;
                    if structure {
                        self.optional_red(8, n("S"), n("sort_l"))?;
                        self.expr("sort_l", ExprNode::Sort { level: n("l") })?;
                        // `to_cnstr_when_structure` compares the sort with `Prop` syntactically.
                        self.level("l", LevelNode::Zero)?;
                    } else {
                        require(n("S") == n("sort_l"), "unused sort fields differ")?;
                    }
                }
            }
            "rec-opaque" => {
                // A K-like recursor with a stuck major, or any recursor whose major K reduces
                // to a theorem application. Not mirrored: the kernel's `to_cnstr_when_K`
                // comparison and its unfolding of the theorem (docs/rules.md section 7.4).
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
                    "expected a public recursor head",
                )?;
                let len = |field| Ok::<_, Error>(self.stores.expression_arrays.get(n(field))?.len);
                self.premise(0, Fact::RecData(rec, len("prefix")?, len("indices")?))?;
                require(
                    self.stores.expression_arrays.get(n("through_major"))?.node
                        == (ArrayNode::Snoc {
                            prefix: n("before_major"),
                            entry: n("major"),
                        }),
                    "major premise is at a different position",
                )?;
                for fact in [
                    Concat(n("prefix"), n("indices"), n("before_major")),
                    Concat(n("through_major"), n("tail"), n("args")),
                    Spine(n("m"), n("m_head"), n("m_args")),
                ] {
                    self.structural.premise(fact)?;
                }
                self.optional_red(1, n("major"), n("m"))?;
                let (k, theorem) = (n("k"), n("thm"));
                require(k <= 1 && theorem <= 1, "non-Boolean flag")?;
                require(
                    k == 1 || theorem == 1,
                    "normal-rec needs K or a theorem major",
                )?;
                self.flagged_premise(2, "m_stuck", theorem == 0, Fact::Stuck(n("m"), 1))?;
                if k == 1 {
                    self.premise(3, Fact::RecK(rec, n("np")))?;
                }
                if theorem == 1 {
                    let ExprNode::Const { slot, .. } =
                        self.stores.expressions.get(n("m_head"))?.node
                    else {
                        return Err(Error("theorem major has no constant head".into()));
                    };
                    require(
                        self.stores.slots.get(slot)?.kind == SlotKind::Theorem,
                        "major premise head is not a theorem",
                    )?;
                }
            }
            "quot" => {
                let id = n("c");
                self.expr(
                    "head",
                    ExprNode::Const {
                        slot: id,
                        levels: n("us"),
                    },
                )?;
                let position = match self.stores.slots.get(id)?.kind {
                    SlotKind::QuotLift => 5,
                    SlotKind::QuotInd => 4,
                    _ => return Err(Error("stuck quotient head must be an eliminator".into())),
                };
                require(
                    self.stores.expression_arrays.get(n("prefix"))?.len == position
                        && self.stores.expression_arrays.get(n("through_major"))?.node
                            == (ArrayNode::Snoc {
                                prefix: n("prefix"),
                                entry: n("major"),
                            }),
                    "stuck quotient argument is at a different position",
                )?;
                self.structural
                    .premise(Concat(n("through_major"), n("tail"), n("args")))?;
                require(n("n") <= 1, "non-Boolean neutral flag")?;
                self.optional_red(0, n("major"), n("m"))?;
                self.premise(1, Fact::Stuck(n("m"), n("n")))?;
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

    /// A premise present exactly when `gate` holds, recorded in the Boolean field `flag`.
    fn flagged_premise(&self, index: usize, flag: &str, gate: bool, fact: Fact) -> Result<()> {
        require(
            self.n(flag) == u64::from(gate),
            "evidence flag disagrees with the subject",
        )?;
        if gate {
            self.premise(index, fact)?;
        }
        Ok(())
    }

    fn closed(&self, e: Id) -> Result<bool> {
        Ok(self.stores.expressions.get(e)?.fvb == 0)
    }

    /// `defeq-app-ev`: each subject is a primitive application or has `Normal(s, 2)`; a
    /// primitive subject has `NatSafe` where `lazy_delta_reduction` evaluates it (no free
    /// variable in the pair, or eager mode), unless both are `Nat.succ` applications.
    pub(super) fn congruence_sides(&self, a: Id, b: Id, hashes: &mut Digests<'_>) -> Result<()> {
        let (ka, kb) = (self.primitive(a, hashes)?, self.primitive(b, hashes)?);
        let offset = ka == Some(true) && kb == Some(true);
        let evaluates = (self.closed(a)? && self.closed(b)?) || self.strict() == 1;
        let need = |k: Option<bool>| k.is_some() && !offset && evaluates;
        self.safe_premise(2, a, self.n("a_safe"), need(ka))?;
        self.safe_premise(3, b, self.n("b_safe"), need(kb))?;
        self.flagged_premise(4, "a_normal", ka.is_none(), Fact::Normal(a, 2))?;
        self.flagged_premise(5, "b_normal", kb.is_none(), Fact::Normal(b, 2))
    }

    /// The other side `b` of a comparison the kernel reaches by lazy delta: `Red(b, b_full)`
    /// (omitted when equal) to the kernel's full `whnf_core(b)`, which `try_unfold_proj_app`
    /// continues with, and `Normal(b_full, 2)` (premise `normal`) unless it is a primitive
    /// application. Returns `b_full` and its primitive kind.
    fn other_side(
        &self,
        b: Id,
        gate: bool,
        [red, normal]: [usize; 2],
        hashes: &mut Digests<'_>,
    ) -> Result<(Id, Option<bool>)> {
        let full = self.n("b_full");
        require(gate || full == b, "unused full reduct differs")?;
        self.optional_red(red, b, full)?;
        let kind = self.primitive(full, hashes)?;
        let normal_needed = gate && kind.is_none();
        self.flagged_premise(normal, "b_normal", normal_needed, Fact::Normal(full, 2))?;
        Ok((full, kind))
    }

    /// `defeq-red-ev`: where the derivation ends (`a' = b`), `other_side` applies to `b`. A
    /// primitive `b_full` has `NatSafe` unless `is_def_eq_offset` decides or `b_full` has a
    /// free variable outside eager mode. A free variable of `a` exempts nothing: lazy delta
    /// can drop it before it reaches `b_full`, and then evaluates `b_full`. A proof needs
    /// only its first `whnf_core`: `is_def_eq_proof_irrel` decides first.
    pub(super) fn reduction_sides(
        &self,
        a: Id,
        b: Id,
        end: bool,
        hashes: &mut Digests<'_>,
    ) -> Result<()> {
        let proof = self.n("proof");
        require(proof <= 1, "non-Boolean flag")?;
        require(proof == 0 || end, "proof evidence where none is needed")?;
        let (full, kind) = self.other_side(b, end && proof == 0, [8, 3], hashes)?;
        let positive = matches!(
            &self.stores.expressions.get(a)?.node,
            ExprNode::Nat { digits } if !digits.is_empty()
        );
        let exempt = self.strict() == 0 && !self.closed(full)?;
        let offset = kind == Some(true) && positive;
        let need = end && proof == 0 && kind.is_some() && !offset && !exempt;
        self.safe_premise(2, full, self.n("b_safe"), need)?;
        let (ty, sort, sort_l) = (self.n("P"), self.n("S"), self.n("sort_l"));
        if proof == 1 {
            self.premise(4, Fact::Normal(b, 1))?;
            self.premise(5, Fact::Infer(b, ty))?;
            self.premise(6, Fact::Infer(ty, sort))?;
            self.optional_red(7, sort, sort_l)?;
            self.expr("sort_l", ExprNode::Sort { level: self.n("l") })?;
            // The kernel's `is_prop` compares the sort with `Prop` syntactically.
            self.level("l", LevelNode::Zero)?;
        } else {
            require(sort == sort_l, "unused sort fields differ")?;
        }
        Ok(())
    }

    /// `defeq-delta-nat`: `a` is a pinned binary primitive applied to at most two arguments
    /// and `a'` its unfolding; with two arguments the pair (`a`, `b_full`) has a free variable
    /// outside eager mode. `other_side` applies to `b`, and a primitive `b_full` has `NatSafe`
    /// where the kernel evaluates.
    pub(super) fn delta_open(&self, a: Id, b: Id, hashes: &mut Digests<'_>) -> Result<()> {
        let n = |field| self.n(field);
        let op = n("op");
        let levels = self.nil_levels(op)?;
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
            "defeq-delta-nat needs a pinned binary primitive",
        )?;
        self.premise(0, Fact::ConstValue(n("c"), n("v")))?;
        self.premise(1, Fact::ConstType(n("c"), 0, n("t")))?;
        require(
            self.premise_rank(0) == self.premise_rank(1),
            "delta constant-fact ranks disagree",
        )?;
        self.structural
            .premise(StructuralFact::LInstS(n("v"), levels, n("v")))?;
        let args = n("args");
        self.structural.premise(StructuralFact::Apps(op, args, a))?;
        self.structural
            .premise(StructuralFact::Apps(n("v"), args, n("a_prime")))?;
        let len = self.stores.expression_arrays.get(args)?.len;
        require(len <= 2, "defeq-delta-nat takes at most two arguments")?;
        let strict = self.strict();
        self.optional_eq(2, n("a_prime"), b, strict)?;
        let (full, kind) = self.other_side(b, true, [5, 4], hashes)?;
        let closed = self.closed(a)? && self.closed(full)?;
        require(
            len < 2 || (!closed && strict == 0),
            "lazy delta evaluates this primitive application",
        )?;
        let need = kind.is_some() && (closed || strict == 1);
        self.safe_premise(3, full, n("b_safe"), need)
    }

    /// `check-app-open`: the argument is not `eagerReduce _ _`.
    pub(super) fn not_eager(&self, a: Id, hashes: &mut Digests<'_>) -> Result<()> {
        let node = |id| Ok::<_, Error>(self.stores.expressions.get(id)?.node.clone());
        let ExprNode::App { function, .. } = node(a)? else {
            return Ok(());
        };
        let ExprNode::App { function: head, .. } = node(function)? else {
            return Ok(());
        };
        let ExprNode::Const { slot, .. } = node(head)? else {
            return Ok(());
        };
        let name = vlean_hash::name_str(&vlean_hash::name_anon(), "eagerReduce")?;
        require(
            Some(hashes.address(self.stores, slot)?)
                != vlean_hash::reserved::reserved_address(&name),
            "an eagerReduce argument is compared in eager mode",
        )
    }

    /// `Normal(e, l)`: the kernel's `whnf_core(e)` returns `e` without refusing, with
    /// `cheap_proj = true` for `l = 1` and `false` for `l = 2`.
    pub(super) fn normal(&self, form: &str) -> Result<Fact> {
        use StructuralFact::Spine;
        let n = |field| self.n(field);
        let (e, l) = (n("e"), n("l"));
        require(
            if form == "proj" {
                l == 1
            } else {
                l == 1 || l == 2
            },
            "invalid normality level",
        )?;
        match form {
            "shape" => self.structural.premise(StructuralFact::Shape(e))?,
            "stuck" => {
                require(n("n") <= 1, "non-Boolean neutral flag")?;
                self.premise(0, Fact::Stuck(e, n("n")))?;
            }
            "partial-rec" | "partial-quot" => {
                self.structural.premise(Spine(e, n("head"), n("args")))?;
                self.expr(
                    "head",
                    ExprNode::Const {
                        slot: n("c"),
                        levels: n("us"),
                    },
                )?;
                let len = self.stores.expression_arrays.get(n("args"))?.len;
                let slot = self.stores.slots.get(n("c"))?;
                if form == "partial-rec" {
                    require(
                        slot.kind == SlotKind::Recursor && !slot.role.is_private(),
                        "expected a public recursor head",
                    )?;
                    self.premise(0, Fact::RecData(n("c"), n("np"), n("ni")))?;
                    require(
                        len <= n("np") + n("ni"),
                        "the recursor application has its major premise",
                    )?;
                } else {
                    let bound = match slot.kind {
                        SlotKind::QuotLift => 5,
                        SlotKind::QuotInd => 4,
                        _ => return Err(Error("expected a quotient eliminator head".into())),
                    };
                    require(
                        len <= bound,
                        "the quotient eliminator has its major premise",
                    )?;
                }
            }
            "proj" => {
                self.structural.premise(Spine(e, n("head"), n("args")))?;
                self.expr(
                    "head",
                    ExprNode::Proj {
                        structure: n("s"),
                        index: n("i"),
                        target: n("x"),
                    },
                )?;
                self.premise(0, Fact::Normal(n("x"), 1))?;
                self.structural
                    .premise(Spine(n("x"), n("x_head"), n("x_args")))?;
                let constructor = match self.stores.expressions.get(n("x_head"))?.node {
                    ExprNode::Str { .. } => true,
                    ExprNode::Const { slot, .. } => {
                        self.stores.slots.get(slot)?.kind == SlotKind::Constructor
                    }
                    _ => false,
                };
                require(
                    !constructor,
                    "a projection of a constructor application or a string reduces",
                )?;
            }
            _ => return Err(Error("unsupported normal rule".into())),
        }
        Ok(Fact::Normal(e, l))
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
