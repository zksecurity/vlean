use super::*;

impl Replay<'_, '_> {
    pub(super) fn quotient_admission(&self, index: usize, hashes: &mut Digests<'_>) -> Result<Id> {
        let package = hash::quotient::package();
        let eq = self.n("eq");
        let equality = self.stores.slots.get(eq)?;
        require(
            equality.kind == SlotKind::Inductive
                && hashes.address(self.stores, eq)? == package.eq
                && hashes.expr(self.stores, equality.ty)? == package.eq_ty,
            "quotient requires the canonical Eq inductive",
        )?;
        self.premise(0, Fact::ConstType(eq, 1, equality.ty))?;
        if index == 2 {
            let id = self.n("k");
            let ctor = self.stores.slots.get(id)?;
            let mk = &package.members[1];
            require(
                ctor.kind.quotient_index() == Some(1)
                    && hashes.address(self.stores, id)? == mk.hashes.address,
                "Quot.lift requires the canonical Quot.mk",
            )?;
            self.premise(2, Fact::ConstType(id, mk.universes, ctor.ty))?;
        }

        let id = self.n("c");
        let slot = self.stores.slots.get(id)?;
        let member = &package.members[index];
        require(
            slot.kind.quotient_index() == Some(index)
                && slot.u == member.universes
                && slot.role == SlotRole::Admitted { rank: self.rank }
                && canonical(slot.name)? == member.name
                && hashes.expr(self.stores, slot.ty)? == member.ty,
            "quotient member differs from the fixed template",
        )?;
        let empty = hash::to_u32s(&hash::axiom_set(&[])?);
        for ax in [slot.ax, self.stores.expressions.get(slot.ty)?.ax] {
            require(
                self.stores.axioms.get(ax)?.digest == empty,
                "quotient axiom set must be empty",
            )?;
        }
        self.premise(1, Fact::Check(slot.ty, self.n("S")))?;
        Ok(id)
    }

    pub(super) fn quotient_reduction(&self, lift: bool, hashes: &mut Digests<'_>) -> Result<Id> {
        use StructuralFact::{Apps, Concat, Get, Spine};
        let n = |key| self.n(key);
        let rec = if lift { 2 } else { 3 };
        for (premise, slot, head, index) in
            [(0, n("c"), n("head"), rec), (1, n("k"), n("ctor_head"), 1)]
        {
            let ExprNode::Const {
                slot: actual,
                levels,
            } = self.stores.expressions.get(head)?.node
            else {
                return Err(Error("quotient head is not a constant".into()));
            };
            require(
                actual == slot && self.stores.slots.get(slot)?.kind.quotient_index() == Some(index),
                "wrong quotient head kind",
            )?;
            let valid_levels = if premise == 1 {
                levels == n("vs")
            } else if lift {
                matches!(self.stores.level_arrays.get(levels)?.node, ArrayNode::Snoc {prefix,..} if prefix==n("first"))
            } else {
                levels == n("first")
            };
            require(valid_levels, "quotient head universes do not match")?;
            let member = &hash::quotient::package().members[index];
            require(
                hashes.address(self.stores, slot)? == member.hashes.address,
                "wrong quotient member address",
            )?;
            self.premise(
                premise,
                Fact::ConstType(slot, member.universes, self.stores.slots.get(slot)?.ty),
            )?;
        }
        require(
            self.stores.expression_arrays.get(n("prefix"))?.len == if lift { 5 } else { 4 }
                && self.stores.expression_arrays.get(n("through"))?.node
                    == (ArrayNode::Snoc {
                        prefix: n("prefix"),
                        entry: n("major"),
                    }),
            "wrong quotient major position",
        )?;
        require(
            self.stores.expression_arrays.get(n("ctor_args"))?.len == 3,
            "Quot.mk requires exactly three arguments",
        )?;
        require(
            self.stores.level_arrays.get(n("first"))?.len == 1,
            "quotient needs one carrier universe",
        )?;
        if lift {
            require(n("check_rep") <= 1, "invalid representative check flag")?;
            if n("check_rep") == 1 {
                self.premise(6, Fact::Check(n("x"), n("rep_type")))?;
            } else {
                let ArrayNode::Snoc { entry, .. } = self.stores.level_arrays.get(n("first"))?.node
                else {
                    return Err(Error("missing carrier universe".into()));
                };
                self.structural.premise(StructuralFact::Pos(entry))?;
            }
            self.optional_eq(7, n("rep_type"), n("alpha"), 0)?;
        }
        if n("first") != n("vs") {
            self.premise(5, Fact::LevelArraysEqual(n("first"), n("vs")))?;
        }
        for (i, left, right) in [(0, "alpha", "ctor_alpha"), (1, "relation", "ctor_relation")] {
            self.structural.premise(Get(n("prefix"), i, n(left)))?;
            self.structural.premise(Get(n("ctor_args"), i, n(right)))?;
            // `Red` facts carry no mode: the comparison holds in eager mode as well.
            self.optional_eq(3 + i as usize, n(left), n(right), 1)?;
        }
        self.optional_red(2, n("major"), n("mk"))?;
        self.expr(
            "fx",
            ExprNode::App {
                function: n("function"),
                argument: n("x"),
            },
        )?;
        for fact in [
            Spine(n("e"), n("head"), n("args")),
            Concat(n("through"), n("tail"), n("args")),
            Get(n("prefix"), 3, n("function")),
            Spine(n("mk"), n("ctor_head"), n("ctor_args")),
            Get(n("ctor_args"), 2, n("x")),
            Apps(n("fx"), n("tail"), n("e_prime")),
        ] {
            self.structural.premise(fact)?;
        }
        Ok(n("e_prime"))
    }
}
