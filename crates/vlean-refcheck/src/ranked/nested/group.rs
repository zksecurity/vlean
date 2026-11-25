use super::*;

impl Replay<'_, '_> {
    pub(in crate::ranked) fn nested_type_group(&self, step: bool) -> Result<Fact> {
        let n = |key: &str| self.n(key);
        let context = [
            "block",
            "shadows",
            "templates",
            "params",
            "args",
            "us",
            "start",
            "u",
            "np",
            "count",
        ]
        .map(n);
        let root = hash::to_u32s(&crate::digest_field(&self.row.fields, "root")?);
        let end = if step {
            use StructuralFact::{Apps, BlockType, CloseLam, Get};
            let [block, shadows, templates, params, args, us, start, u, np, count] = context;
            let [i, source, out, target, entry, head, app, recipe] = [
                "i", "source", "out", "target", "entry", "head", "app", "recipe",
            ]
            .map(n);
            self.premise(0, Fact::NestedTypeGroup(context, root, i))?;
            self.structural
                .premise(BlockType(root, [u, np, count, i, source]))?;
            self.premise(1, Fact::NestedCopy([source, source, us, args, params, out]))?;
            let originals = self.stores.expression_arrays.get(block)?.len;
            let position = start + i;
            self.expr(
                "head",
                ExprNode::Const {
                    slot: source,
                    levels: us,
                },
            )?;
            let private = self.stores.slots.get(target)?;
            if private.role == SlotRole::Imported {
                require(
                    self.facts
                        .judgments
                        .contains(&(Fact::ConstType(target, private.u, private.ty), 0)),
                    "nested group requires an authenticated imported type",
                )?;
            }
            require(
                private.kind == SlotKind::Inductive
                    && private.ty == out
                    && matches!(self.stores.expressions.get(entry)?.node, ExprNode::Const { slot, .. } if slot == target),
                "nested copy does not match the corresponding auxiliary type",
            )?;
            for fact in [
                Get(shadows, originals + position, entry),
                Get(templates, position, recipe),
                Apps(head, args, app),
                CloseLam(app, params, recipe),
            ] {
                self.structural.premise(fact)?;
            }
            i + 1
        } else {
            0
        };
        Ok(Fact::NestedTypeGroup(context, root, end))
    }

    pub(in crate::ranked) fn nested_ctor_list(&self, form: &str) -> Result<Fact> {
        use StructuralFact::{Apps, CloseLam, CtorOf, Get};
        let n = |key: &str| self.n(key);
        let context = ["c", "us", "args", "params", "raw", "ctors"].map(n);
        let [c, us, args, params, raw, ctors] = context;
        if form == "seal" {
            let [recipe, head, app, np, ni, nctors, is_rec] =
                ["recipe", "head", "app", "np", "ni", "nctors", "is_rec"].map(n);
            self.premise(0, Fact::IndData(c, [np, ni, nctors, is_rec]))?;
            self.premise(1, Fact::NestedCtorCopies(context, nctors))?;
            require(
                self.stores.expression_arrays.get(raw)?.len == nctors
                    && self.stores.expression_arrays.get(ctors)?.len == nctors
                    && self.stores.expression_arrays.get(args)?.len == np
                    && self.stores.level_arrays.get(us)?.len == self.stores.slots.get(c)?.u,
                "nested specialization has an incomplete constructor list",
            )?;
            self.expr(
                "head",
                ExprNode::Const {
                    slot: c,
                    levels: us,
                },
            )?;
            self.structural.premise(Apps(head, args, app))?;
            self.structural.premise(CloseLam(app, params, recipe))?;
            return Ok(Fact::NestedCtorList(recipe, raw, ctors));
        }
        let end = if form == "step" {
            let [j, k, entry, ty] = ["j", "k", "entry", "ty"].map(n);
            self.premise(0, Fact::NestedCtorCopies(context, j))?;
            self.premise(1, Fact::NestedCopy([c, k, us, args, params, ty]))?;
            self.structural.premise(CtorOf(k, c, j))?;
            self.structural.premise(Get(raw, j, ty))?;
            self.structural.premise(Get(ctors, j, entry))?;
            require(
                matches!(self.stores.expressions.get(entry)?.node, ExprNode::Const { slot, .. } if slot == k),
                "nested constructor copy uses a different source slot",
            )?;
            j + 1
        } else {
            0
        };
        Ok(Fact::NestedCtorCopies(context, end))
    }
}
