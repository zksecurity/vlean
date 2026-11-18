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
}
