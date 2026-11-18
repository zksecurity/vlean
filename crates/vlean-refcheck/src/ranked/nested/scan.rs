use super::*;

impl Replay<'_, '_> {
    fn nested_block_context(&self) -> [u64; 6] {
        [
            "block",
            "shadows",
            "templates",
            "public_ctors",
            "levels",
            "np",
        ]
        .map(|key| self.n(key))
    }

    pub(in crate::ranked) fn nested_visit(&self, form: &str) -> Result<Fact> {
        use StructuralFact::{ClosePi, CtorOf, Get, LevelParams, LocalsAfter, Uniform};
        let n = |key| self.n(key);
        let context = self.nested_block_context();
        let [block, shadows, templates, public_ctors, levels, np] = context;
        let [parent, raw, start, offset, original] =
            ["parent", "raw", "start", "offset", "original"].map(n);
        require(original <= 1, "nested visit origin must be a bit")?;
        let key = |j, cursor| {
            Fact::NestedVisit(context, [parent, raw, start, offset, original, j, cursor])
        };
        if form == "nil" {
            return Ok(key(0, start));
        }
        let [j, before, after, ty, new_ty, body, out, params, k, u] = [
            "j", "before", "after", "ty", "new_ty", "body", "out", "params", "k", "u",
        ]
        .map(n);
        self.premise(0, key(j, before))?;
        self.premise(
            1,
            Fact::NestedExpand(
                [block, shadows, templates, params, levels],
                body,
                out,
                before,
                after,
            ),
        )?;
        self.premise(2, Fact::ConstType(k, u, new_ty))?;
        require(
            self.stores.expression_arrays.get(params)?.len == np
                && self.stores.level_arrays.get(levels)?.len == u,
            "nested visit has the wrong parameter or universe count",
        )?;
        for premise in [
            CtorOf(k, parent, j),
            Get(raw, j, ty),
            LevelParams(levels, 0),
            LocalsAfter(params, 0),
            ClosePi(body, params, ty),
            ClosePi(out, params, new_ty),
        ] {
            self.structural.premise(premise)?;
        }
        if original == 1 {
            let (entry, original_ctor) = (n("entry"), n("original_ctor"));
            self.structural
                .premise(Get(public_ctors, offset + j, entry))?;
            self.check_const_entry(entry, original_ctor)?;
            let public = self.stores.slots.get(original_ctor)?;
            require(
                public.kind == SlotKind::Constructor && public.u == u && public.ty == ty,
                "nested visit did not start at the public constructor type",
            )?;
            self.structural
                .premise(Uniform(body, block, params, levels))?;
        }
        Ok(key(j + 1, after))
    }

    pub(in crate::ranked) fn nested_scan(&self, form: &str) -> Result<Fact> {
        use StructuralFact::Get;
        let n = |key| self.n(key);
        let context = self.nested_block_context();
        let [block, shadows, templates, public_ctors, _, np] = context;
        let state = |i, cursor, offset| Fact::NestedScan(context, [i, cursor, offset]);
        let len = |id| self.stores.expression_arrays.get(id).map(|a| a.len);
        match form {
            "nil" => Ok(state(0, 0, 0)),
            "finish" => {
                let (originals, aux, total) = (len(block)?, len(templates)?, len(shadows)?);
                require(
                    originals > 0 && aux > 0 && total == originals + aux,
                    "nested expansion has an incomplete type map",
                )?;
                self.premise(0, state(total, aux, len(public_ctors)?))?;
                Ok(Fact::NestedCompiled(context))
            }
            "original" | "aux" => {
                let [i, before, after, offset, parent, entry, raw, ni, count, recursive] = [
                    "i", "before", "after", "offset", "parent", "entry", "raw", "ni", "count",
                    "is_rec",
                ]
                .map(n);
                let original = form == "original";
                self.premise(0, state(i, before, offset))?;
                self.structural.premise(Get(shadows, i, entry))?;
                self.check_const_entry(entry, parent)?;
                self.premise(1, Fact::IndData(parent, [np, ni, count, recursive]))?;
                require(len(raw)? == count, "nested expansion skipped a constructor")?;
                self.premise(
                    2,
                    Fact::NestedVisit(
                        context,
                        [
                            parent,
                            raw,
                            before,
                            offset,
                            u64::from(original),
                            count,
                            after,
                        ],
                    ),
                )?;
                let next = if original {
                    let [c, original_entry] = ["c", "original_entry"].map(n);
                    self.structural.premise(Get(block, i, original_entry))?;
                    self.check_const_entry(original_entry, c)?;
                    let (output, shadow) =
                        (self.stores.slots.get(c)?, self.stores.slots.get(parent)?);
                    require(
                        output.kind == SlotKind::Inductive
                            && output.ty == shadow.ty
                            && output.u == shadow.u,
                        "nested expansion changed an original inductive type",
                    )?;
                    offset + count
                } else {
                    let [recipe, ctor_sources] = ["recipe", "ctor_sources"].map(n);
                    let aux = i
                        .checked_sub(len(block)?)
                        .filter(|&aux| aux < before)
                        .ok_or_else(|| {
                            Error("nested expansion visited an undiscovered auxiliary".into())
                        })?;
                    self.structural.premise(Get(templates, aux, recipe))?;
                    self.premise(3, Fact::NestedCtorList(recipe, raw, ctor_sources))?;
                    offset
                };
                Ok(state(i + 1, after, next))
            }
            _ => unreachable!(),
        }
    }

    fn check_const_entry(&self, entry: Id, id: Id) -> Result<()> {
        require(
            matches!(self.stores.expressions.get(entry)?.node, ExprNode::Const { slot, .. } if slot == id),
            "nested expansion entry refers to a different slot",
        )
    }
}
