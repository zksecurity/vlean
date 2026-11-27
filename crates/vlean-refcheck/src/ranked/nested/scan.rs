use super::*;

impl Replay<'_, '_> {
    pub(super) fn nested_block_context(&self) -> [u64; 9] {
        [
            "block",
            "shadows",
            "templates",
            "public_ctors",
            "levels",
            "np",
            "shadow_ctors",
            "source_ctors",
            "ctor_recipes",
        ]
        .map(|key| self.n(key))
    }

    pub(in crate::ranked) fn nested_visit(&self, form: &str) -> Result<Fact> {
        use StructuralFact::{ClosePi, CtorOf, Get, LevelParams, LocalsAfter, Uniform};
        let n = |key| self.n(key);
        let context = self.nested_block_context();
        let [block, shadows, templates, public_ctors, levels, np, shadow_ctors, source_ctors, ctor_recipes] =
            context;
        let [parent, raw, start, offset, original] =
            ["parent", "raw", "start", "offset", "original"].map(n);
        require(original <= 1, "nested visit origin must be a bit")?;
        let shadow_offset = n("shadow_offset");
        let [local_sources, recipe] = if original == 0 {
            ["local_sources", "recipe"].map(n)
        } else {
            [0, 0]
        };
        let key = |j, cursor| {
            Fact::NestedVisit(
                context,
                [
                    parent,
                    raw,
                    start,
                    offset,
                    original,
                    shadow_offset,
                    local_sources,
                    recipe,
                    j,
                    cursor,
                ],
            )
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
        self.stores.public_expression(ty)?;
        self.stores.public_expression(body)?;
        let private_entry = n("private_entry");
        self.structural
            .premise(Get(shadow_ctors, shadow_offset + j, private_entry))?;
        self.check_const_entry(private_entry, k)?;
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
                matches!(public.role, SlotRole::Admitted { .. }),
                "nested block member must be admitted locally",
            )?;
            require(
                public.kind == SlotKind::Constructor && public.u == u && public.ty == ty,
                "nested visit did not start at the public constructor type",
            )?;
            self.structural
                .premise(Uniform(body, block, params, levels))?;
        } else {
            let position = shadow_offset
                .checked_sub(offset)
                .ok_or_else(|| Error("invalid private constructor offset".into()))?
                + j;
            let source = n("source_entry");
            self.structural.premise(Get(local_sources, j, source))?;
            self.structural
                .premise(Get(source_ctors, position, source))?;
            self.structural
                .premise(Get(ctor_recipes, position, recipe))?;
        }
        Ok(key(j + 1, after))
    }

    pub(in crate::ranked) fn nested_scan(&self, form: &str) -> Result<Fact> {
        use StructuralFact::Get;
        let n = |key| self.n(key);
        let context = self.nested_block_context();
        let [block, shadows, templates, public_ctors, _, np, shadow_ctors, source_ctors, ctor_recipes] =
            context;
        let state = |i, cursor, offset, shadow_offset| {
            Fact::NestedScan(context, [i, cursor, offset, shadow_offset])
        };
        let len = |id| self.stores.expression_arrays.get(id).map(|a| a.len);
        match form {
            "nil" => Ok(state(0, 0, 0, 0)),
            "finish" => {
                let (originals, aux, total) = (len(block)?, len(templates)?, len(shadows)?);
                require(
                    originals > 0 && aux > 0 && total == originals + aux,
                    "nested expansion has an incomplete type map",
                )?;
                let (offset, total_ctors) = (len(public_ctors)?, len(shadow_ctors)?);
                require(
                    total_ctors == offset + len(source_ctors)?
                        && total_ctors == offset + len(ctor_recipes)?,
                    "nested expansion has an incomplete constructor map",
                )?;
                self.premise(0, state(total, aux, offset, total_ctors))?;
                Ok(Fact::NestedCompiled(context))
            }
            "original" | "aux" => {
                let [i, before, after, offset, parent, entry, raw, ni, count, recursive] = [
                    "i", "before", "after", "offset", "parent", "entry", "raw", "ni", "count",
                    "is_rec",
                ]
                .map(n);
                let original = form == "original";
                let shadow_offset = n("shadow_offset");
                self.premise(0, state(i, before, offset, shadow_offset))?;
                let [local_sources, recipe] = if original {
                    [0, 0]
                } else {
                    ["ctor_sources", "recipe"].map(n)
                };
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
                            shadow_offset,
                            local_sources,
                            recipe,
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
                        matches!(output.role, SlotRole::Admitted { .. })
                            && shadow.role != SlotRole::Imported,
                        "nested block member must be admitted locally",
                    )?;
                    require(
                        output.kind == SlotKind::Inductive
                            && output.ty == shadow.ty
                            && output.u == shadow.u,
                        "nested expansion changed an original inductive type",
                    )?;
                    offset + count
                } else {
                    let aux = i
                        .checked_sub(len(block)?)
                        .filter(|&aux| aux < before)
                        .ok_or_else(|| {
                            Error("nested expansion visited an undiscovered auxiliary".into())
                        })?;
                    self.structural.premise(Get(templates, aux, recipe))?;
                    self.premise(3, Fact::NestedCtorList(recipe, raw, local_sources))?;
                    offset
                };
                Ok(state(i + 1, after, next, shadow_offset + count))
            }
            _ => unreachable!(),
        }
    }

    pub(super) fn check_const_entry(&self, entry: Id, id: Id) -> Result<()> {
        require(
            matches!(self.stores.expressions.get(entry)?.node, ExprNode::Const { slot, .. } if slot == id),
            "nested expansion entry refers to a different slot",
        )
    }
}
