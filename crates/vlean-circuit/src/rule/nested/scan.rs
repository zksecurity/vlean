use super::*;

impl Rule<'_> {
    pub(super) fn nested_block_context(&self) -> [E; 9] {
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

    pub(in crate::rule) fn nested_visit(&mut self, form: &str) {
        let context = self.nested_block_context();
        let [block, shadows, templates, public_ctors, levels, np, shadow_ctors, source_ctors, ctor_recipes] =
            context.clone();
        let [parent, raw, start, offset] =
            ["parent", "raw", "start", "offset"].map(|key| self.n(key));
        let origin = self.s.flag(&self.g, "original");
        let shadow_offset = self.n("shadow_offset");
        let [local_sources, recipe] = ["local_sources", "recipe"].map(|key| self.n(key));
        let auxiliary = c(1) - origin.clone();
        let source_key = self.s.and(local_sources.clone(), auxiliary.clone());
        let recipe_key = self.s.and(recipe.clone(), auxiliary.clone());
        let key = |j, cursor| {
            context.clone().into_iter().chain([
                parent.clone(),
                raw.clone(),
                start.clone(),
                offset.clone(),
                origin.clone(),
                shadow_offset.clone(),
                source_key.clone(),
                recipe_key.clone(),
                j,
                cursor,
            ])
        };
        if form == "nil" {
            self.conclusion(Bus::NestedVisit, key(c(0), start.clone()));
            return;
        }

        let [j, before, after, ty, new_ty, body, out, params, ctor, u, entry, original_ctor] = [
            "j",
            "before",
            "after",
            "ty",
            "new_ty",
            "body",
            "out",
            "params",
            "k",
            "u",
            "entry",
            "original_ctor",
        ]
        .map(|key| self.n(key));
        self.premise(0, Bus::NestedVisit, key(j.clone(), before.clone()));
        self.premise(
            1,
            Bus::NestedExpand,
            [
                block.clone(),
                shadows,
                templates,
                params.clone(),
                levels.clone(),
                body.clone(),
                out.clone(),
                before,
                after.clone(),
            ],
        );
        self.premise(2, Bus::ConstType, [ctor.clone(), u.clone(), new_ty.clone()]);
        self.need(Bus::CtorOf, [ctor.clone(), parent.clone(), j.clone()]);
        let private_entry = self.n("private_entry");
        self.need(
            Bus::Get,
            [
                shadow_ctors,
                shadow_offset.clone() + j.clone(),
                private_entry.clone(),
            ],
        );
        self.ex(private_entry, CONST, &[ctor]);
        self.need(Bus::Get, [raw.clone(), j.clone(), ty.clone()]);
        self.need(Bus::ExprPrivate, [ty.clone(), c(0)]);
        self.need(Bus::ExprPrivate, [body.clone(), c(0)]);
        let [_, _, _, len, _, _] = self.ea(params.clone());
        self.eq(len, np);
        let [_, _, _, len, _] = self.la(levels.clone());
        self.eq(len, u);
        self.need(Bus::LevelParams, [levels.clone(), c(0)]);
        self.need(Bus::LocalsAfter, [params.clone(), c(0)]);
        self.need(Bus::ClosePi, [body.clone(), params.clone(), ty.clone()]);
        self.need(Bus::ClosePi, [out, params.clone(), new_ty]);

        let active = self.s.and(self.g.clone(), origin.clone());
        self.s.lookup(
            Bus::Get,
            [public_ctors, offset.clone() + j.clone(), entry.clone()],
            active.clone(),
        );
        let item = expression(&mut self.s, &active, entry);
        self.s.eq(active.clone(), item.kind, c(CONST));
        self.s.eq(
            active.clone(),
            item.fields[0].clone(),
            original_ctor.clone(),
        );
        self.s.lookup(
            Bus::SlotPrivate,
            [original_ctor.clone(), c(0)],
            active.clone(),
        );
        let public = slot(&mut self.s, &active, original_ctor);
        self.s.lt(&active, c(0), public.rank);
        self.s.eq(active.clone(), public.kind, c(CTOR));
        self.s.eq(active.clone(), public.u, self.n("u"));
        self.s.eq(active.clone(), public.ty, ty);
        self.s
            .lookup(Bus::Uniform, [body, block, params, levels], active);
        let active = self.s.and(self.g.clone(), auxiliary.clone());
        let source = self.n("source_entry");
        self.s.lookup(
            Bus::Get,
            [local_sources.clone(), j.clone(), source.clone()],
            active.clone(),
        );
        self.s.le(&active, offset.clone(), shadow_offset.clone());
        let position = shadow_offset.clone() - offset.clone() + j.clone();
        self.s.lookup(
            Bus::Get,
            [source_ctors, position.clone(), source],
            active.clone(),
        );
        self.s
            .lookup(Bus::Get, [ctor_recipes, position, recipe.clone()], active);

        self.conclusion(Bus::NestedVisit, key(j + c(1), after));
    }

    pub(in crate::rule) fn nested_scan(&mut self, form: &str) {
        let context = self.nested_block_context();
        let [block, shadows, templates, public_ctors, _, np, shadow_ctors, source_ctors, ctor_recipes] =
            context.clone();
        let state = |i, cursor, offset, shadow_offset| {
            context
                .clone()
                .into_iter()
                .chain([i, cursor, offset, shadow_offset])
        };
        match form {
            "nil" => self.conclusion(Bus::NestedScan, state(c(0), c(0), c(0), c(0))),
            "finish" => {
                let [_, _, _, originals, _, _] = self.ea(block);
                let [_, _, _, count, _, _] = self.ea(shadows);
                let [_, _, _, cursor, _, _] = self.ea(templates);
                let [_, _, _, offset, _, _] = self.ea(public_ctors);
                let [_, _, _, total_ctors, _, _] = self.ea(shadow_ctors);
                for arr in [source_ctors, ctor_recipes] {
                    let [_, _, _, copied, _, _] = self.ea(arr);
                    self.eq(total_ctors.clone(), offset.clone() + copied);
                }
                self.lt(c(0), originals.clone());
                self.lt(c(0), cursor.clone());
                self.eq(count.clone(), originals + cursor.clone());
                self.premise(
                    0,
                    Bus::NestedScan,
                    state(count, cursor, offset, total_ctors),
                );
                self.conclusion(Bus::NestedCompiled, context);
            }
            "original" | "aux" => {
                let [i, before, after, offset, parent, entry, raw, ni, count, recursive] = [
                    "i", "before", "after", "offset", "parent", "entry", "raw", "ni", "count",
                    "is_rec",
                ]
                .map(|key| self.n(key));
                let original = form == "original";
                let shadow_offset = self.n("shadow_offset");
                self.premise(
                    0,
                    Bus::NestedScan,
                    state(
                        i.clone(),
                        before.clone(),
                        offset.clone(),
                        shadow_offset.clone(),
                    ),
                );
                self.need(Bus::Get, [shadows, i.clone(), entry.clone()]);
                self.ex(entry, CONST, std::slice::from_ref(&parent));
                let (local_sources, recipe) = if original {
                    (c(0), c(0))
                } else {
                    (self.n("ctor_sources"), self.n("recipe"))
                };
                self.premise(
                    1,
                    Bus::IndData,
                    [parent.clone(), np, ni, count.clone(), recursive],
                );
                let [_, _, _, len, _, _] = self.ea(raw.clone());
                self.eq(len, count.clone());
                self.premise(
                    2,
                    Bus::NestedVisit,
                    context.clone().into_iter().chain([
                        parent.clone(),
                        raw.clone(),
                        before.clone(),
                        offset.clone(),
                        c(u32::from(original)),
                        shadow_offset.clone(),
                        local_sources.clone(),
                        recipe.clone(),
                        count.clone(),
                        after.clone(),
                    ]),
                );
                let next = if original {
                    let [orig, original_entry] = ["c", "original_entry"].map(|key| self.n(key));
                    self.need(Bus::Get, [block, i.clone(), original_entry.clone()]);
                    self.ex(original_entry, CONST, std::slice::from_ref(&orig));
                    let parent = slot(&mut self.s, &self.g, parent);
                    self.need(Bus::SlotPrivate, [orig.clone(), c(0)]);
                    let output = slot(&mut self.s, &self.g, orig);
                    self.lt(c(0), output.rank.clone());
                    self.lt(c(0), parent.rank.clone());
                    self.eq(output.kind, c(IND));
                    self.eq(output.ty, parent.ty);
                    self.eq(output.u, parent.u);
                    offset + count.clone()
                } else {
                    let [_, _, _, originals, _, _] = self.ea(block);
                    self.le(originals.clone(), i.clone());
                    let auxiliary = i.clone() - originals;
                    self.lt(auxiliary.clone(), before);
                    self.need(Bus::Get, [templates, auxiliary, recipe.clone()]);
                    self.premise(3, Bus::NestedCtorList, [recipe, raw, local_sources]);
                    offset
                };
                self.conclusion(
                    Bus::NestedScan,
                    state(i + c(1), after, next, shadow_offset + count),
                );
            }
            _ => unreachable!(),
        }
    }
}
