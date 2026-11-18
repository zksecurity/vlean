use super::*;

impl Rule<'_> {
    pub(in crate::rule) fn nested_check_templates(&mut self, step: bool) {
        let templates = self.n("templates");
        if step {
            let [prefix, recipe, ty] = ["prefix", "recipe", "ty"].map(|key| self.n(key));
            self.array(false, templates.clone(), prefix.clone(), recipe.clone());
            self.premise(0, Bus::NestedTemplatesChecked, [prefix]);
            self.premise(1, Bus::Check, [recipe, ty]);
        } else {
            let [snoc, ..] = self.ea(templates.clone());
            self.eq(snoc, c(0));
        }
        self.conclusion(Bus::NestedTemplatesChecked, [templates]);
    }

    pub(in crate::rule) fn nested_map(&mut self) {
        let context = self.nested_block_context();
        let restore = self.nested_restore_context();
        let [block, shadows, _, public_ctors, levels, np, shadow_ctors, source_ctors, _] =
            context.clone();
        let [aliases, targets, aux_types, _, aux_ctors, ctor_sources, _, shifted] = restore.clone();
        let counts = [
            "shadow_recs",
            "public_recs",
            "u",
            "count",
            "nminors",
            "is_rec",
            "large",
        ]
        .map(|key| self.n(key));
        let [shadow_recs, public_recs, u, count, nminors, is_rec, large] = counts.clone();
        let [original_types, original_ctors, original_shadow, original_public] = [
            "original_types",
            "original_ctors",
            "original_shadow",
            "original_public",
        ]
        .map(|key| self.n(key));
        self.premise(0, Bus::NestedCompiled, context.clone());
        self.premise(
            1,
            Bus::FamilySeal,
            [
                shadows.clone(),
                shadow_recs.clone(),
                u.clone(),
                np,
                count.clone(),
                nminors,
                is_rec,
                large.clone(),
            ],
        );
        self.eq(ctor_sources, source_ctors);
        for [left, right, out] in [
            [original_types.clone(), aux_types, shadows],
            [original_ctors.clone(), aux_ctors, shadow_ctors],
            [
                original_types.clone(),
                original_ctors.clone(),
                original_shadow.clone(),
            ],
            [original_shadow, shadow_recs.clone(), aliases],
            [block.clone(), public_ctors.clone(), original_public.clone()],
            [original_public, public_recs.clone(), targets],
        ] {
            self.need(Bus::Concat, [left, right, out]);
        }
        for [left, right] in [[block, original_types], [public_ctors, original_ctors]] {
            let [_, _, _, len, _, _] = self.ea(left);
            let [_, _, _, other, _, _] = self.ea(right);
            self.eq(len, other);
        }
        for recs in [shadow_recs, public_recs] {
            let [_, _, _, len, _, _] = self.ea(recs);
            self.eq(len, count.clone());
        }
        let [_, _, _, len, _] = self.la(shifted.clone());
        self.eq(len, u.clone());
        let [_, _, _, len, _] = self.la(levels.clone());
        self.eq(len, u);
        self.need(Bus::LevelParams, [levels, c(0)]);
        self.need(Bus::LevelParams, [shifted, large]);
        self.conclusion(
            Bus::NestedMaps,
            context.into_iter().chain(restore).chain(counts),
        );
    }
}
