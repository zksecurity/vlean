use super::*;

impl Rule<'_> {
    pub(in crate::rule) fn scope_clear(&mut self) {
        let [e, hidden] = ["e", "hidden"].map(|key| self.n(key));
        let node = expression(&mut self.s, &self.g, e.clone());
        for (tag, children) in [
            (FVAR, &[1][..]),
            (CONST, &[][..]),
            (APP, &[0, 1][..]),
            (LAM, &[0, 1][..]),
            (PI, &[0, 1][..]),
            (LET, &[0, 1, 2][..]),
            (PROJ, &[2][..]),
        ] {
            let same = self.s.is_zero(&self.g, node.kind.clone() - c(tag));
            let active = self.s.and(self.g.clone(), same);
            if matches!(tag, CONST | PROJ) {
                self.s.lookup(
                    Bus::IndMember,
                    [node.fields[0].clone(), hidden.clone(), c(0)],
                    active.clone(),
                );
            }
            for &child in children {
                self.s.lookup(
                    Bus::ScopeClear,
                    [node.fields[child].clone(), hidden.clone()],
                    active.clone(),
                );
            }
        }
        self.give(Bus::ScopeClear, [e, hidden]);
    }

    pub(in crate::rule) fn nested_check_templates(&mut self, step: bool) {
        let [templates, hidden] = ["templates", "hidden"].map(|key| self.n(key));
        if step {
            let [prefix, recipe, ty] = ["prefix", "recipe", "ty"].map(|key| self.n(key));
            self.array(false, templates.clone(), prefix.clone(), recipe.clone());
            self.premise(0, Bus::NestedTemplatesChecked, [prefix, hidden.clone()]);
            self.need(Bus::ScopeClear, [recipe.clone(), hidden.clone()]);
            self.need(Bus::ExprPrivate, [recipe.clone(), c(0)]);
            self.premise(1, Bus::Check, [recipe, ty]);
        } else {
            let [snoc, ..] = self.ea(templates.clone());
            self.eq(snoc, c(0));
        }
        self.conclusion(Bus::NestedTemplatesChecked, [templates, hidden]);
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
        let private_rank = self.premise(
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
                c(1),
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
        let [aux_names, hidden] = ["aux_names", "hidden"].map(|key| self.n(key));
        self.need(
            Bus::Concat,
            [self.n("aux_types"), self.n("aux_ctors"), aux_names.clone()],
        );
        self.need(Bus::Concat, [self.n("aliases"), aux_names, hidden.clone()]);
        self.conclusion(
            Bus::NestedMaps,
            context
                .into_iter()
                .chain(restore)
                .chain(counts)
                .chain([private_rank, hidden]),
        );
    }
}
