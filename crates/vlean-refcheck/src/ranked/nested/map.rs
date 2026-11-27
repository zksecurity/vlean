use super::*;

impl Replay<'_, '_> {
    pub(in crate::ranked) fn nested_check_templates(&self, step: bool) -> Result<Fact> {
        let (templates, hidden) = (self.n("templates"), self.n("hidden"));
        let array = &self.stores.expression_arrays.get(templates)?.node;
        if step {
            let [prefix, recipe, ty] = ["prefix", "recipe", "ty"].map(|key| self.n(key));
            require(
                *array
                    == (ArrayNode::Snoc {
                        prefix,
                        entry: recipe,
                    }),
                "template checking must visit the next recipe",
            )?;
            self.premise(0, Fact::NestedTemplatesChecked(prefix, hidden))?;
            self.structural
                .premise(StructuralFact::ScopeClear(recipe, hidden))?;
            self.stores.public_expression(recipe)?;
            self.premise(1, Fact::Check(recipe, ty))?;
        } else {
            require(
                *array == ArrayNode::Nil,
                "template checking must start at nil",
            )?;
        }
        Ok(Fact::NestedTemplatesChecked(templates, hidden))
    }

    pub(in crate::ranked) fn nested_map(&self) -> Result<Fact> {
        use StructuralFact::{Concat, LevelParams};
        let n = |key| self.n(key);
        let context = self.nested_block_context();
        let restore = self.nested_restore_context();
        let [block, shadows, _, public_ctors, levels, np, shadow_ctors, source_ctors, _] = context;
        let [aliases, targets, aux_types, _, aux_ctors, ctor_sources, _, shifted] = restore;
        let counts = [
            "shadow_recs",
            "public_recs",
            "u",
            "count",
            "nminors",
            "is_rec",
            "large",
        ]
        .map(n);
        let [shadow_recs, public_recs, u, count, nminors, is_rec, large] = counts;
        let [original_types, original_ctors, original_shadow, original_public] = [
            "original_types",
            "original_ctors",
            "original_shadow",
            "original_public",
        ]
        .map(n);
        self.premise(0, Fact::NestedCompiled(context))?;
        self.premise(
            1,
            Fact::FamilySeal([
                shadows,
                shadow_recs,
                u,
                np,
                count,
                nminors,
                is_rec,
                large,
                1,
            ]),
        )?;
        let len = |array| self.stores.expression_arrays.get(array).map(|a| a.len);
        require(
            ctor_sources == source_ctors
                && len(original_types)? == len(block)?
                && len(original_ctors)? == len(public_ctors)?
                && len(shadow_recs)? == count
                && len(public_recs)? == count
                && self.stores.level_arrays.get(shifted)?.len == u
                && self.stores.level_arrays.get(levels)?.len == u,
            "nested restoration maps do not match the complete private family",
        )?;
        let [aux_names, hidden] = ["aux_names", "hidden"].map(n);
        for fact in [
            Concat(original_types, aux_types, shadows),
            Concat(original_ctors, aux_ctors, shadow_ctors),
            Concat(original_types, original_ctors, original_shadow),
            Concat(original_shadow, shadow_recs, aliases),
            Concat(block, public_ctors, original_public),
            Concat(original_public, public_recs, targets),
            LevelParams(shifted, large),
            LevelParams(levels, 0),
            Concat(aux_types, aux_ctors, aux_names),
            Concat(aliases, aux_names, hidden),
        ] {
            self.structural.premise(fact)?;
        }
        Ok(Fact::NestedMaps(
            context,
            restore,
            counts,
            self.premise_rank(1),
            hidden,
        ))
    }
}
