use super::*;

impl Replay<'_, '_> {
    pub(in crate::ranked) fn nested_recursor(
        &self,
        rule: bool,
        hashes: &mut Digests<'_>,
    ) -> Result<Fact> {
        use StructuralFact::{CtorOf, Get, ScopeClear};
        let n = |key| self.n(key);
        let context = self.nested_block_context();
        let restore = self.nested_restore_context();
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
        let [shadow_recs, public_recs, u, _, _, is_rec, large] = counts;
        let [private, hidden] = ["private_rank", "hidden"].map(n);
        let complete = [
            shadow_recs,
            public_recs,
            u,
            n("count"),
            n("nminors"),
            is_rec,
            large,
            private,
            hidden,
        ];
        self.premise(
            0,
            Fact::NestedMaps(context, restore, counts, private, hidden),
        )?;
        let [i, parent, shadow_type_entry, old, old_entry, r, rec_entry, np, ni, nctors] = [
            "i",
            "parent",
            "shadow_type_entry",
            "old",
            "old_entry",
            "r",
            "rec_entry",
            "np",
            "ni",
            "nctors",
        ]
        .map(n);
        for (list, entry, id) in [
            (n("shadows"), shadow_type_entry, parent),
            (shadow_recs, old_entry, old),
            (public_recs, rec_entry, r),
        ] {
            self.structural.premise(Get(list, i, entry))?;
            self.check_const_entry(entry, id)?;
        }
        let public = self.stores.slots.get(r)?;
        let universes = u + large;
        require(
            public.kind == SlotKind::Recursor && public.u == universes,
            "invalid restored recursor slot",
        )?;
        self.premise(1, Fact::IndData(parent, [np, ni, nctors, is_rec]))?;
        require(
            self.premise_rank(1) == private,
            "restored inductive metadata comes from the wrong block",
        )?;
        if !rule {
            let old_ty = n("old_ty");
            self.premise(2, Fact::ConstType(old, universes, old_ty))?;
            require(
                self.premise_rank(2) == private,
                "restored recursor type comes from the wrong block",
            )?;
            self.premise(3, Fact::NestedRestored(restore, np, old_ty, public.ty))?;
            self.structural.premise(ScopeClear(public.ty, hidden))?;
            self.restored_closed(public.ty, universes)?;
            return Ok(Fact::NestedRecType(
                context,
                restore,
                complete,
                [i, r, ni, nctors],
            ));
        }

        let [j, k, ctor_entry, nfields, rhs, old_rhs, before, offset, pos] = [
            "j",
            "k",
            "ctor_entry",
            "nfields",
            "rhs",
            "old_rhs",
            "before",
            "offset",
            "shadow_offset",
        ]
        .map(n);
        require(j < nctors, "restored rule index is out of range")?;
        self.premise(2, Fact::NestedScan(context, [i, before, offset, pos]))?;
        self.structural.premise(CtorOf(k, parent, j))?;
        self.structural
            .premise(Get(n("shadow_ctors"), pos + j, ctor_entry))?;
        self.check_const_entry(ctor_entry, k)?;
        self.premise(3, Fact::CtorData(k, np, nfields))?;
        require(
            self.premise_rank(3) == private,
            "restored constructor metadata comes from the wrong block",
        )?;
        require(
            self.facts
                .judgments
                .contains(&(Fact::PrivateRecItem([old, j, k, nfields, old_rhs]), private)),
            "restoration must start with the exact private computation rule",
        )?;
        let digest = rec_rule(self.stores, hashes, k, old_rhs, nfields)?;
        require(
            self.facts.rec_items.contains(&(old, j, digest)),
            "missing original private recursor rule",
        )?;
        self.premise(4, Fact::NestedRestored(restore, np, old_rhs, rhs))?;
        self.structural.premise(ScopeClear(rhs, hidden))?;
        self.restored_closed(rhs, universes)?;

        let (source_entry, source) = (n("source_entry"), n("source"));
        let public_ctors = n("public_ctors");
        let original = i < self.stores.expression_arrays.get(n("block"))?.len;
        let (array, index) = if original {
            (public_ctors, pos + j)
        } else {
            let original_ctors = self.stores.expression_arrays.get(public_ctors)?.len;
            let pos = pos
                .checked_sub(original_ctors)
                .ok_or_else(|| Error("invalid auxiliary constructor offset".into()))?;
            (n("source_ctors"), pos + j)
        };
        self.structural.premise(Get(array, index, source_entry))?;
        self.check_const_entry(source_entry, source)?;
        require(
            self.stores.slots.get(source)?.kind == SlotKind::Constructor,
            "restored rule must apply to a constructor",
        )?;
        Ok(Fact::NestedRecRule(
            context,
            restore,
            complete,
            [i, r, j, source, nfields, rhs],
        ))
    }

    fn restored_closed(&self, value: Id, u: u64) -> Result<()> {
        let expr = self.stores.expressions.get(value)?;
        require(
            expr.fvb == 0 && expr.lbr == 0 && expr.lpb <= u,
            "restored recursor term is not closed in its declaration scope",
        )
    }
}
