use super::*;

impl Rule<'_> {
    pub(super) fn nested_maps_context(&self) -> Vec<E> {
        self.nested_block_context()
            .into_iter()
            .chain(self.nested_restore_context())
            .chain(
                [
                    "shadow_recs",
                    "public_recs",
                    "u",
                    "count",
                    "nminors",
                    "is_rec",
                    "large",
                    "private_rank",
                    "hidden",
                ]
                .map(|key| self.n(key)),
            )
            .collect()
    }

    pub(in crate::rule) fn nested_recursor(&mut self, rule: bool) {
        let context = self.nested_maps_context();
        self.premise(0, Bus::NestedMaps, context.clone());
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
        .map(|key| self.n(key));
        for [list, entry, id] in [
            [self.n("shadows"), shadow_type_entry, parent.clone()],
            [self.n("shadow_recs"), old_entry, old.clone()],
            [self.n("public_recs"), rec_entry, r.clone()],
        ] {
            self.need(Bus::Get, [list, i.clone(), entry.clone()]);
            self.ex(entry, CONST, &[id]);
        }
        let private = self.n("private_rank");
        let universe_count = self.n("u") + self.n("large");
        let public = slot(&mut self.s, &self.g, r.clone());
        self.eq(public.kind, c(REC));
        self.eq(public.u.clone(), universe_count.clone());
        let rank = self.premise(
            1,
            Bus::IndData,
            [
                parent.clone(),
                np.clone(),
                ni.clone(),
                nctors.clone(),
                self.n("is_rec"),
            ],
        );
        self.eq(rank, private.clone());
        let restore = self.nested_restore_context();
        let hidden = self.n("hidden");
        if !rule {
            let old_ty = self.n("old_ty");
            let rank = self.premise(
                2,
                Bus::ConstType,
                [old, universe_count.clone(), old_ty.clone()],
            );
            self.eq(rank, private);
            self.premise(
                3,
                Bus::NestedRestored,
                restore.into_iter().chain([np, old_ty, public.ty.clone()]),
            );
            let value = expression(&mut self.s, &self.g, public.ty.clone());
            declaration_expr(&mut self.s, &self.g, &value, universe_count);
            self.need(Bus::ScopeClear, [public.ty, hidden]);
            self.conclusion(
                Bus::NestedRecType,
                context.into_iter().chain([i, r, ni, nctors]),
            );
            return;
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
        .map(|key| self.n(key));
        self.lt(j.clone(), nctors);
        self.premise(
            2,
            Bus::NestedScan,
            self.nested_block_context()
                .into_iter()
                .chain([i.clone(), before, offset, pos.clone()]),
        );
        self.need(Bus::CtorOf, [k.clone(), parent, j.clone()]);
        self.need(
            Bus::Get,
            [
                self.n("shadow_ctors"),
                pos.clone() + j.clone(),
                ctor_entry.clone(),
            ],
        );
        self.ex(ctor_entry, CONST, std::slice::from_ref(&k));
        let rank = self.premise(3, Bus::CtorData, [k.clone(), np.clone(), nfields.clone()]);
        self.eq(rank, private.clone());
        self.need(
            Bus::PrivateRecItem,
            [
                old.clone(),
                j.clone(),
                k.clone(),
                nfields.clone(),
                old_rhs.clone(),
                private,
            ],
        );
        let ctor_addr = self.s.record(Bus::Address, k, &self.g);
        let old_digest = self.s.record(Bus::ExprHash, old_rhs.clone(), &self.g);
        let rule_digest = self.s.tagged(
            &self.g,
            tag::REC_RULE,
            std::slice::from_ref(&nfields),
            &[ctor_addr, old_digest],
        );
        self.need(
            Bus::RecItem,
            [old, j.clone()].into_iter().chain(rule_digest),
        );
        self.premise(
            4,
            Bus::NestedRestored,
            restore.into_iter().chain([np, old_rhs, rhs.clone()]),
        );
        self.need(Bus::ScopeClear, [rhs.clone(), hidden]);
        let value = expression(&mut self.s, &self.g, rhs.clone());
        declaration_expr(&mut self.s, &self.g, &value, universe_count);

        let [_, _, _, count, _, _] = self.ea(self.n("block"));
        let original = self.s.less_than(&self.g, i.clone(), count);
        let original_gate = self.s.and(self.g.clone(), original.clone());
        let auxiliary_gate = self.s.and(self.g.clone(), c(1) - original);
        let [source_entry, source] = ["source_entry", "source"].map(|key| self.n(key));
        let public_ctors = self.n("public_ctors");
        let [_, _, _, num_public, _, _] = self.ea(public_ctors.clone());
        self.s.lookup(
            Bus::Get,
            [public_ctors, pos.clone() + j.clone(), source_entry.clone()],
            original_gate,
        );
        self.s.le(&auxiliary_gate, num_public.clone(), pos.clone());
        self.s.lookup(
            Bus::Get,
            [
                self.n("source_ctors"),
                pos + j.clone() - num_public,
                source_entry.clone(),
            ],
            auxiliary_gate,
        );
        self.ex(source_entry, CONST, std::slice::from_ref(&source));
        let ctor = slot(&mut self.s, &self.g, source.clone());
        self.eq(ctor.kind, c(CTOR));
        self.conclusion(
            Bus::NestedRecRule,
            context.into_iter().chain([i, r, j, source, nfields, rhs]),
        );
    }
}
