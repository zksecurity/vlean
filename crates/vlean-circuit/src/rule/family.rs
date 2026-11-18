use super::*;

impl Rule<'_> {
    pub(super) fn ordered_locals(&mut self, nil: bool) {
        let (xs, d) = (self.n("xs"), self.n("d"));
        if nil {
            let [snoc, ..] = self.ea(xs.clone());
            self.eq(snoc, c(0));
        } else {
            let (p, x) = (self.n("p"), self.n("x"));
            self.array(false, xs.clone(), p.clone(), x.clone());
            let depth = self.ex(x, FVAR, &[]).fields[0].clone();
            let [_, _, _, _, _, bound] = self.ea(p.clone());
            self.le(bound, depth.clone());
            self.le(d.clone(), depth);
            self.need(Bus::LocalsAfter, [p, d.clone()]);
        }
        self.give(Bus::LocalsAfter, [xs, d]);
    }

    pub(super) fn family_type(&mut self) {
        let (id, last, block) = (self.n("c"), self.n("last"), self.n("block"));
        let ind = slot(&mut self.s, &self.g, id.clone());
        self.eq(ind.kind.clone(), c(IND));
        self.eq(ind.rank.clone(), last.clone());
        let [snoc, _, entry, len, _, _] = self.ea(block.clone());
        self.eq(snoc, c(1));
        self.eq(len, c(1));
        let [_, levels, _] = self.ex(entry, CONST, std::slice::from_ref(&id)).fields;
        let [_, _, _, universe_count, _] = self.la(levels);
        self.eq(universe_count, c(0));
        self.need(
            Bus::AdmissionSpan,
            [c(1), block.clone(), self.rank.clone(), last.clone()],
        );
        self.need(
            Bus::BlockDone,
            [block.clone(), self.rank.clone(), last.clone()],
        );
        self.need(Bus::Occurs, [ind.ty.clone(), block.clone(), c(0)]);
        self.check_formed_type(ind.ty.clone());
        self.conclusion(Bus::ConstType, [id.clone(), ind.u, ind.ty]);
        self.conclusion(Bus::FamilyType, [block, id, last]);
    }

    fn check_formed_type(&mut self, ty: E) {
        let (s, sort) = (self.n("S"), self.n("sort"));
        self.ex(sort.clone(), SORT, &[]);
        self.premise(0, Bus::Check, [ty, s.clone()]);
        self.optional(1, Bus::Red, s, sort);
    }

    pub(super) fn contains_expr(&mut self, nil: bool) {
        let (xs, x) = (self.n("xs"), self.n("x"));
        let bit = if nil {
            let [snoc, ..] = self.ea(xs.clone());
            self.eq(snoc, c(0));
            c(0)
        } else {
            let (p, tail, inner, bit) =
                (self.n("p"), self.n("tail"), self.n("inner"), self.n("bit"));
            self.array(false, xs.clone(), p.clone(), tail.clone());
            self.need(Bus::Contains, [p, x.clone(), inner.clone()]);
            let hit = self.s.is_zero(&self.g, x.clone() - tail);
            let result = self.bit_or(hit, inner);
            self.eq(result, bit.clone());
            bit
        };
        self.give(Bus::Contains, [xs, x, bit]);
    }

    pub(super) fn family_fields(&mut self, form: &str) {
        let (block, fields, indices, l) = (
            self.n("block"),
            self.n("fields"),
            self.n("result_indices"),
            self.n("l"),
        );
        let erasable = if form == "fields-nil" {
            let [snoc, ..] = self.ea(fields.clone());
            self.eq(snoc, c(0));
            c(1)
        } else {
            let (p, x, ty, inferred, sort, field_level) = (
                self.n("p"),
                self.n("x"),
                self.n("A"),
                self.n("S"),
                self.n("sort"),
                self.n("field_level"),
            );
            self.array(false, fields.clone(), p.clone(), x.clone());
            let [_, carried, _] = self.ex(x.clone(), FVAR, &[]).fields;
            self.eq(carried, ty.clone());
            self.ex(sort.clone(), SORT, std::slice::from_ref(&field_level));
            let prefix_erasable = self.n("prefix_erasable");
            self.premise(
                0,
                Bus::FamilyFields,
                [
                    block.clone(),
                    p,
                    indices.clone(),
                    l.clone(),
                    prefix_erasable.clone(),
                ],
            );
            self.premise(1, Bus::Check, [ty, inferred.clone()]);
            self.optional(2, Bus::Red, inferred, sort);
            if form == "fields-prop" {
                self.need(Bus::Zero, [l.clone()]);
            } else {
                self.premise(3, Bus::Leq, [field_level.clone(), c(0), l.clone(), c(0)]);
            }
            let visible = self.n("visible");
            self.need(Bus::Contains, [indices.clone(), x, visible.clone()]);
            let field = level(&mut self.s, &self.g, field_level);
            let erased_field = self.bit_or(field.zero, visible);
            let all = self.s.and(prefix_erasable, erased_field);
            let erasable = self.n("erasable");
            self.eq(erasable.clone(), all);
            erasable
        };
        self.conclusion(Bus::FamilyFields, [block, fields, indices, l, erasable]);
    }

    fn family_context(&self, count: E, root: D) -> Vec<E> {
        [
            "block",
            "c",
            "r",
            "ctors",
            "minors",
            "rhses",
            "params",
            "ind_const",
            "motive",
            "rec_applied",
            "prefix",
            "shifted",
            "l",
        ]
        .map(|key| self.n(key))
        .into_iter()
        .chain([self.rank.clone(), count])
        .chain(root)
        .collect()
    }

    fn family_chain(context: &[E], j: E, flags: [E; 3], spec: D, rules: D) -> Vec<E> {
        context
            .iter()
            .cloned()
            .chain([j])
            .chain(flags)
            .chain(spec)
            .chain(rules)
            .collect()
    }

    fn relative_type(&mut self, ty: E, witness_name: &str) -> D {
        let digest = self.s.digest(witness_name);
        self.need(
            Bus::BlockHash,
            [self.n("block"), ty].into_iter().chain(digest.clone()),
        );
        digest
    }

    fn publish_family_member(&mut self, id: E, member: Slot, role: u32, j: E, root: &D, info: D) {
        let ty = expression(&mut self.s, &self.g, member.ty.clone());
        self.eq(ty.ax, member.ax.clone());
        self.publish_inductive_member(id, member, role, j, root, info);
    }

    pub(super) fn family_admission(&mut self) {
        let (id, rec_id) = (self.n("c"), self.n("r"));
        let ind = slot(&mut self.s, &self.g, id.clone());
        let rec = slot(&mut self.s, &self.g, rec_id.clone());
        self.eq(ind.kind.clone(), c(IND));
        self.eq(rec.kind.clone(), c(REC));
        let large = self.s.flag(&self.g, "large");
        self.eq(rec.u.clone(), ind.u.clone() + large.clone());

        let (block, first, last) = (self.n("block"), self.n("first"), self.rank.clone());
        self.need(
            Bus::AdmissionSpan,
            [c(1), block.clone(), first.clone(), last.clone()],
        );
        self.need(
            Bus::FamilyType,
            [block.clone(), id.clone(), last.clone(), first.clone()],
        );

        let shifted = self.n("shifted");
        let [_, _, _, u, _] = self.la(shifted.clone());
        self.eq(u, ind.u.clone());
        self.need(Bus::LevelParams, [shifted.clone(), large.clone()]);
        let t_shifted = self.n("t_shifted");
        self.need(
            Bus::LInst,
            [ind.ty.clone(), shifted.clone(), t_shifted.clone()],
        );
        self.ex(self.n("ind_const"), CONST, &[id.clone(), shifted]);

        let (params, indices, full_indices) =
            (self.n("params"), self.n("indices"), self.n("full_indices"));
        let [_, _, _, nparams, _, params_bound] = self.ea(params.clone());
        let [_, _, _, nidx, ..] = self.ea(indices.clone());
        let (result_sort, l) = (self.n("result_sort"), self.n("l"));
        self.ex(result_sort.clone(), SORT, std::slice::from_ref(&l));
        self.need(Bus::Concat, [params, indices, full_indices.clone()]);
        self.need(Bus::LocalsAfter, [full_indices.clone(), c(0)]);
        self.need(Bus::ClosePi, [result_sort, full_indices, t_shifted]);

        let [_, _, _, nctors, ..] = self.ea(self.n("ctors"));
        for array in [self.n("minors"), self.n("rhses")] {
            let [_, _, _, len, ..] = self.ea(array);
            self.eq(nctors.clone(), len);
        }

        let [recursive, erasable, nullary] =
            ["recursive", "erasable", "nullary"].map(|key| self.s.flag(&self.g, key));
        let [spec_chain, rule_chain] = ["spec-chain", "rule-chain"].map(|key| self.s.digest(key));
        let spec = self.s.tagged(
            &self.g,
            tag::IND_SPEC,
            std::slice::from_ref(&nctors),
            &[spec_chain.clone()],
        );
        let root = self.s.tagged(
            &self.g,
            tag::ADDR_BLOCK,
            &[ind.u.clone(), nparams.clone(), c(1)],
            &[spec],
        );
        let context = self.family_context(nidx.clone(), root.clone());
        self.need(
            Bus::FamilyChain,
            Self::family_chain(
                &context,
                nctors.clone(),
                [recursive.clone(), erasable.clone(), nullary.clone()],
                spec_chain.clone(),
                rule_chain.clone(),
            ),
        );
        let result_level = level(&mut self.s, &self.g, l);
        let no_ctors = self.s.is_zero(&self.g, nctors.clone());
        let one_ctor = self.s.is_zero(&self.g, nctors.clone() - c(1));
        let subsingleton = self.s.and(one_ctor.clone(), erasable);
        let expected_mode = self.bit_or(result_level.positive, no_ctors + subsingleton);
        self.eq(large.clone(), expected_mode);
        let k = self.n("has_k");
        let nullary = self.s.and(nullary, one_ctor);
        let expected_k = self.s.and(result_level.zero, nullary);
        self.eq(k.clone(), expected_k);

        self.ex(
            self.n("rec_const"),
            CONST,
            &[rec_id.clone(), self.n("rec_levels")],
        );
        let [_, _, _, rec_u, _] = self.la(self.n("rec_levels"));
        self.eq(rec_u, rec.u.clone());
        self.need(Bus::LevelParams, [self.n("rec_levels"), c(0)]);
        self.family_rec_shape(rec.ty.clone(), params_bound, large);

        let rec_name = self.s.tagged(
            &self.g,
            tag::NAME_STR,
            &[c(3), c(114), c(101), c(99)],
            std::slice::from_ref(&ind.name),
        );
        self.s.digest_eq(&self.g, &rec.name, &rec_name);

        let ind_block = self.relative_type(ind.ty.clone(), "ind-block");
        let initial_spec = self.s.compress(&self.g, ind.name.clone(), ind_block);
        let initial_rules = self.s.record(Bus::ExprHash, rec.ty.clone(), &self.g);
        self.give(
            Bus::FamilyChain,
            Self::family_chain(
                &context,
                c(0),
                [c(0), c(1), c(1)],
                initial_spec,
                initial_rules,
            ),
        );

        let ih = self.s.record(Bus::ExprHash, ind.ty.clone(), &self.g);
        let ii = self.s.tagged(
            &self.g,
            tag::INFO_IND,
            &[
                ind.u.clone(),
                nparams.clone(),
                nidx.clone(),
                nctors.clone(),
                recursive,
            ],
            &[ih],
        );
        let ri = self.s.tagged(
            &self.g,
            tag::INFO_REC,
            &[
                rec.u.clone(),
                nparams,
                nidx.clone(),
                c(1),
                nctors.clone(),
                k,
                nctors,
            ],
            &[rule_chain],
        );
        self.publish_family_member(id, ind, 0, c(0), &root, ii);
        self.publish_family_member(rec_id, rec, 2, c(0), &root, ri);
        self.give(Bus::FamilyContext, context);
        self.give(Bus::BlockDone, [block, first, last]);
    }

    fn family_rec_shape(&mut self, rec_ty: E, params_bound: E, large: E) {
        let (params, indices, full_indices, minors) = (
            self.n("params"),
            self.n("indices"),
            self.n("full_indices"),
            self.n("minors"),
        );
        let (major_type, major, motive, motive_ty, prefix) = (
            self.n("major_type"),
            self.n("major"),
            self.n("motive"),
            self.n("motive_ty"),
            self.n("prefix"),
        );
        let md = self.ex(motive.clone(), FVAR, &[]).fields;
        self.eq(md[1].clone(), motive_ty.clone());
        self.le(params_bound, md[0].clone());
        self.need(Bus::LocalsAfter, [minors.clone(), md[0].clone() + c(1)]);
        let [_, _, _, _, _, prefix_bound] = self.ea(prefix.clone());
        let ad = self.ex(major.clone(), FVAR, &[]).fields;
        self.eq(ad[1].clone(), major_type.clone());
        self.le(prefix_bound.clone(), ad[0].clone());
        let [_, _, _, _, _, bound] = self.ea(full_indices.clone());
        self.le(bound, ad[0].clone());
        self.need(Bus::LocalsAfter, [indices.clone(), prefix_bound]);
        self.need(
            Bus::Apps,
            [self.n("ind_const"), full_indices, major_type.clone()],
        );

        let [elim, ..] = self.ex(self.n("motive_sort"), SORT, &[]).fields;
        let level = level(&mut self.s, &self.g, elim);
        self.eq(level.kind, c(ZERO) + large.scale(PARAM - ZERO));
        self.eq(level.fields[0].clone(), c(0));
        self.ex(
            self.n("motive_tail"),
            PI,
            &[major_type, self.n("motive_sort")],
        );
        self.need(
            Bus::ClosePi,
            [self.n("motive_tail"), indices.clone(), motive_ty],
        );

        self.need(
            Bus::Apps,
            [motive.clone(), indices.clone(), self.n("at_major")],
        );
        self.ex(
            self.n("conclusion"),
            APP,
            &[self.n("at_major"), major.clone()],
        );
        let (major_array, major_args) = (self.n("major_array"), self.n("major_args"));
        let [snoc, _, entry, len, _, _] = self.ea(major_array.clone());
        self.eq(snoc, c(1));
        self.eq(entry, major);
        self.eq(len, c(1));
        self.need(Bus::Concat, [indices, major_array, major_args.clone()]);
        self.need(
            Bus::ClosePi,
            [self.n("conclusion"), major_args, self.n("rec_body")],
        );
        let motive_prefix = self.n("prefix_with_motive");
        self.array(false, motive_prefix.clone(), params, motive);
        self.need(Bus::Concat, [motive_prefix, minors, prefix.clone()]);
        self.need(Bus::ClosePi, [self.n("rec_body"), prefix.clone(), rec_ty]);
        self.need(
            Bus::Apps,
            [self.n("rec_const"), prefix, self.n("rec_applied")],
        );
    }

    pub(super) fn family_constructor(&mut self) {
        let (id, ctor_id, rec_id, j) = (self.n("c"), self.n("k"), self.n("r"), self.n("j"));
        let ind = slot(&mut self.s, &self.g, id.clone());
        let ctor = slot(&mut self.s, &self.g, ctor_id.clone());
        let rec = slot(&mut self.s, &self.g, rec_id);
        self.eq(ctor.kind.clone(), c(CTOR));
        self.eq(ctor.u.clone(), ind.u.clone());
        let root = self.s.digest("root");
        let nidx = self.n("nidx");
        let context = self.family_context(nidx.clone(), root.clone());
        self.need(Bus::FamilyContext, context.clone());
        for (xs, entry) in [
            ("ctors", "ctor_entry"),
            ("minors", "minor"),
            ("rhses", "rhs"),
        ] {
            self.need(Bus::Get, [self.n(xs), j.clone(), self.n(entry)]);
        }
        let [_, levels, _] = self
            .ex(self.n("ctor_entry"), CONST, std::slice::from_ref(&ctor_id))
            .fields;
        let [_, _, _, len, _] = self.la(levels);
        self.eq(len, c(0));
        self.need(
            Bus::CtorName,
            [id, j.clone(), ctor_id.clone()]
                .into_iter()
                .chain(ctor.name.clone()),
        );
        for other in [&ind.name, &rec.name] {
            let duplicate = self.s.digest_equal(&self.g, other, &ctor.name);
            self.eq(duplicate, c(0));
        }

        self.check_formed_type(ctor.ty.clone());
        let (shifted, k_shifted) = (self.n("shifted"), self.n("k_shifted"));
        self.need(
            Bus::LInst,
            [ctor.ty.clone(), shifted.clone(), k_shifted.clone()],
        );
        self.ex(
            self.n("ctor_const"),
            CONST,
            &[ctor_id.clone(), shifted.clone()],
        );

        let (block, params, fields, full_fields) = (
            self.n("block"),
            self.n("params"),
            self.n("fields"),
            self.n("full_fields"),
        );
        let [_, _, _, nparams, ..] = self.ea(params.clone());
        let [_, _, _, nfields, _, field_bound] = self.ea(fields.clone());
        let (result, l) = (self.n("result"), self.n("l"));
        self.need(
            Bus::Concat,
            [params.clone(), fields.clone(), full_fields.clone()],
        );
        self.need(Bus::LocalsAfter, [full_fields.clone(), c(0)]);
        self.need(Bus::ClosePi, [result.clone(), full_fields, k_shifted]);
        self.need(
            Bus::IndApp,
            [
                result,
                block.clone(),
                c(0),
                shifted,
                params.clone(),
                nidx.clone(),
            ],
        );
        let erasable = self.n("erasable");
        self.premise(
            2,
            Bus::FamilyFields,
            [block, fields, self.n("result_indices"), l, erasable.clone()],
        );

        self.family_minor(nidx, field_bound);

        let prior = ["prev-recursive", "prev-erasable", "prev-nullary"]
            .map(|key| self.s.flag(&self.g, key));
        let [spec_prev, rule_prev] = ["spec-chain", "rule-chain"].map(|key| self.s.digest(key));
        self.need(
            Bus::FamilyChain,
            Self::family_chain(
                &context,
                j.clone(),
                prior.clone(),
                spec_prev.clone(),
                rule_prev.clone(),
            ),
        );
        let ctor_ty = self.relative_type(ctor.ty.clone(), "ctor-block");
        let spec_next = self.s.compress(&self.g, spec_prev, ctor.name.clone());
        let spec_next = self.s.compress(&self.g, spec_next, ctor_ty);
        let address = self.s.tagged(
            &self.g,
            tag::ADDR_MEMBER,
            &[c(1), c(0), j.clone()],
            std::slice::from_ref(&root),
        );
        let rhs = self.s.record(Bus::ExprHash, self.n("rhs"), &self.g);
        let rule = self.s.tagged(
            &self.g,
            tag::REC_RULE,
            std::slice::from_ref(&nfields),
            &[address, rhs],
        );
        let rule_next = self.s.compress(&self.g, rule_prev, rule);
        let [_, _, _, nhyps, ..] = self.ea(self.n("hyps"));
        let is_rec = c(1) - self.s.is_zero(&self.g, nhyps);
        let nullary = self.s.is_zero(&self.g, nfields.clone());
        let [rec_prev, erase_prev, nullary_prev] = prior;
        let flags = [
            self.bit_or(rec_prev, is_rec),
            self.s.and(erase_prev, erasable),
            self.s.and(nullary_prev, nullary),
        ];
        self.give(
            Bus::FamilyChain,
            Self::family_chain(&context, j.clone() + c(1), flags, spec_next, rule_next),
        );

        let kh = self.s.record(Bus::ExprHash, ctor.ty.clone(), &self.g);
        let info = self.s.tagged(
            &self.g,
            tag::INFO_CTOR,
            &[ctor.u.clone(), nparams, nfields],
            &[kh],
        );
        self.publish_family_member(ctor_id, ctor, 1, j, &root, info);
    }

    fn family_minor(&mut self, nidx: E, field_bound: E) {
        let (params, fields, full_fields, result_indices, full_result_indices) = (
            self.n("params"),
            self.n("fields"),
            self.n("full_fields"),
            self.n("result_indices"),
            self.n("full_result_indices"),
        );
        let (motive, minor, minor_ty, prefix) = (
            self.n("motive"),
            self.n("minor"),
            self.n("minor_ty"),
            self.n("prefix"),
        );
        self.ex(minor.clone(), FVAR, &[]);
        let node = expression(&mut self.s, &self.g, minor.clone());
        self.eq(node.fields[1].clone(), minor_ty.clone());
        let [_, _, _, _, _, prefix_bound] = self.ea(prefix.clone());
        self.need(Bus::LocalsAfter, [fields.clone(), prefix_bound.clone()]);

        self.need(
            Bus::Concat,
            [params, result_indices.clone(), full_result_indices.clone()],
        );
        self.need(
            Bus::Apps,
            [self.n("ind_const"), full_result_indices, self.n("result")],
        );
        self.need(
            Bus::Apps,
            [self.n("ctor_const"), full_fields, self.n("constructor")],
        );
        self.need(Bus::Apps, [motive, result_indices, self.n("at_result")]);
        self.ex(
            self.n("minor_result"),
            APP,
            &[self.n("at_result"), self.n("constructor")],
        );
        self.need(
            Bus::Concat,
            [fields.clone(), self.n("hyps"), self.n("minor_binders")],
        );
        self.need(
            Bus::ClosePi,
            [self.n("minor_result"), self.n("minor_binders"), minor_ty],
        );

        let min = self.s.maximum(&self.g, field_bound, prefix_bound);
        let (hyps, calls) = (self.n("hyps"), self.n("calls"));
        self.need(Bus::LocalsAfter, [hyps.clone(), min.clone()]);
        self.need(
            Bus::FamilyHyps,
            [
                self.n("block"),
                self.n("params"),
                self.n("ind_const"),
                self.n("motive"),
                self.n("rec_applied"),
                nidx,
                min,
                fields.clone(),
                hyps,
                calls.clone(),
            ],
        );
        self.need(Bus::Concat, [prefix, fields.clone(), self.n("rhs_binders")]);
        self.need(Bus::Apps, [minor, fields, self.n("rhs_body")]);
        self.need(Bus::Apps, [self.n("rhs_body"), calls, self.n("rhs_tail")]);
        self.need(
            Bus::CloseLam,
            [self.n("rhs_tail"), self.n("rhs_binders"), self.n("rhs")],
        );
    }

    pub(super) fn family_hyps(&mut self, form: &str) {
        let (fields, hyps, calls) = (self.n("fields"), self.n("hyps"), self.n("calls"));
        let key = [
            "block",
            "params",
            "ind_const",
            "motive",
            "rec_applied",
            "nidx",
            "min_depth",
        ]
        .map(|field| self.n(field));
        if form == "hyps-nil" {
            for a in [fields.clone(), hyps.clone(), calls.clone()] {
                let [snoc, ..] = self.ea(a);
                self.eq(snoc, c(0));
            }
        } else {
            let (previous, x) = (self.n("previous_fields"), self.n("x"));
            self.array(false, fields.clone(), previous.clone(), x.clone());
            let [_, ty, _] = self.ex(x, FVAR, &[]).fields;
            let (prev_hyps, prev_calls) = if form == "hyps-plain" {
                self.need(Bus::Occurs, [ty, self.n("block"), c(0)]);
                (hyps.clone(), calls.clone())
            } else {
                let (h, call) = (self.n("h"), self.n("recur_call"));
                let (prev_hyps, prev_calls) = (self.n("previous_hyps"), self.n("previous_calls"));
                self.array(false, hyps.clone(), prev_hyps.clone(), h.clone());
                self.array(false, calls.clone(), prev_calls.clone(), call);
                self.check_family_hyp(ty);
                (prev_hyps, prev_calls)
            };
            self.need(
                Bus::FamilyHyps,
                key.clone()
                    .into_iter()
                    .chain([previous, prev_hyps, prev_calls]),
            );
        }
        self.give(
            Bus::FamilyHyps,
            key.into_iter().chain([fields, hyps, calls]),
        );
    }

    fn check_family_hyp(&mut self, ty: E) {
        self.eq(ty.clone(), self.n("domain"));
        let (terminal, args) = (self.n("terminal"), self.n("args"));
        self.need(Bus::LocalsAfter, [args.clone(), self.n("min_depth")]);
        self.need(Bus::ClosePi, [terminal.clone(), args.clone(), ty]);
        let [zero, ..] = self.ex(self.n("erase_sort"), SORT, &[]).fields;
        self.lev(zero, ZERO, &[]);
        self.need(
            Bus::ClosePi,
            [self.n("erase_sort"), args.clone(), self.n("erased")],
        );
        self.need(Bus::Occurs, [self.n("erased"), self.n("block"), c(0)]);

        let (ind, params, indices) = (
            self.n("ind_const"),
            self.n("params"),
            self.n("recursive_indices"),
        );
        let [_, levels, _] = self.ex(ind.clone(), CONST, &[]).fields;
        let full = self.n("full_recursive_indices");
        self.need(Bus::Concat, [params.clone(), indices.clone(), full.clone()]);
        self.need(Bus::Apps, [ind, full, terminal.clone()]);
        self.need(
            Bus::IndApp,
            [
                terminal,
                self.n("block"),
                c(0),
                levels,
                params,
                self.n("nidx"),
            ],
        );

        let argument = self.n("argument");
        self.need(Bus::Apps, [self.n("x"), args.clone(), argument.clone()]);
        let (hyp_body, call_body) = (self.n("hyp_body"), self.n("call_body"));
        self.need(
            Bus::Apps,
            [self.n("motive"), indices.clone(), self.n("motive_at_ix")],
        );
        self.ex(
            hyp_body.clone(),
            APP,
            &[self.n("motive_at_ix"), argument.clone()],
        );
        let [_, carried, _] = self.ex(self.n("h"), FVAR, &[]).fields;
        self.eq(carried, self.n("hyp_ty"));
        self.need(Bus::ClosePi, [hyp_body, args.clone(), self.n("hyp_ty")]);

        self.need(
            Bus::Apps,
            [self.n("rec_applied"), indices, self.n("rec_at_ix")],
        );
        self.ex(call_body.clone(), APP, &[self.n("rec_at_ix"), argument]);
        self.need(Bus::CloseLam, [call_body, args, self.n("recur_call")]);
    }
}
