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

    pub(super) fn family_admission(&mut self) {
        let (id, ctor_id, rec_id) = (self.n("c"), self.n("k"), self.n("r"));
        let ind = slot(&mut self.s, &self.g, id.clone());
        let ctor = slot(&mut self.s, &self.g, ctor_id.clone());
        let rec = slot(&mut self.s, &self.g, rec_id.clone());
        self.eq(ind.kind.clone(), c(IND));
        self.eq(ctor.kind.clone(), c(CTOR));
        self.eq(rec.kind.clone(), c(REC));
        self.eq(ctor.u.clone(), ind.u.clone());
        let large = self.s.flag(&self.g, "large");
        self.eq(rec.u.clone(), ind.u.clone() + large.clone());

        let (block, first) = (self.n("block"), self.n("first"));
        let last = self.rank.clone();
        self.need(
            Bus::AdmissionSpan,
            [c(1), block.clone(), first.clone(), last.clone()],
        );
        self.need(
            Bus::FamilyType,
            [block.clone(), id.clone(), last.clone(), first.clone()],
        );
        self.check_formed_type(ctor.ty.clone());

        let shifted = self.n("shifted");
        let [_, _, _, u, _] = self.la(shifted.clone());
        self.eq(u, ind.u.clone());
        self.need(Bus::LevelParams, [shifted.clone(), large.clone()]);
        let (t_shifted, k_shifted) = (self.n("t_shifted"), self.n("k_shifted"));
        self.need(
            Bus::LInst,
            [ind.ty.clone(), shifted.clone(), t_shifted.clone()],
        );
        self.need(
            Bus::LInst,
            [ctor.ty.clone(), shifted.clone(), k_shifted.clone()],
        );
        self.ex(self.n("ind_const"), CONST, &[id.clone(), shifted.clone()]);
        self.ex(
            self.n("ctor_const"),
            CONST,
            &[ctor_id.clone(), shifted.clone()],
        );

        let (params, indices, full_indices, fields, full_fields) = (
            self.n("params"),
            self.n("indices"),
            self.n("full_indices"),
            self.n("fields"),
            self.n("full_fields"),
        );
        let [_, _, _, nparams, _, params_bound] = self.ea(params.clone());
        let [_, _, _, nindices, ..] = self.ea(indices.clone());
        let [_, _, _, nfields, ..] = self.ea(fields.clone());
        let (result, result_sort, l) = (self.n("result"), self.n("result_sort"), self.n("l"));
        self.ex(result_sort.clone(), SORT, std::slice::from_ref(&l));
        self.need(
            Bus::Concat,
            [params.clone(), indices.clone(), full_indices.clone()],
        );
        self.need(
            Bus::Concat,
            [params.clone(), fields.clone(), full_fields.clone()],
        );
        self.need(Bus::LocalsAfter, [full_indices.clone(), c(0)]);
        self.need(Bus::LocalsAfter, [full_fields.clone(), c(0)]);
        self.need(Bus::ClosePi, [result_sort, full_indices, t_shifted]);
        self.need(Bus::ClosePi, [result.clone(), full_fields, k_shifted]);
        self.need(
            Bus::IndApp,
            [
                result.clone(),
                block.clone(),
                c(0),
                shifted,
                params.clone(),
                nindices.clone(),
            ],
        );

        let result_level = level(&mut self.s, &self.g, l.clone());
        let erasable = self.n("erasable");
        self.premise(
            2,
            Bus::FamilyFields,
            [
                block.clone(),
                fields,
                self.n("result_indices"),
                l,
                erasable.clone(),
            ],
        );
        let expected_mode = self.bit_or(result_level.positive, erasable);
        self.eq(large.clone(), expected_mode);
        let k = self.n("has_k");
        let nullary = self.s.is_zero(&self.g, nfields.clone());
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
        for names in [(&ind.name, &ctor.name), (&rec.name, &ctor.name)] {
            let duplicate = self.s.digest_equal(&self.g, names.0, names.1);
            self.eq(duplicate, c(0));
        }

        let spec_digests = [
            (ind.ty.clone(), "ind-block"),
            (ctor.ty.clone(), "ctor-block"),
        ]
        .map(|(ty, key)| {
            let d = self.s.digest(key);
            self.need(
                Bus::BlockHash,
                [block.clone(), ty].into_iter().chain(d.clone()),
            );
            d
        });
        let spec = self.s.tagged(
            &self.g,
            tag::IND_SPEC,
            &[c(1)],
            &[
                ind.name.clone(),
                spec_digests[0].clone(),
                ctor.name.clone(),
                spec_digests[1].clone(),
            ],
        );
        let root = self.s.tagged(
            &self.g,
            tag::ADDR_BLOCK,
            &[ind.u.clone(), nparams.clone(), c(1)],
            &[spec],
        );
        let ctor_address = self.s.tagged(
            &self.g,
            tag::ADDR_MEMBER,
            &[c(1), c(0), c(0)],
            std::slice::from_ref(&root),
        );
        let rhs = self.s.record(Bus::ExprHash, self.n("rhs"), &self.g);
        let rule = self.s.tagged(
            &self.g,
            tag::REC_RULE,
            std::slice::from_ref(&nfields),
            &[ctor_address, rhs],
        );
        let ih = self.s.record(Bus::ExprHash, ind.ty.clone(), &self.g);
        let kh = self.s.record(Bus::ExprHash, ctor.ty.clone(), &self.g);
        let rh = self.s.record(Bus::ExprHash, rec.ty.clone(), &self.g);
        let [_, _, _, nhyps, ..] = self.ea(self.n("hyps"));
        let is_rec = c(1) - self.s.is_zero(&self.g, nhyps);
        let ii = self.s.tagged(
            &self.g,
            tag::INFO_IND,
            &[
                ind.u.clone(),
                nparams.clone(),
                nindices.clone(),
                c(1),
                is_rec,
            ],
            &[ih],
        );
        let ki = self.s.tagged(
            &self.g,
            tag::INFO_CTOR,
            &[ctor.u.clone(), nparams.clone(), nfields],
            &[kh],
        );
        let ri = self.s.tagged(
            &self.g,
            tag::INFO_REC,
            &[rec.u.clone(), nparams, nindices, c(1), c(1), k, c(1)],
            &[rh, rule],
        );
        for (id, member, role, info) in [
            (id, ind, 0, ii),
            (ctor_id, ctor, 1, ki),
            (rec_id, rec, 2, ri),
        ] {
            let ty = expression(&mut self.s, &self.g, member.ty.clone());
            self.eq(ty.ax, member.ax.clone());
            self.publish_inductive_member(id, member, role, c(0), &root, info);
        }
        self.give(Bus::BlockDone, [block, first, last]);
    }

    fn family_rec_shape(&mut self, rec_ty: E, params_bound: E, large: E) {
        let (
            params,
            indices,
            full_indices,
            fields,
            full_fields,
            result_indices,
            full_result_indices,
        ) = (
            self.n("params"),
            self.n("indices"),
            self.n("full_indices"),
            self.n("fields"),
            self.n("full_fields"),
            self.n("result_indices"),
            self.n("full_result_indices"),
        );
        let (major_type, major, motive, minor) = (
            self.n("major_type"),
            self.n("major"),
            self.n("motive"),
            self.n("minor"),
        );
        let (motive_ty, minor_ty) = (self.n("motive_ty"), self.n("minor_ty"));
        let md = self.ex(motive.clone(), FVAR, &[]).fields;
        self.eq(md[1].clone(), motive_ty.clone());
        let kd = self.ex(minor.clone(), FVAR, &[]).fields;
        self.eq(kd[1].clone(), minor_ty.clone());
        self.le(params_bound, md[0].clone());
        self.lt(md[0].clone(), kd[0].clone());
        let ad = self.ex(major.clone(), FVAR, &[]).fields;
        self.eq(ad[1].clone(), major_type.clone());
        self.lt(kd[0].clone(), ad[0].clone());
        let [_, _, _, _, _, bound] = self.ea(full_indices.clone());
        self.le(bound, ad[0].clone());
        for xs in [fields.clone(), indices.clone()] {
            self.need(Bus::LocalsAfter, [xs, kd[0].clone() + c(1)]);
        }

        self.need(
            Bus::Apps,
            [self.n("ind_const"), full_indices, major_type.clone()],
        );
        self.need(
            Bus::Concat,
            [
                params.clone(),
                result_indices.clone(),
                full_result_indices.clone(),
            ],
        );
        self.need(
            Bus::Apps,
            [self.n("ind_const"), full_result_indices, self.n("result")],
        );
        self.need(
            Bus::Apps,
            [self.n("ctor_const"), full_fields, self.n("constructor")],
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
            [motive.clone(), result_indices, self.n("at_result")],
        );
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
        let (motive_prefix, prefix) = (self.n("prefix_with_motive"), self.n("prefix"));
        self.array(false, motive_prefix.clone(), params, motive);
        self.array(false, prefix.clone(), motive_prefix, minor.clone());
        self.need(Bus::ClosePi, [self.n("rec_body"), prefix.clone(), rec_ty]);
        self.need(
            Bus::Apps,
            [self.n("rec_const"), prefix.clone(), self.n("rec_applied")],
        );
        let [_, _, _, nidx, ..] = self.ea(self.n("indices"));
        let [_, _, _, _, _, field_bound] = self.ea(fields.clone());
        let min = self.s.maximum(&self.g, field_bound, kd[0].clone() + c(1));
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
