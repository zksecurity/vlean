use super::*;

#[derive(Clone, Copy, PartialEq, Eq)]
enum ConstructorForm {
    Nullary,
    Recursive,
    Field,
}

impl Rule<'_> {
    pub(super) fn empty_admission(&mut self) {
        let (id, rec_id) = (self.n("c"), self.n("r"));
        self.direct_span(c(0), &id, &rec_id);
        let (ind, rec, major, result) = self.inductive_header(&id, &rec_id, c(1));
        self.check_recursor_type(rec.ty.clone(), 0);
        self.recursor_result(result, major, c(0));

        let ty = self.s.record(Bus::ExprHash, ind.ty.clone(), &self.g);
        let spec = self.s.tagged(
            &self.g,
            tag::IND_SPEC,
            &[c(0)],
            &[ind.name.clone(), ty.clone()],
        );
        let rec_ty = self.s.record(Bus::ExprHash, rec.ty.clone(), &self.g);
        let rec_info = self.s.tagged(
            &self.g,
            tag::INFO_REC,
            &[rec.u.clone(), c(0), c(0), c(1), c(0), c(0), c(0)],
            &[rec.name.clone(), rec_ty],
        );
        self.interface_fields(
            rec_id.clone(),
            [c(2), c(0), c(0)],
            &[rec.u.clone(), c(0), c(0), c(1), c(0), c(0), c(0)],
            c(0),
        );
        self.publish_inductive(
            (id, ind, ty),
            (rec_id, rec, rec_info),
            spec,
            c(0),
            c(0),
            c(0),
        );
    }

    fn direct_span(&mut self, owner: E, id: &E, rec: &E) {
        let first = self.n("first");
        self.need(
            Bus::AdmissionSpan,
            [c(1), owner.clone(), first.clone(), self.rank.clone()],
        );
        self.stage_slot(owner.clone(), id.clone(), first.clone());
        self.stage_slot(owner, rec.clone(), first);
    }

    pub(super) fn binder_tail(&mut self, tag: u32, bus: Bus, step: bool) {
        let ty = self.n("t");
        let tail = if step {
            let [count, body, tail] = ["n", "body", "tail"].map(|key| self.n(key));
            self.lt(c(0), count.clone());
            let [_, inner, _] = self.ex(ty.clone(), tag, &[]).fields;
            self.eq(inner, body.clone());
            self.need(bus, [body, count.clone() - c(1), tail.clone()]);
            [count, tail]
        } else {
            [c(0), ty.clone()]
        };
        self.give(bus, std::iter::once(ty).chain(tail));
    }

    pub(super) fn array_reverse(&mut self, step: bool) {
        let xs = self.n("xs");
        let out = if step {
            let [p, x, prev, result] = ["p", "x", "prev", "out"].map(|key| self.n(key));
            self.array(false, xs.clone(), p.clone(), x.clone());
            let one = self.singleton(x);
            self.need(Bus::ArrayReverse, [p, prev.clone()]);
            self.need(Bus::Concat, [one, prev, result.clone()]);
            result
        } else {
            let [snoc, ..] = self.ea(xs.clone());
            self.eq(snoc, c(0));
            xs.clone()
        };
        self.give(Bus::ArrayReverse, [xs, out]);
    }

    pub(super) fn stage_slot(&mut self, block: E, id: E, first: E) {
        self.give(Bus::NestedStageSlot, [block, id, first, self.rank.clone()]);
    }

    /// `nested-stage`: a member staged by its admission has its type below the seal.
    pub(super) fn nested_stage(&mut self) {
        let [block, id, first, last] = ["block", "c", "first", "last"].map(|key| self.n(key));
        let member = slot(&mut self.s, &self.g, id.clone());
        self.eq(member.rank, last.clone());
        self.lt(first.clone(), self.rank.clone());
        self.lt(self.rank.clone(), last.clone());
        self.need(Bus::NestedStageSlot, [block, id.clone(), first, last]);
        self.conclusion(Bus::ConstType, [id, member.u, member.ty]);
    }

    pub(super) fn check_recursor_type(&mut self, ty: E, index: usize) {
        let sort = self.n("rec_S");
        self.ex(sort.clone(), SORT, &[]);
        self.premise(index, Bus::Check, [ty, sort]);
    }

    pub(super) fn recursor_check(&mut self, direct: bool) {
        if direct {
            let [rec, entry, rhs, rhs_open, major] =
                ["rec", "entry", "rhs", "rhs_open", "major"].map(|key| self.n(key));
            let [prefix, fields, binders, indices] =
                ["prefix", "fields", "binders", "indices"].map(|key| self.n(key));
            let [count, nfields] = ["count", "nfields"].map(|key| self.n(key));
            let [_, _, _, nprefix, ..] = self.ea(prefix.clone());
            let [_, _, _, n, ..] = self.ea(fields.clone());
            let [snoc, ..] = self.ea(indices.clone());
            self.eq(snoc, c(0));
            self.eq(nprefix, count.clone() + c(1));
            self.eq(n, nfields.clone());
            self.need(
                Bus::Concat,
                [prefix.clone(), fields.clone(), binders.clone()],
            );
            self.need(Bus::LocalsAfter, [binders.clone(), c(0)]);
            self.need(Bus::CloseLam, [rhs_open, binders.clone(), rhs.clone()]);
            self.need(Bus::Apps, [entry.clone(), fields, major.clone()]);
            self.need(
                Bus::RecursorRuleCheck,
                [
                    rec.clone(),
                    prefix,
                    indices,
                    major,
                    binders,
                    rhs.clone(),
                    self.rank.clone(),
                ],
            );
            self.give(
                Bus::DirectRuleCheck,
                [rec, entry, rhs, count, nfields, self.rank.clone()],
            );
            return;
        }

        let [rec, rec_applied, major, at_indices, lhs, rhs, shifted, tail, reduct, expected, actual] =
            [
                "rec",
                "rec_applied",
                "major",
                "at_indices",
                "lhs",
                "rhs",
                "rhs_shifted",
                "rhs_tail",
                "reduct",
                "expected",
                "actual",
            ]
            .map(|key| self.n(key));
        let [prefix, indices, binders, reversed] =
            ["prefix", "indices", "binders", "reversed"].map(|key| self.n(key));
        let [_, levels, _] = self.ex(rec.clone(), CONST, &[]).fields;
        self.need(
            Bus::Apps,
            [rec.clone(), prefix.clone(), rec_applied.clone()],
        );
        self.need(
            Bus::Apps,
            [rec_applied, indices.clone(), at_indices.clone()],
        );
        self.ex(lhs.clone(), APP, &[at_indices, major.clone()]);
        let [_, _, _, n, ..] = self.ea(binders.clone());
        self.need(Bus::LInstS, [rhs.clone(), levels, shifted.clone()]);
        self.need(Bus::LamTail, [shifted, n, tail.clone()]);
        self.need(Bus::ArrayReverse, [binders.clone(), reversed.clone()]);
        self.need(Bus::Inst, [tail, reversed, c(0), reduct.clone()]);
        self.premise(0, Bus::Infer, [lhs, expected.clone()]);
        self.premise(1, Bus::Infer, [reduct, actual.clone()]);
        self.defeq_optional(2, actual, expected, c(0));
        self.give(
            Bus::RecursorRuleCheck,
            [rec, prefix, indices, major, binders, rhs, self.rank.clone()],
        );
    }

    // Checks the declarations and the first (motive) binder.
    fn inductive_header(&mut self, id: &E, rec_id: &E, large: E) -> (Slot, Slot, E, E) {
        let ind = slot(&mut self.s, &self.g, id.clone());
        let rec = slot(&mut self.s, &self.g, rec_id.clone());
        self.need(Bus::SlotPrivate, [id.clone(), c(0)]);
        self.need(Bus::SlotPrivate, [rec_id.clone(), c(0)]);
        self.eq(ind.kind.clone(), c(IND));
        self.eq(rec.kind.clone(), c(REC));
        self.eq(rec.u.clone(), ind.u.clone() + large.clone());
        self.ex(ind.ty.clone(), SORT, &[]);

        let [motive, result, _] = self.ex(rec.ty.clone(), PI, &[]).fields;
        let [major, sort, _] = self.ex(motive, PI, &[]).fields;
        self.inductive_const(major.clone(), id, ind.u.clone(), large.clone());
        let [universe, ..] = self.ex(sort, SORT, &[]).fields;
        let motive_level = level(&mut self.s, &self.g, universe);
        self.eq(motive_level.kind, c(ZERO) + large.scale(PARAM - ZERO));
        self.eq(motive_level.fields[0].clone(), c(0));
        let rec_name = self.s.tagged(
            &self.g,
            tag::NAME_STR,
            &[c(3), c('r' as u32), c('e' as u32), c('c' as u32)],
            std::slice::from_ref(&ind.name),
        );
        self.s.digest_eq(&self.g, &rec.name, &rec_name);
        (ind, rec, major, result)
    }

    fn inductive_const(&mut self, expr: E, id: &E, u: E, start: E) -> E {
        let levels = self.ex(expr, CONST, std::slice::from_ref(id)).fields[1].clone();
        let [_, _, _, len, _] = self.la(levels.clone());
        self.eq(len, u);
        self.need(Bus::LevelParams, [levels.clone(), start]);
        levels
    }

    fn recursor_result(&mut self, expr: E, ind_const: E, minors: E) {
        let [_, app, _] = self.ex(expr, PI, &[ind_const]).fields;
        self.motive_application(app, minors + c(1), c(0));
    }

    fn motive_application(&mut self, expr: E, motive: E, argument: E) {
        let [m, x, _] = self.ex(expr, APP, &[]).fields;
        self.ex(m, BVAR, &[motive]);
        self.ex(x, BVAR, &[argument]);
    }

    fn publish_inductive(
        &mut self,
        (id, ind, ty): (E, Slot, D),
        (rec_id, rec, rec_info): (E, Slot, D),
        spec: D,
        minors: E,
        recursive: E,
        k: E,
    ) -> D {
        let block = self.s.tagged(
            &self.g,
            tag::ADDR_BLOCK,
            &[ind.u.clone(), c(0), c(1)],
            &[spec],
        );
        let ind_fields = [ind.u.clone(), c(0), c(0), minors.clone(), recursive.clone()];
        let ind_info = self
            .s
            .tagged(&self.g, tag::INFO_IND, &ind_fields, &[ind.name.clone(), ty]);
        self.interface_admission(self.g.clone());
        self.interface_fields(id.clone(), [c(0), c(0), c(0)], &ind_fields, c(0));
        self.conclusion(
            Bus::IndData,
            [id.clone(), c(0), c(0), minors.clone(), recursive],
        );
        self.conclusion(Bus::RecData, [rec_id.clone(), minors + c(1), c(0)]);
        let has_k = self.s.and(self.g.clone(), k);
        self.s
            .provide(Bus::RecK, [rec_id.clone(), c(0), self.rank.clone()], has_k);
        self.publish_inductive_member(id, ind, (0, c(0), c(0)), &block, (ind_info, c(0)));
        self.publish_inductive_member(rec_id, rec, (2, c(0), c(0)), &block, (rec_info, c(0)));
        block
    }

    pub(super) fn ctor_field(&mut self) {
        let (id, ctor, domain) = (self.n("c"), self.n("k"), self.n("A"));
        let ind = slot(&mut self.s, &self.g, id.clone());
        self.eq(ind.kind, c(IND));
        let result = self.n("l_i");
        self.ex(ind.ty, SORT, std::slice::from_ref(&result));
        self.need(Bus::Pos, [result.clone()]);
        let term = expression(&mut self.s, &self.g, domain.clone());
        declaration_expr(&mut self.s, &self.g, &term, ind.u);
        let [_, _, a, b, d, e, f, h, i, j] = self.s.record(Bus::AxiomSet, term.ax, &self.g);
        self.s.digest_eq(
            &self.g,
            &[a, b, d, e, f, h, i, j],
            &crate::axiom::empty().map(E::constant),
        );

        let self_ty = self.n("self");
        self.ex(self_ty.clone(), CONST, std::slice::from_ref(&id));
        let block = self.n("block");
        let [snoc, _, entry, len, ..] = self.ea(block.clone());
        self.eq(snoc, c(1));
        self.eq(entry, self_ty);
        self.eq(len, c(1));
        self.need(Bus::Occurs, [domain.clone(), block, c(0)]);

        let (inferred, sort, level) = (self.n("S"), self.n("sort_a"), self.n("l_a"));
        self.ex(sort.clone(), SORT, std::slice::from_ref(&level));
        self.premise(0, Bus::Check, [domain.clone(), inferred.clone()]);
        self.optional(1, Bus::Red, inferred, sort);
        self.premise(2, Bus::Leq, [level, c(0), result, c(0)]);
        self.need(Bus::Annotation, [domain.clone(), domain.clone()]);
        self.conclusion(Bus::CtorField, [id, ctor, domain]);
    }

    pub(super) fn interface_admission(&mut self, active: E) {
        self.s
            .provide_once(Bus::InterfaceAdmission, [self.rank.clone()], active);
    }

    pub(super) fn interface_fields(
        &mut self,
        id: E,
        coordinates: [E; 3],
        fields: &[E],
        private: E,
    ) {
        let public = self.s.and(self.g.clone(), c(1) - private);
        self.s.provide_once(
            Bus::InterfaceFields,
            [self.rank.clone(), id]
                .into_iter()
                .chain(coordinates)
                .chain(fields.iter().cloned())
                .chain((fields.len()..7).map(|_| c(0))),
            public,
        );
    }

    pub(super) fn interface_rule(&mut self, fields: [E; 5], private: E) {
        let public = self.s.and(self.g.clone(), c(1) - private);
        self.s.provide_once(
            Bus::InterfaceRule,
            std::iter::once(self.rank.clone()).chain(fields),
            public,
        );
    }

    pub(super) fn publish_inductive_member(
        &mut self,
        id: E,
        slot: Slot,
        (role, member_index, ctor_index): (u32, E, E),
        block: &D,
        (info, axioms): (D, E),
    ) {
        self.eq(slot.rank, self.rank.clone());
        self.eq(slot.has_value, c(0));
        let (_, _, ax) = crate::axiom::set(&mut self.s, slot.ax, &self.g);
        let (_, _, expected) = crate::axiom::set(&mut self.s, axioms, &self.g);
        self.s.digest_eq(&self.g, &ax, &expected);
        let [private] = self.s.record(Bus::SlotPrivate, id.clone(), &self.g);
        let public = self.s.and(self.g.clone(), c(1) - private.clone());
        let coordinates = [c(role), member_index, ctor_index];
        self.s.provide(
            Bus::InterfaceCoordinate,
            [self.rank.clone(), id.clone()]
                .into_iter()
                .chain(coordinates.clone()),
            public.clone(),
        );
        let interfaces = self.s.digest("interfaces");
        self.s.lookup(
            Bus::InterfaceRoot,
            std::iter::once(self.rank.clone()).chain(interfaces.clone()),
            public.clone(),
        );
        let bound = crate::interface::bound_root(&mut self.s, &public, block.clone(), interfaces);
        let root: D = std::array::from_fn(|i| {
            bound[i].clone()
                + self
                    .s
                    .and(private.clone(), block[i].clone() - bound[i].clone())
        });
        let address = self
            .s
            .declaration_address(&self.g, tag::ADDR_MEMBER, &coordinates, &[root]);
        self.s.digest_eq(&self.g, &address, &slot.address);
        self.give(
            Bus::Address,
            std::iter::once(id.clone()).chain(address.clone()),
        );
        let core = self.s.tagged(&self.g, tag::CORE, &[], &[address, info, ax]);
        self.give(Bus::ExportCore, std::iter::once(id.clone()).chain(core));
        self.conclusion(Bus::Admitted, [id.clone()]);
        self.conclusion(Bus::ConstType, [id, slot.u, slot.ty]);
    }
}

impl Rule<'_> {
    pub(super) fn direct_admission(&mut self, prop: bool) {
        let (id, rec_id) = (self.n("c"), self.n("r"));
        let (ctors, rules) = (self.n("ctors"), self.n("rules"));
        self.direct_span(ctors.clone(), &id, &rec_id);
        let [_, _, _, n, _, _] = self.ea(ctors.clone());
        let [_, _, _, nrules, _, _] = self.ea(rules.clone());
        self.lt(c(0), n.clone());
        self.eq(n.clone(), nrules);
        let large = if prop {
            self.s.is_zero(&self.g, n.clone() - c(1))
        } else {
            c(1)
        };
        let (ind, rec, major, _) = self.inductive_header(&id, &rec_id, large.clone());
        self.check_recursor_type(rec.ty.clone(), 0);
        let [l, ..] = self.ex(ind.ty.clone(), SORT, &[]).fields;
        self.need(if prop { Bus::Zero } else { Bus::Pos }, [l]);
        let original = self.n("levels");
        let [_, _, _, len, _] = self.la(original.clone());
        self.eq(len, ind.u.clone());
        self.need(Bus::LevelParams, [original, c(0)]);
        self.inductive_const(self.n("rec"), &rec_id, rec.u.clone(), c(0));
        let result = self.s.input("result");
        self.recursor_result(result.clone(), major.clone(), n.clone());

        let recursive = self.s.flag(&self.g, "recursive");
        let k = if prop {
            self.s.and(large, c(1) - recursive.clone())
        } else {
            c(0)
        };
        let spec_chain = self.s.digest("spec-chain");
        let rule_chain = self.s.digest("rule-chain");
        self.need(
            Bus::DirectPrefix,
            self.direct_key(major.clone(), c(u32::from(prop)))
                .into_iter()
                .chain([k.clone(), ctors.clone(), rules, result, recursive.clone()])
                .chain(spec_chain.clone())
                .chain(rule_chain.clone()),
        );
        let ty = self.s.record(Bus::ExprHash, ind.ty.clone(), &self.g);
        self.interface_fields(
            rec_id.clone(),
            [c(2), c(0), c(0)],
            &[
                rec.u.clone(),
                c(0),
                c(0),
                c(1),
                n.clone(),
                k.clone(),
                n.clone(),
            ],
            c(0),
        );
        let block = self.publish_inductive(
            (id.clone(), ind, ty),
            (rec_id, rec, rule_chain),
            spec_chain,
            n,
            recursive,
            k,
        );
        self.give(
            Bus::DirectBlock,
            self.direct_key(major, c(u32::from(prop)))
                .into_iter()
                .chain([self.rank.clone(), self.n("first")])
                .chain(block),
        );
    }

    fn direct_key(&self, major: E, prop: E) -> [E; 7] {
        [
            self.n("c"),
            self.n("r"),
            self.n("ctors"),
            self.n("levels"),
            self.n("rec"),
            major,
            prop,
        ]
    }

    fn direct_start(&mut self) {
        let (p, p_rules) = (self.n("prefix"), self.n("prefix_rules"));
        for array in [p.clone(), p_rules.clone()] {
            let [snoc, ..] = self.ea(array);
            self.eq(snoc, c(0));
        }
        let (ind_id, rec_id) = (self.n("c"), self.n("r"));
        let ind = slot(&mut self.s, &self.g, ind_id);
        let rec = slot(&mut self.s, &self.g, rec_id);
        let [motive, cursor, _] = self.ex(rec.ty.clone(), PI, &[]).fields;
        let [major, ..] = self.ex(motive, PI, &[]).fields;
        let ty = self.s.record(Bus::ExprHash, ind.ty, &self.g);
        let [_, _, _, count, ..] = self.ea(self.n("ctors"));
        let k = self.s.input("hash-k");
        let specs = self.s.tagged(
            &self.g,
            tag::IND_SPEC,
            std::slice::from_ref(&count),
            &[ind.name, ty],
        );
        let rec_ty = self.s.record(Bus::ExprHash, rec.ty, &self.g);
        let rules = self.s.tagged(
            &self.g,
            tag::INFO_REC,
            &[rec.u, c(0), c(0), c(1), count.clone(), k.clone(), count],
            &[rec.name.clone(), rec_ty],
        );
        self.give(
            Bus::DirectPrefix,
            self.direct_key(major, self.n("prop"))
                .into_iter()
                .chain([k, p, p_rules, cursor, c(0)])
                .chain(specs)
                .chain(rules),
        );
    }

    fn direct_step(&mut self, form: ConstructorForm) {
        let unary = form != ConstructorForm::Nullary;
        let recursive = form == ConstructorForm::Recursive;
        let ind_id = self.n("c");
        let rec_id = self.n("r");
        let rec = slot(&mut self.s, &self.g, rec_id);
        let ind = slot(&mut self.s, &self.g, ind_id.clone());
        let ctor_id = self.n("ctor");
        let ctor = slot(&mut self.s, &self.g, ctor_id.clone());
        self.eq(ctor.kind.clone(), c(CTOR));
        self.eq(ctor.u.clone(), ind.u.clone());
        for other in [&ind.name, &rec.name] {
            let equal = self.s.digest_equal(&self.g, &ctor.name, other);
            self.eq(equal, c(0));
        }

        let major = self.n("major");
        let shifted = self
            .ex(major.clone(), CONST, std::slice::from_ref(&ind_id))
            .fields[1]
            .clone();
        let (entry, rhs) = (self.n("entry"), self.n("rhs"));
        self.ex(entry.clone(), CONST, &[ctor_id.clone(), shifted.clone()]);
        let (result, domain) = if unary {
            let [domain, body, _] = self.ex(ctor.ty.clone(), PI, &[]).fields;
            (body, domain)
        } else {
            (ctor.ty.clone(), c(0))
        };
        if recursive {
            self.eq(domain.clone(), result.clone());
        }
        self.ex(result, CONST, &[ind_id.clone(), self.n("levels")]);
        let field = if form == ConstructorForm::Field {
            let rank = self.premise(
                0,
                Bus::CtorField,
                [ind_id.clone(), ctor_id.clone(), domain.clone()],
            );
            self.lt(rank, self.n("first"));
            let field = self.n("field");
            self.need(Bus::LInst, [domain.clone(), shifted, field.clone()]);
            field
        } else {
            major.clone()
        };

        let p = self.n("prefix");
        let pr = self.n("prefix_rules");
        let next = self.n("next");
        let nr = self.n("next_rules");
        let j = self.array(false, next.clone(), p.clone(), entry.clone()) - c(1);
        let jr = self.array(false, nr.clone(), pr.clone(), rhs.clone()) - c(1);
        self.eq(j.clone(), jr);
        let all = self.n("ctors");
        self.need(Bus::Get, [all.clone(), j.clone(), entry.clone()]);
        let [_, _, _, n, _, _] = self.ea(all.clone());
        self.need(
            Bus::CtorName,
            [ind_id.clone(), j.clone(), ctor_id.clone()]
                .into_iter()
                .chain(ctor.name.clone()),
        );

        let cursor = self.n("cursor");
        let [minor, rest, _] = self.ex(cursor.clone(), PI, &[]).fields;
        let result = if unary {
            let [_, body, _] = self.ex(minor, PI, std::slice::from_ref(&field)).fields;
            if recursive {
                let [ih, result, _] = self.ex(body, PI, &[]).fields;
                self.motive_application(ih, j.clone() + c(1), c(0));
                result
            } else {
                body
            }
        } else {
            minor
        };
        let [motive, introduced, _] = self.ex(result, APP, &[]).fields;
        self.ex(
            motive,
            BVAR,
            &[j.clone() + c(u32::from(unary) + u32::from(recursive))],
        );
        if unary {
            let [_, argument, _] = self
                .ex(introduced, APP, std::slice::from_ref(&entry))
                .fields;
            self.ex(argument, BVAR, &[c(u32::from(recursive))]);
        } else {
            self.eq(introduced, entry.clone());
        }

        let body = self.n("body");
        self.need(
            Bus::LamPrefix,
            [rec.ty, rhs.clone(), n.clone() + c(1), body.clone()],
        );
        if unary {
            let [_, app, _] = self.ex(body, LAM, std::slice::from_ref(&field)).fields;
            let minor_applied = if recursive {
                let [minor_applied, call, _] = self.ex(app, APP, &[]).fields;
                self.need(Bus::BvarApp, [call, self.n("rec"), c(0), n.clone() + c(2)]);
                minor_applied
            } else {
                app
            };
            let [minor_head, x, _] = self.ex(minor_applied, APP, &[]).fields;
            self.ex(minor_head, BVAR, &[n.clone() - j.clone()]);
            self.ex(x, BVAR, &[c(0)]);
        } else {
            self.ex(body, BVAR, &[n.clone() - c(1) - j.clone()]);
        }

        let previous_recursive = self.s.flag(&self.g, "recursive");
        let spec_chain = self.s.digest("spec-chain");
        let rule_chain = self.s.digest("rule-chain");
        let prop = self.n("prop");
        if form == ConstructorForm::Field {
            self.eq(prop.clone(), c(0));
        }
        let key = self.direct_key(major, prop);
        let hash_k = self.s.input("hash-k");
        self.need(
            Bus::DirectPrefix,
            key.clone()
                .into_iter()
                .chain([hash_k.clone(), p, pr, cursor, previous_recursive.clone()])
                .chain(spec_chain.clone())
                .chain(rule_chain.clone()),
        );

        let levels = self.s.record(Bus::LevelsHash, self.n("levels"), &self.g);
        let self_hash = self.s.tagged(&self.g, tag::EXPR_SELF, &[c(0)], &[levels]);
        let relative = match form {
            ConstructorForm::Nullary => self_hash,
            ConstructorForm::Recursive => {
                self.s
                    .tagged(&self.g, tag::EXPR_PI, &[], &[self_hash.clone(), self_hash])
            }
            ConstructorForm::Field => {
                let domain = self.s.record(Bus::ExprHash, domain, &self.g);
                self.s
                    .tagged(&self.g, tag::EXPR_PI, &[], &[domain, self_hash])
            }
        };
        let spec_chain = self.s.compress(&self.g, spec_chain, ctor.name.clone());
        let spec_chain = self.s.compress(&self.g, spec_chain, relative);
        let block = self.s.digest("block");
        self.need(
            Bus::DirectBlock,
            key.clone()
                .into_iter()
                .chain([self.rank.clone(), self.n("first")])
                .chain(block.clone()),
        );
        let address = ctor.address.clone();
        let nfields = c(u32::from(unary));
        self.interface_rule(
            [
                self.n("r"),
                j.clone(),
                ctor_id.clone(),
                nfields.clone(),
                rhs.clone(),
            ],
            c(0),
        );
        self.interface_fields(
            ctor_id.clone(),
            [c(1), c(0), j.clone()],
            &[ctor.u.clone(), c(0), nfields.clone()],
            c(0),
        );
        let rhs = self.s.record(Bus::ExprHash, rhs, &self.g);
        let rec_rule = self.s.tagged(
            &self.g,
            tag::REC_RULE,
            std::slice::from_ref(&nfields),
            &[address, rhs],
        );
        self.give(
            Bus::RecItem,
            [self.n("r"), j.clone()].into_iter().chain(rec_rule.clone()),
        );
        let rule_chain = self.s.compress(&self.g, rule_chain, rec_rule);
        let recursive = if recursive { c(1) } else { previous_recursive };
        self.give(
            Bus::DirectPrefix,
            key.into_iter()
                .chain([hash_k, next, nr, rest, recursive])
                .chain(spec_chain)
                .chain(rule_chain),
        );
        let ty = self.s.record(Bus::ExprHash, ctor.ty.clone(), &self.g);
        self.need(
            Bus::DirectRuleCheck,
            [
                self.n("rec"),
                entry,
                self.n("rhs"),
                n,
                nfields.clone(),
                self.rank.clone(),
            ],
        );
        self.stage_slot(self.n("ctors"), ctor_id.clone(), self.n("first"));
        let info = self.s.tagged(
            &self.g,
            tag::INFO_CTOR,
            &[ctor.u.clone(), c(0), nfields.clone()],
            &[ctor.name.clone(), ty],
        );
        self.conclusion(Bus::CtorData, [ctor_id.clone(), c(0), nfields]);
        self.need(Bus::SlotPrivate, [ctor_id.clone(), c(0)]);
        self.publish_inductive_member(ctor_id, ctor, (1, c(0), j), &block, (info, c(0)));
    }
}

pub(crate) fn admission_airs() -> Vec<Spec> {
    let common = [
        "c",
        "r",
        "ctors",
        "levels",
        "rec",
        "prefix",
        "prefix_rules",
        "prop",
    ];
    let mut start = internal("direct-start", common, false);
    start.direct_start();
    let mut specs = vec![start.s];
    for (name, form) in [
        ("direct-nullary", ConstructorForm::Nullary),
        ("direct-unary", ConstructorForm::Recursive),
        ("direct-field", ConstructorForm::Field),
    ] {
        let mut step = internal(
            name,
            common
                .into_iter()
                .chain([
                    "major",
                    "ctor",
                    "entry",
                    "rhs",
                    "next",
                    "next_rules",
                    "cursor",
                    "body",
                    "first",
                ])
                .chain((form == ConstructorForm::Field).then_some("field")),
            true,
        );
        step.direct_step(form);
        specs.push(step.s);
    }
    let mut s = Spec::new("direct-ctor-name", 0);
    let valid = s.valid.clone();
    let ind = s.input("c");
    let ctor = s.input("ctor");
    let j = s.input("index");
    let name = s.digest("name");
    s.digest_key_sequence(ind.clone(), &name);
    s.provide(Bus::CtorName, [ind, j, ctor].into_iter().chain(name), valid);
    specs.push(s);
    let mut s = Spec::new("family-member-name", 0);
    let valid = s.valid.clone();
    let block = s.input("block");
    let member = s.input("member");
    let name = s.digest("name");
    s.digest_key_sequence(block.clone(), &name);
    s.provide(
        Bus::FamilyName,
        [block, member].into_iter().chain(name),
        valid,
    );
    specs.push(s);
    specs
}

fn internal(
    name: &str,
    fields: impl IntoIterator<Item = &'static str>,
    ranked: bool,
) -> Rule<'static> {
    let mut s = Spec::new(name, 0);
    let g = s.valid.clone();
    let scalars = fields
        .into_iter()
        .map(|name| (name, s.input(name)))
        .collect();
    // As in `rule::build`, a ranked row checks its own rank (DESIGN section 12, item 6).
    let rank = if ranked {
        let rank = s.input("rank");
        s.range(&g, rank.clone());
        s.lt(&g, c(0), rank.clone());
        rank
    } else {
        c(0)
    };
    Rule {
        s,
        g,
        scalars,
        rank,
    }
}
