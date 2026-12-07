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
        self.family_entry("block", "entry", id.clone());
        self.need(
            Bus::AdmissionSpan,
            [c(1), block.clone(), self.rank.clone(), last.clone()],
        );
        // Either seal completes the interval: `adm-family-block` (kind 0) or `adm-nested-block`
        // (kind 1). Only a family seal provides the `FamilyGroup` that `adm-family` needs.
        let seal_kind = self.s.flag(&self.g, "seal-kind");
        self.need(
            Bus::BlockDone,
            [block.clone(), self.rank.clone(), last.clone(), seal_kind],
        );
        self.need(Bus::Occurs, [ind.ty.clone(), block.clone(), c(0)]);
        self.check_formed_type(ind.ty.clone());
        self.conclusion(Bus::ConstType, [id.clone(), ind.u, ind.ty]);
        self.conclusion(Bus::FamilyType, [block, id, last]);
    }

    fn family_entry(&mut self, array: &str, field: &str, id: E) {
        let entry = self.n(field);
        self.need(Bus::Get, [self.n(array), self.n("i"), entry.clone()]);
        let [_, levels, _] = self.ex(entry, CONST, &[id]).fields;
        let [_, _, _, len, _] = self.la(levels);
        self.eq(len, c(0));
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

    pub(super) fn annotation(&mut self, form: &str) {
        use vlean_hash as hash;
        let (e, h, args) = (self.n("e"), self.n("h"), self.n("args"));
        self.need(Bus::Spine, [e.clone(), h.clone(), args.clone()]);
        let out = if form == "leaf" {
            let head = expression(&mut self.s, &self.g, h);
            let is_const = self.s.is_zero(&self.g, head.kind - c(CONST));
            self.eq(is_const, c(0));
            e.clone()
        } else {
            let id = self.n("c");
            self.ex(h, CONST, std::slice::from_ref(&id));
            let constant = slot(&mut self.s, &self.g, id);
            let [_, _, _, arity, ..] = self.ea(args.clone());
            let mut matches = c(0);
            for (address, count) in hash::reserved::binder_annotations() {
                let address_matches =
                    self.s
                        .digest_equal(&self.g, &constant.address, &address.map(E::constant));
                let exact_arity = self.s.is_zero(&self.g, arity.clone() - c(count as u32));
                matches = matches + self.s.and(address_matches, exact_arity);
            }
            let strip = form == "step";
            self.eq(matches, c(u32::from(strip)));
            if strip {
                let (inner, out) = (self.n("inner"), self.n("out"));
                self.need(Bus::Get, [args, c(0), inner.clone()]);
                self.lt(inner.clone(), e.clone());
                self.need(Bus::Annotation, [inner, out.clone()]);
                out
            } else {
                e.clone()
            }
        };
        self.give(Bus::Annotation, [e, out]);
    }

    pub(super) fn array_occurrences(&mut self, nil: bool) {
        let (xs, block) = (self.n("xs"), self.n("block"));
        let bit = if nil {
            let [snoc, ..] = self.ea(xs.clone());
            self.eq(snoc, c(0));
            c(0)
        } else {
            let (p, e, head, inner) = (self.n("p"), self.n("e"), self.n("head"), self.n("inner"));
            self.array(false, xs.clone(), p.clone(), e.clone());
            self.need(Bus::Occurs, [e, block.clone(), head.clone()]);
            self.need(Bus::ArrayOccurs, [p, block.clone(), inner.clone()]);
            let bit = self.n("bit");
            let result = self.bit_or(head, inner);
            self.eq(result, bit.clone());
            bit
        };
        self.give(Bus::ArrayOccurs, [xs, block, bit]);
    }

    pub(super) fn uniform_occurrences(&mut self, form: &str) {
        let (e, block, params, levels) = (
            self.n("e"),
            self.n("block"),
            self.n("params"),
            self.n("levels"),
        );
        match form {
            "plain" => self.need(Bus::Occurs, [e.clone(), block.clone(), c(0)]),
            "proj" => {
                let [_, _, target] = self.ex(e.clone(), PROJ, &[]).fields;
                self.eq(target.clone(), self.n("x"));
                self.need(
                    Bus::Uniform,
                    [target, block.clone(), params.clone(), levels.clone()],
                );
            }
            "target" => self.need(
                Bus::IndApp,
                [
                    e.clone(),
                    block.clone(),
                    self.n("i"),
                    levels.clone(),
                    params.clone(),
                    c(0),
                ],
            ),
            form => {
                let (a, b) = (self.n("a"), self.n("b"));
                let mut children = vec![a, b];
                let kind = match form {
                    "app" => APP,
                    "lam" => LAM,
                    "pi" => PI,
                    "let" => {
                        children.insert(1, self.n("v"));
                        LET
                    }
                    _ => unreachable!("uniform occurrence rule"),
                };
                self.ex(e.clone(), kind, &children);
                for child in children {
                    self.need(
                        Bus::Uniform,
                        [child, block.clone(), params.clone(), levels.clone()],
                    );
                }
            }
        }
        self.give(Bus::Uniform, [e, block, params, levels]);
    }

    pub(super) fn family_fields(&mut self, form: &str) {
        let (block, fields, indices, l) = (
            self.n("block"),
            self.n("fields"),
            self.n("result_indices"),
            self.n("l"),
        );
        let domains = self.n("domains");
        let erasable = if form == "fields-nil" {
            for a in [fields.clone(), domains.clone()] {
                let [snoc, ..] = self.ea(a);
                self.eq(snoc, c(0));
            }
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
            self.ex(x.clone(), FVAR, &[]);
            let previous_domains = self.n("previous_domains");
            self.array(false, domains.clone(), previous_domains.clone(), ty.clone());
            self.ex(sort.clone(), SORT, std::slice::from_ref(&field_level));
            let prefix_erasable = self.n("prefix_erasable");
            self.premise(
                0,
                Bus::FamilyFields,
                [
                    block.clone(),
                    p,
                    previous_domains,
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
        self.conclusion(
            Bus::FamilyFields,
            [block, fields, domains, indices, l, erasable],
        );
    }

    fn family_target_key(&self) -> [E; 6] {
        [
            "block",
            "rec_entries",
            "params",
            "shifted",
            "prefix",
            "motives",
        ]
        .map(|key| self.n(key))
    }

    fn family_group_context(&self, root: D, private: E) -> Vec<E> {
        self.family_target_key()
            .into_iter()
            .chain([
                self.n("minors"),
                self.n("l"),
                self.n("large"),
                self.n("ax"),
                self.n("first"),
                self.n("ready"),
                self.rank.clone(),
                private,
            ])
            .chain(root)
            .collect()
    }

    fn family_context(&self, count: E, root: D) -> Vec<E> {
        self.family_target_key()
            .into_iter()
            .chain(
                [
                    "c",
                    "r",
                    "i",
                    "offset",
                    "ctors",
                    "minors",
                    "rhses",
                    "ind_const",
                    "motive",
                    "rec_applied",
                    "rec_const",
                    "l",
                    "large",
                    "ax",
                    "ready",
                ]
                .map(|key| self.n(key)),
            )
            .chain([self.rank.clone(), count])
            .chain(root)
            .collect()
    }

    fn family_group_state(context: &[E], i: E, offset: E, flags: [E; 2], spec: D, ax: E) -> Vec<E> {
        context
            .iter()
            .cloned()
            .chain([i, offset, ax])
            .chain(flags)
            .chain(spec)
            .collect()
    }

    pub(super) fn family_block(&mut self) {
        let (block, first, last) = (self.n("block"), self.n("first"), self.rank.clone());
        self.le(first.clone(), self.n("ready"));
        self.lt(self.n("ready"), last.clone());
        let (params, motives, minors) = (self.n("params"), self.n("motives"), self.n("minors"));
        self.need(
            Bus::AdmissionSpan,
            [c(1), block.clone(), first.clone(), last.clone()],
        );
        let [_, _, _, count, ..] = self.ea(block.clone());
        self.lt(c(0), count.clone());
        for array in [self.n("rec_entries"), motives.clone()] {
            let [_, _, _, len, ..] = self.ea(array);
            self.eq(len, count.clone());
        }
        let [_, _, _, nparams, _, params_bound] = self.ea(params.clone());
        let [_, _, _, nminors, ..] = self.ea(minors.clone());
        let [_, _, _, u, _] = self.la(self.n("shifted"));
        let with_motives = self.n("prefix_with_motives");
        self.need(Bus::Concat, [params, motives.clone(), with_motives.clone()]);
        self.need(Bus::LocalsAfter, [motives, params_bound]);
        let [_, _, _, _, _, bound] = self.ea(with_motives.clone());
        self.need(
            Bus::Concat,
            [with_motives, minors.clone(), self.n("prefix")],
        );
        self.need(Bus::LocalsAfter, [minors, bound]);

        let chain = self.s.digest("group-spec");
        let initial = self.s.tagged(
            &self.g,
            tag::ADDR_BLOCK,
            &[u.clone(), nparams.clone(), count.clone()],
            &[],
        );
        let private = self.s.flag(&self.g, "private");
        let public = self.s.and(self.g.clone(), c(1) - private.clone());
        self.interface_admission(public);
        let private_family = self.s.and(self.g.clone(), private.clone());
        self.s.provide_once(
            Bus::PrivateFamilyUse,
            [block.clone(), last.clone()],
            private_family,
        );
        let context = self.family_group_context(chain.clone(), private.clone());
        let recursive = self.s.flag(&self.g, "group-recursive");
        let erasable = self.s.flag(&self.g, "group-erasable");
        self.s.provide_once(
            Bus::FamilyGroupChain,
            Self::family_group_state(&context, c(0), c(0), [c(0), c(1)], initial, c(0)),
            self.g.clone(),
        );
        let ax = self.s.input("group-axioms");
        let (_, _, actual) = crate::axiom::set(&mut self.s, ax.clone(), &self.g);
        let claimed_set = self.n("ax");
        let (_, _, claimed) = crate::axiom::set(&mut self.s, claimed_set, &self.g);
        self.s.digest_eq(&self.g, &actual, &claimed);
        self.need(
            Bus::FamilyGroupChain,
            Self::family_group_state(
                &context,
                count.clone(),
                nminors.clone(),
                [recursive.clone(), erasable.clone()],
                chain,
                ax,
            ),
        );
        let result_level = self.n("l");
        let result = level(&mut self.s, &self.g, result_level);
        let singleton = self.s.is_zero(&self.g, count.clone() - c(1));
        let empty = self.s.is_zero(&self.g, nminors.clone());
        let one_ctor = self.s.is_zero(&self.g, nminors.clone() - c(1));
        let erasable_case = self.s.and(one_ctor, erasable);
        let subsingleton = self.s.and(singleton, empty + erasable_case);
        let large = self.bit_or(result.positive, subsingleton);
        self.eq(self.n("large"), large.clone());
        self.give(
            Bus::FamilyGroup,
            context.into_iter().chain([recursive.clone()]),
        );
        self.conclusion(
            Bus::FamilySeal,
            [
                block.clone(),
                self.n("rec_entries"),
                u,
                nparams,
                count,
                nminors,
                recursive,
                large,
                private,
            ],
        );
        self.give(Bus::BlockDone, [block, first, last, c(0)]);
    }

    fn family_chain(context: &[E], j: E, flags: [E; 3], spec: D, rules: D, ax: E) -> Vec<E> {
        context
            .iter()
            .cloned()
            .chain([j, ax])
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

    fn block_axioms(&mut self, ty: E) -> E {
        let ax = self.s.input("type-axioms");
        self.need(Bus::BlockAxioms, [self.n("block"), ty, ax.clone()]);
        ax
    }

    pub(in crate::rule) fn publish_family_member(
        &mut self,
        id: E,
        member: Slot,
        role: u32,
        j: E,
        root: &D,
        info: D,
    ) {
        self.family_expression_axioms(member.ty.clone());
        self.need(
            Bus::FamilyName,
            [self.n("block"), id.clone()]
                .into_iter()
                .chain(member.name.clone()),
        );
        self.publish_inductive_member(
            id,
            member,
            (role, self.n("i"), j),
            root,
            (info, self.n("ax")),
        );
    }

    pub(in crate::rule) fn family_expression_axioms(&mut self, e: E) {
        let expression = expression(&mut self.s, &self.g, e);
        let ax = self.n("ax");
        self.need(Bus::AxiomUnion, [ax.clone(), ax, expression.ax, c(0)]);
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
        self.family_entry("block", "ind_entry", id.clone());
        self.family_entry("rec_entries", "rec_entry", rec_id.clone());
        self.need(Bus::Get, [self.n("motives"), self.n("i"), self.n("motive")]);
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
        let (result_sort, result_level, l) =
            (self.n("result_sort"), self.n("result_level"), self.n("l"));
        self.ex(
            result_sort.clone(),
            SORT,
            std::slice::from_ref(&result_level),
        );
        // `check_inductive_types`: every member's universe `is_equivalent` to the block's.
        let equal = self.s.is_zero(&self.g, result_level.clone() - l.clone());
        let different = self.s.and(self.g.clone(), c(1) - equal);
        let n = self.n("n");
        self.s
            .lookup(Bus::LNorm, [result_level, n.clone()], different.clone());
        self.s.lookup(Bus::LNorm, [l.clone(), n], different);
        self.need(Bus::Concat, [params.clone(), indices, full_indices.clone()]);
        self.need(Bus::LocalsAfter, [full_indices.clone(), c(0)]);
        let first_member = self.s.is_zero(&self.g, self.n("i"));
        let first_gate = self.s.and(self.g.clone(), first_member);
        let shared = self.n("shared_params");
        let [snoc, ..] = self.ea(shared.clone());
        self.s.eq(first_gate.clone(), snoc, c(0));
        self.s
            .eq(self.g.clone() - first_gate, shared.clone(), params);
        let terminal = self.n("terminal");
        self.premise(
            0,
            Bus::OpenTele,
            [
                t_shifted,
                self.n("block"),
                shared,
                c(0),
                nparams.clone() + c(1),
                full_indices,
                self.n("domains"),
                terminal.clone(),
            ],
        );
        self.optional(1, Bus::Red, terminal, result_sort);
        self.before_recursor_checks(0..2);

        let [_, _, _, nctors, ..] = self.ea(self.n("ctors"));
        let [_, _, _, nrules, ..] = self.ea(self.n("rhses"));
        self.eq(nctors.clone(), nrules);
        let [_, _, _, count, ..] = self.ea(block);
        let [_, _, _, nminors, ..] = self.ea(self.n("minors"));

        let [recursive, erasable, nullary] =
            ["recursive", "erasable", "nullary"].map(|key| self.s.flag(&self.g, key));
        let [spec_chain, rule_chain] = ["spec-chain", "rule-chain"].map(|key| self.s.digest(key));
        let root = self.s.digest("root");
        let [private] = self.s.record(Bus::SlotPrivate, id.clone(), &self.g);
        self.need(Bus::SlotPrivate, [rec_id.clone(), private.clone()]);
        let group = self.family_group_context(root.clone(), private.clone());
        let global_rec = self.s.flag(&self.g, "group-recursive");
        self.need(
            Bus::FamilyGroup,
            group.iter().cloned().chain([global_rec.clone()]),
        );

        let context = self.family_context(nidx.clone(), root.clone());
        let member_ax = self.s.input("member-axioms");
        self.need(
            Bus::FamilyChain,
            Self::family_chain(
                &context,
                nctors.clone(),
                [recursive.clone(), erasable.clone(), nullary.clone()],
                spec_chain.clone(),
                rule_chain.clone(),
                member_ax.clone(),
            ),
        );
        let i = self.n("i");
        let prior_spec = self.s.digest("group-spec");
        let prior_rec = self.s.flag(&self.g, "group-prev-recursive");
        let prior_erasable = self.s.flag(&self.g, "group-prev-erasable");
        let offset = self.n("offset");
        let prior_ax = self.s.input("group-axioms");
        self.need(
            Bus::FamilyGroupChain,
            Self::family_group_state(
                &group,
                i.clone(),
                offset.clone(),
                [prior_rec.clone(), prior_erasable.clone()],
                prior_spec.clone(),
                prior_ax.clone(),
            ),
        );
        let next_spec = self.s.compress(&self.g, prior_spec, spec_chain);
        let flags = [
            self.bit_or(prior_rec, recursive),
            self.s.and(prior_erasable, erasable),
        ];
        let group_ax = self.s.input("next-group-axioms");
        self.need(
            Bus::AxiomUnion,
            [group_ax.clone(), prior_ax, member_ax, c(0)],
        );
        self.s.provide_once(
            Bus::FamilyGroupChain,
            Self::family_group_state(
                &group,
                i.clone() + c(1),
                offset + nctors.clone(),
                flags,
                next_spec,
                group_ax,
            ),
            self.g.clone(),
        );

        let result_level = level(&mut self.s, &self.g, l);
        let singleton = self.s.is_zero(&self.g, count.clone() - c(1));
        let one_ctor = self.s.is_zero(&self.g, nctors.clone() - c(1));
        let k = self.n("has_k");
        let nullary = self.s.and(nullary, one_ctor);
        let nullary = self.s.and(nullary, singleton);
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
        self.check_recursor_type(rec.ty.clone(), 2);
        self.stage_slot(self.n("block"), rec_id.clone(), self.n("ready"));

        let rec_name = self.s.tagged(
            &self.g,
            tag::NAME_STR,
            &[c(3), c(114), c(101), c(99)],
            std::slice::from_ref(&ind.name),
        );
        self.s.digest_eq(&self.g, &rec.name, &rec_name);

        let ind_block = self.relative_type(ind.ty.clone(), "ind-block");
        let initial_spec = self.s.tagged(
            &self.g,
            tag::IND_SPEC,
            std::slice::from_ref(&nctors),
            &[ind.name.clone(), ind_block],
        );
        let rec_ty = self.s.record(Bus::ExprHash, rec.ty.clone(), &self.g);
        let rec_fields = [
            rec.u.clone(),
            nparams.clone(),
            nidx.clone(),
            count.clone(),
            nminors.clone(),
            k.clone(),
            nctors.clone(),
        ];
        let initial_rules = self.s.tagged(
            &self.g,
            tag::INFO_REC,
            &rec_fields,
            &[rec.name.clone(), rec_ty],
        );
        let initial_ax = self.block_axioms(ind.ty.clone());
        self.give(
            Bus::FamilyChain,
            Self::family_chain(
                &context,
                c(0),
                [c(0), c(1), c(1)],
                initial_spec,
                initial_rules,
                initial_ax,
            ),
        );

        let ind_fields = [
            ind.u.clone(),
            nparams.clone(),
            nidx.clone(),
            nctors.clone(),
            global_rec.clone(),
        ];
        self.interface_fields(
            id.clone(),
            [c(0), i.clone(), c(0)],
            &ind_fields,
            private.clone(),
        );
        self.interface_fields(
            rec_id.clone(),
            [c(2), i.clone(), c(0)],
            &rec_fields,
            private,
        );
        let ih = self.s.record(Bus::ExprHash, ind.ty.clone(), &self.g);
        let ii = self
            .s
            .tagged(&self.g, tag::INFO_IND, &ind_fields, &[ind.name.clone(), ih]);
        let ri = rule_chain;
        self.conclusion(
            Bus::RecData,
            [
                rec_id.clone(),
                nparams.clone() + count + nminors,
                nidx.clone(),
            ],
        );
        let has_k = self.s.and(self.g.clone(), k);
        self.conclusion(
            Bus::IndData,
            [
                id.clone(),
                nparams.clone(),
                nidx.clone(),
                nctors.clone(),
                global_rec,
            ],
        );
        self.s.provide(
            Bus::RecK,
            [rec_id.clone(), nparams, self.rank.clone()],
            has_k,
        );
        self.publish_family_member(id, ind, 0, c(0), &root, ii);
        self.publish_family_member(rec_id, rec, 2, c(0), &root, ri);
        self.give(Bus::FamilyContext, context);
        self.give(
            Bus::FamilyTarget,
            self.family_target_key().into_iter().chain([
                i,
                self.n("ind_const"),
                self.n("motive"),
                self.n("rec_applied"),
                nidx,
            ]),
        );
    }

    fn family_rec_shape(&mut self, rec_ty: E, params_bound: E, large: E) {
        let (indices, full_indices) = (self.n("indices"), self.n("full_indices"));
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
        self.need(Bus::ClosePi, [self.n("rec_body"), prefix.clone(), rec_ty]);
        self.need(
            Bus::Apps,
            [self.n("rec_const"), prefix, self.n("rec_applied")],
        );
    }

    pub(super) fn family_constructor(&mut self) {
        let (id, ctor_id, j) = (self.n("c"), self.n("k"), self.n("j"));
        let ind = slot(&mut self.s, &self.g, id.clone());
        let ctor = slot(&mut self.s, &self.g, ctor_id.clone());
        self.eq(ctor.kind.clone(), c(CTOR));
        self.eq(ctor.u.clone(), ind.u.clone());
        let [private] = self.s.record(Bus::SlotPrivate, id.clone(), &self.g);
        self.need(Bus::SlotPrivate, [ctor_id.clone(), private.clone()]);
        let private_gate = self.s.and(self.g.clone(), private.clone());
        let public = self.g.clone() - private_gate.clone();
        self.s
            .lookup(Bus::ExprPrivate, [self.n("rhs"), c(0)], public);
        let root = self.s.digest("root");
        let nidx = self.n("nidx");
        let context = self.family_context(nidx.clone(), root.clone());
        self.need(Bus::FamilyContext, context.clone());
        for (xs, entry) in [("ctors", "ctor_entry"), ("rhses", "rhs")] {
            self.need(Bus::Get, [self.n(xs), j.clone(), self.n(entry)]);
        }
        let rhs = self.n("rhs");
        let body = expression(&mut self.s, &self.g, rhs.clone());
        let universes = ind.u.clone() + self.n("large");
        declaration_expr(&mut self.s, &self.g, &body, universes);
        self.need(
            Bus::Get,
            [
                self.n("minors"),
                self.n("offset") + j.clone(),
                self.n("minor"),
            ],
        );
        let [_, levels, _] = self
            .ex(self.n("ctor_entry"), CONST, std::slice::from_ref(&ctor_id))
            .fields;
        let [_, _, _, len, _] = self.la(levels);
        self.eq(len, c(0));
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
        let param_domains = self.n("param_domains");
        let full_domains = self.n("full_domains");
        let domains = self.n("domains");
        let [_, _, _, len, ..] = self.ea(param_domains.clone());
        self.eq(len, nparams.clone());
        self.need(
            Bus::Concat,
            [param_domains, domains.clone(), full_domains.clone()],
        );
        self.premise(
            3,
            Bus::OpenTele,
            [
                k_shifted,
                self.n("block"),
                params.clone(),
                c(1),
                c(0),
                full_fields,
                full_domains,
                result.clone(),
            ],
        );
        self.need(
            Bus::IndApp,
            [
                result,
                block.clone(),
                self.n("i"),
                shifted,
                params.clone(),
                nidx.clone(),
            ],
        );
        let erasable = self.n("erasable");
        self.premise(
            2,
            Bus::FamilyFields,
            [
                block,
                fields,
                self.n("domains"),
                self.n("result_indices"),
                l,
                erasable.clone(),
            ],
        );

        self.family_minor(field_bound);
        self.before_recursor_checks(0..5);
        self.stage_slot(self.n("block"), ctor_id.clone(), self.n("ready"));
        self.need(
            Bus::RecursorRuleCheck,
            [
                self.n("rec_const"),
                self.n("prefix"),
                self.n("result_indices"),
                self.n("constructor"),
                self.n("rhs_binders"),
                self.n("rhs"),
                self.rank.clone(),
            ],
        );

        let prior = ["prev-recursive", "prev-erasable", "prev-nullary"]
            .map(|key| self.s.flag(&self.g, key));
        let [spec_prev, rule_prev] = ["spec-chain", "rule-chain"].map(|key| self.s.digest(key));
        let prior_ax = self.s.input("previous-member-axioms");
        self.need(
            Bus::FamilyChain,
            Self::family_chain(
                &context,
                j.clone(),
                prior.clone(),
                spec_prev.clone(),
                rule_prev.clone(),
                prior_ax.clone(),
            ),
        );
        let ctor_ty = self.relative_type(ctor.ty.clone(), "ctor-block");
        let spec_next = self.s.compress(&self.g, spec_prev, ctor.name.clone());
        let spec_next = self.s.compress(&self.g, spec_next, ctor_ty);
        let address = ctor.address.clone();
        self.interface_rule(
            [
                self.n("r"),
                j.clone(),
                ctor_id.clone(),
                nfields.clone(),
                self.n("rhs"),
            ],
            private.clone(),
        );
        self.interface_fields(
            ctor_id.clone(),
            [c(1), self.n("i"), j.clone()],
            &[ctor.u.clone(), nparams.clone(), nfields.clone()],
            private,
        );
        let rhs = self.s.record(Bus::ExprHash, rhs, &self.g);
        let ax = self.n("ax");
        self.need(Bus::AxiomUnion, [ax.clone(), ax, body.ax, c(0)]);
        let rule = self.s.tagged(
            &self.g,
            tag::REC_RULE,
            std::slice::from_ref(&nfields),
            &[address, rhs],
        );
        self.give(
            Bus::RecItem,
            [self.n("r"), j.clone()].into_iter().chain(rule.clone()),
        );
        self.s.provide(
            Bus::PrivateRecItem,
            [
                self.n("r"),
                j.clone(),
                ctor_id.clone(),
                nfields.clone(),
                self.n("rhs"),
                self.rank.clone(),
            ],
            private_gate,
        );
        let rule_next = self.s.compress(&self.g, rule_prev, rule);
        let is_rec = self.s.flag(&self.g, "is_rec");
        let nullary = self.s.is_zero(&self.g, nfields.clone());
        let [rec_prev, erase_prev, nullary_prev] = prior;
        let flags = [
            self.bit_or(rec_prev, is_rec),
            self.s.and(erase_prev, erasable),
            self.s.and(nullary_prev, nullary),
        ];
        let ctor_ax = self.block_axioms(ctor.ty.clone());
        let next_ax = self.s.input("member-axioms");
        self.need(Bus::AxiomUnion, [next_ax.clone(), prior_ax, ctor_ax, c(0)]);
        self.give(
            Bus::FamilyChain,
            Self::family_chain(
                &context,
                j.clone() + c(1),
                flags,
                spec_next,
                rule_next,
                next_ax,
            ),
        );

        let kh = self.s.record(Bus::ExprHash, ctor.ty.clone(), &self.g);
        let info = self.s.tagged(
            &self.g,
            tag::INFO_CTOR,
            &[ctor.u.clone(), nparams.clone(), nfields.clone()],
            &[ctor.name.clone(), kh],
        );
        self.conclusion(Bus::CtorData, [ctor_id.clone(), nparams, nfields]);
        self.publish_family_member(ctor_id, ctor, 1, j, &root, info);
    }

    // Constructor formation and telescope checks see inductive types, before staging constructors
    // and recursors for the generated recursor checks.
    fn before_recursor_checks(&mut self, indices: std::ops::Range<usize>) {
        for index in indices {
            let premise = self.s.input(&format!("premise_{index}_rank"));
            self.le(premise, self.n("ready"));
        }
    }

    fn family_minor(&mut self, field_bound: E) {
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
        let recursive_fields = self.n("recursive_fields");
        self.need_locals_absent(recursive_fields.clone(), result_indices.clone());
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
        self.premise(
            4,
            Bus::FamilyHyps,
            self.family_target_key().into_iter().chain([
                min,
                fields.clone(),
                self.n("domains"),
                hyps,
                calls.clone(),
                recursive_fields,
                self.n("is_rec"),
            ]),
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
        let domains = self.n("domains");
        let recursive_fields = self.n("recursive_fields");
        let key = self
            .family_target_key()
            .into_iter()
            .chain([self.n("min_depth")]);
        let recursive = if form == "hyps-nil" {
            for a in [
                fields.clone(),
                domains.clone(),
                hyps.clone(),
                calls.clone(),
                recursive_fields.clone(),
            ] {
                let [snoc, ..] = self.ea(a);
                self.eq(snoc, c(0));
            }
            c(0)
        } else {
            let (previous, x) = (self.n("previous_fields"), self.n("x"));
            self.array(false, fields.clone(), previous.clone(), x.clone());
            self.ex(x.clone(), FVAR, &[]);
            let ty = self.n("domain");
            let previous_domains = self.n("previous_domains");
            self.array(false, domains.clone(), previous_domains.clone(), ty.clone());
            let prior = self.s.flag(&self.g, "prior_rec");
            let block = self.n("block");
            let prior_recursive = if form == "hyps-rec" {
                let prior_recursive = self.n("previous_recursive_fields");
                self.array(false, recursive_fields.clone(), prior_recursive.clone(), x);
                prior_recursive
            } else {
                recursive_fields.clone()
            };
            let subject = if form == "hyps-plain" {
                ty.clone()
            } else {
                // Closing the walked Pi does not remove earlier field depths:
                // the abstracted arguments are all above the field telescope.
                self.need_locals_absent(prior_recursive.clone(), self.n("argument_domains"));
                self.n("terminal")
            };
            let nil = self.n("nil");
            let [snoc, ..] = self.ea(nil.clone());
            self.eq(snoc, c(0));
            let subject_array = self.n("subject");
            self.array(false, subject_array.clone(), nil, subject);
            self.need_locals_absent(prior_recursive.clone(), subject_array);
            let (prev_hyps, prev_calls, recursive) = match form {
                "hyps-plain" => {
                    self.need(Bus::Occurs, [ty, block, c(0)]);
                    (hyps.clone(), calls.clone(), prior.clone())
                }
                "hyps-erased" => {
                    self.check_rec_field_view();
                    self.need(Bus::Occurs, [self.n("terminal"), block, c(0)]);
                    (hyps.clone(), calls.clone(), c(1))
                }
                "hyps-rec" => {
                    self.check_rec_field_view();
                    let (h, call) = (self.n("h"), self.n("recur_call"));
                    let (prev_hyps, prev_calls) =
                        (self.n("previous_hyps"), self.n("previous_calls"));
                    self.array(false, hyps.clone(), prev_hyps.clone(), h);
                    self.array(false, calls.clone(), prev_calls.clone(), call);
                    self.check_family_hyp();
                    (prev_hyps, prev_calls, c(1))
                }
                _ => unreachable!("recursive field fold form"),
            };
            self.premise(
                0,
                Bus::FamilyHyps,
                key.clone().chain([
                    previous,
                    previous_domains,
                    prev_hyps,
                    prev_calls,
                    prior_recursive,
                    prior,
                ]),
            );
            recursive
        };
        self.conclusion(
            Bus::FamilyHyps,
            key.chain([fields, domains, hyps, calls, recursive_fields, recursive]),
        );
    }

    fn check_rec_field_view(&mut self) {
        let ty = self.n("domain");
        let (block, terminal, args, cursor, nil) = (
            self.n("block"),
            self.n("terminal"),
            self.n("args"),
            self.n("cursor"),
            self.n("nil"),
        );
        self.need(Bus::Occurs, [ty.clone(), block.clone(), c(1)]);
        self.need(
            Bus::Uniform,
            [
                ty.clone(),
                block.clone(),
                self.n("params"),
                self.n("shifted"),
            ],
        );
        let [snoc, ..] = self.ea(nil.clone());
        self.eq(snoc, c(0));
        self.need(Bus::LocalsAfter, [args.clone(), self.n("min_depth")]);
        self.premise(
            1,
            Bus::OpenTele,
            [
                ty,
                block.clone(),
                nil,
                c(0),
                c(0),
                args,
                self.n("argument_domains"),
                cursor.clone(),
            ],
        );
        self.optional(2, Bus::Red, cursor, terminal);
        self.need(Bus::ArrayOccurs, [self.n("argument_domains"), block, c(0)]);
    }

    fn check_family_hyp(&mut self) {
        let (terminal, args) = (self.n("terminal"), self.n("args"));
        let target = self.n("target");
        self.need(
            Bus::FamilyTarget,
            self.family_target_key().into_iter().chain([
                target.clone(),
                self.n("ind_const"),
                self.n("motive"),
                self.n("rec_applied"),
                self.n("nidx"),
            ]),
        );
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
                target,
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
