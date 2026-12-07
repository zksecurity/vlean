use super::*;

impl Rule<'_> {
    pub(super) fn projection_type(&mut self, typing: Bus) -> E {
        let [e, target, ty, family, head, id, ctor, index, fields_count, rec, u, levels] = [
            "e", "x", "S", "family", "head", "c", "k", "i", "nf", "rec", "u", "us",
        ]
        .map(|name| self.n(name));
        self.ex(e, PROJ, &[id.clone(), index.clone(), target.clone()]);
        self.ex(head.clone(), CONST, &[id.clone(), levels.clone()]);
        let s = slot(&mut self.s, &self.g, id.clone());
        let [_, _, _, level_count, _] = self.la(levels.clone());
        self.eq(s.u, u.clone());
        self.eq(level_count, u.clone());
        self.lt(index.clone(), fields_count.clone());
        self.need(Bus::CtorOf, [ctor.clone(), id.clone(), c(0)]);

        let [params, indices, spine, fields, args, ctor_ty, shifted, result] = [
            "params",
            "indices",
            "type_args",
            "fields",
            "args",
            "ctor_ty",
            "shifted",
            "T",
        ]
        .map(|name| self.n(name));
        self.need(Bus::Spine, [family.clone(), head, spine.clone()]);
        self.need(Bus::Concat, [params.clone(), indices.clone(), spine]);
        self.need(Bus::Concat, [params.clone(), fields.clone(), args.clone()]);
        let [_, _, _, np, ..] = self.ea(params);
        let [_, _, _, ni, ..] = self.ea(indices);
        let [_, _, _, previous, ..] = self.ea(fields);
        self.eq(ni.clone(), c(0));
        self.premise(6, Bus::ConstType, [id.clone(), u.clone(), s.ty]);
        self.premise(
            7,
            Bus::ProjectionGuard,
            [
                id.clone(),
                ctor.clone(),
                levels.clone(),
                np.clone(),
                index.clone(),
            ],
        );
        self.eq(previous, index);
        self.need(Bus::LInstS, [ctor_ty.clone(), levels, shifted.clone()]);

        self.premise(0, typing, [target.clone(), ty.clone()]);
        self.optional(1, Bus::Red, ty, family.clone());
        self.premise(2, Bus::IndData, [id.clone(), np.clone(), ni, c(1), rec]);
        let q = self.premise(3, Bus::CtorData, [ctor.clone(), np.clone(), fields_count]);
        let q2 = self.premise(4, Bus::ConstType, [ctor, u, ctor_ty]);
        self.eq(q, q2);
        self.premise(
            5,
            Bus::ProjResult,
            [id, target, family, shifted, args, np, result.clone()],
        );
        result
    }

    pub(super) fn projection_guard(&mut self, former: bool) {
        let key = ["c", "k", "us", "np", "i"].map(|n| self.n(n));
        if former {
            let family = slot(&mut self.s, &self.g, key[0].clone());
            self.need(Bus::PiTail, [family.ty, self.n("depth"), self.n("tail")]);
            self.ex(self.n("tail"), SORT, &[self.n("l")]);
            let l = self.n("l");
            let flags = level(&mut self.s, &self.g, l);
            self.eq(flags.zero, c(0));
        } else {
            let ctor = slot(&mut self.s, &self.g, key[1].clone());
            self.need(Bus::LInst, [ctor.ty, key[2].clone(), self.n("raw")]);
            self.premise(
                0,
                Bus::FieldPrefix,
                [
                    self.n("raw"),
                    key[3].clone(),
                    key[3].clone() + key[4].clone(),
                    self.n("cursor"),
                ],
            );
            self.ex(self.n("cursor"), PI, &[self.n("A")]);
            self.projection_sort(self.n("A"), ["S", "sort", "l"], 1, true);
        }
        self.conclusion(Bus::ProjectionGuard, key);
    }

    pub(super) fn field_prefix(&mut self, form: &str) {
        let [raw, np] = ["raw", "np"].map(|n| self.n(n));
        let (depth, cursor) = if form == "prefix-start" {
            (c(0), raw.clone())
        } else {
            let [d, cursor, domain, body, opened, z] =
                ["d", "cursor", "A", "body", "opened", "z"].map(|n| self.n(n));
            self.premise(
                0,
                Bus::FieldPrefix,
                [raw.clone(), np.clone(), d.clone(), cursor.clone()],
            );
            self.ex(cursor, PI, &[domain.clone(), body.clone()]);
            if form == "prefix-param" {
                self.lt(d.clone(), np.clone());
            } else {
                self.le(np.clone(), d.clone());
                if form == "prefix-proof" {
                    self.projection_sort(domain.clone(), ["S", "sort", "l"], 1, true);
                } else {
                    let b = expression(&mut self.s, &self.g, body.clone());
                    self.eq(b.lbr, c(0));
                }
            }
            self.ex(z.clone(), FVAR, &[d.clone(), domain]);
            let args = self.singleton(z);
            self.inst(body, args, opened.clone());
            (d + c(1), opened)
        };
        self.conclusion(Bus::FieldPrefix, [raw, np, depth, cursor]);
    }

    pub(super) fn projection_cursor(&mut self, form: &str) {
        let [id, target, params, t, args, cursor] =
            ["c", "x", "np", "t", "args", "cursor"].map(|name| self.n(name));
        let prop = self.s.flag(&self.g, "prop");
        let key = [
            id.clone(),
            target.clone(),
            params.clone(),
            prop.clone(),
            t.clone(),
        ];
        if form == "cursor-nil" {
            let [snoc, ..] = self.ea(args.clone());
            self.eq(snoc, c(0));
            self.eq(t, cursor.clone());
        } else {
            let [p, arg, init, domain, body, one] =
                ["p", "arg", "init", "A", "body", "one"].map(|name| self.n(name));
            self.array(false, args.clone(), p.clone(), arg.clone());
            let [_, _, _, index, ..] = self.ea(p.clone());
            self.ex(init.clone(), PI, &[domain.clone(), body.clone()]);
            self.premise(0, Bus::ProjCursor, key.clone().into_iter().chain([p, init]));
            if form == "cursor-param" {
                self.lt(index, params);
            } else {
                self.le(params.clone(), index.clone());
                self.ex(arg.clone(), PROJ, &[id, index - params, target]);
                if form == "cursor-proof" {
                    self.eq(prop, c(1));
                    self.projection_sort(domain, ["S", "sort", "l"], 1, true);
                } else {
                    let b = expression(&mut self.s, &self.g, body.clone());
                    let proof = self.s.and(self.g.clone(), prop);
                    self.s.eq(proof, b.lbr, c(0));
                }
            }
            let [_, one_prefix, ..] = self.ea(one.clone());
            let length = self.array(false, one.clone(), one_prefix, arg);
            self.eq(length, c(1));
            self.inst(body, one, cursor.clone());
        }
        self.conclusion(Bus::ProjCursor, key.into_iter().chain([args, cursor]));
    }

    pub(super) fn projection_result(&mut self, proof: bool) {
        let [id, target, family, t, args, params, cursor, result] =
            ["c", "x", "family", "t", "args", "np", "cursor", "T"].map(|name| self.n(name));
        self.projection_sort(family.clone(), ["S", "sort", "l"], 0, proof);
        self.premise(
            2,
            Bus::ProjCursor,
            [
                id.clone(),
                target.clone(),
                params.clone(),
                c(u32::from(proof)),
                t.clone(),
                args.clone(),
                cursor.clone(),
            ],
        );
        self.ex(cursor, PI, std::slice::from_ref(&result));
        if proof {
            self.projection_sort(
                result.clone(),
                ["S_field", "sort_field", "l_field"],
                3,
                true,
            );
        }
        self.conclusion(
            Bus::ProjResult,
            [id, target, family, t, args, params, result],
        );
    }

    pub(super) fn projection_sort(&mut self, e: E, names: [&str; 3], premise: usize, proof: bool) {
        let [ty, sort, l] = names.map(|name| self.n(name));
        self.premise(premise, Bus::Infer, [e, ty.clone()]);
        self.optional(premise + 1, Bus::Red, ty, sort.clone());
        self.ex(sort, SORT, std::slice::from_ref(&l));
        let level = level(&mut self.s, &self.g, l);
        self.eq(level.zero, c(u32::from(proof)));
    }

    pub(super) fn projection_reduction(&mut self, string: bool) -> E {
        let [e, target, major, head, args, id, ctor, index, j, np, nf, out] = [
            "e", "x", "major", "head", "args", "c", "k", "i", "j", "np", "nf", "e_prime",
        ]
        .map(|name| self.n(name));
        self.ex(e, PROJ, &[id.clone(), index.clone(), target.clone()]);
        let [_, levels, _] = self
            .ex(head.clone(), CONST, std::slice::from_ref(&ctor))
            .fields;
        let [_, _, _, arity, _] = self.la(levels);
        let family = slot(&mut self.s, &self.g, id.clone());
        self.eq(arity, family.u);
        self.eq(j.clone(), c(0));
        let [_, _, _, count, ..] = self.ea(args.clone());
        self.eq(count, np.clone() + nf.clone());
        self.premise(
            if string { 4 } else { 2 },
            Bus::IndData,
            [id.clone(), np.clone(), c(0), c(1), self.n("rec")],
        );
        if string {
            self.string_major(target, major.clone(), 0, 2);
        } else {
            self.optional(0, Bus::Red, target, major.clone());
        }
        self.premise(1, Bus::CtorData, [ctor.clone(), np.clone(), nf.clone()]);
        self.lt(index.clone(), nf);
        self.need(Bus::CtorOf, [ctor, id, j]);
        self.need(Bus::Spine, [major, head, args.clone()]);
        self.need(Bus::Get, [args, np + index, out.clone()]);
        out
    }
}
