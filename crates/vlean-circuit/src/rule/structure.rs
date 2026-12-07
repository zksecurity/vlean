use super::*;

impl Rule<'_> {
    pub(super) fn eta_fields(&mut self, nil: bool) {
        let [ind, a, fields] = ["c", "a", "fields"].map(|name| self.n(name));
        let exact = self.s.flag(&self.g, "exact");
        if nil {
            let [snoc, ..] = self.ea(fields.clone());
            self.eq(snoc, c(0));
        } else {
            let [p, proj, val] = ["p", "proj", "value"].map(|name| self.n(name));
            let [_, _, _, index, ..] = self.ea(p.clone());
            self.array(false, fields.clone(), p.clone(), val.clone());
            self.ex(proj.clone(), PROJ, &[ind.clone(), index, a.clone()]);
            self.premise(
                0,
                Bus::EtaFields,
                [ind.clone(), a.clone(), p, exact.clone()],
            );
            let gate = self.s.and(self.g.clone(), exact.clone());
            self.s.eq(gate, proj.clone(), val.clone());
            // `EtaFields` carries no mode: the comparison must hold in eager mode as well.
            self.defeq_optional(1, proj, val, c(1));
        }
        self.conclusion(Bus::EtaFields, [ind, a, fields, exact]);
    }

    fn structure_constructor(&mut self, b: E, first_premise: usize) -> E {
        let [id, ctor, head, args, params, fields] =
            ["c", "k", "head", "args", "params", "fields"].map(|name| self.n(name));
        let [_, levels, _] = self
            .ex(head.clone(), CONST, std::slice::from_ref(&ctor))
            .fields;
        self.need(Bus::Spine, [b, head, args.clone()]);
        self.need(Bus::Concat, [params.clone(), fields.clone(), args]);
        let [_, _, _, np, ..] = self.ea(params);
        let [_, _, _, nf, ..] = self.ea(fields);
        self.need(Bus::CtorOf, [ctor.clone(), id.clone(), c(0)]);
        self.premise(
            first_premise,
            Bus::IndData,
            [id, np.clone(), c(0), c(1), c(0)],
        );
        self.premise(first_premise + 1, Bus::CtorData, [ctor, np, nf]);
        levels
    }

    pub(super) fn parameter_pairs(&mut self, nil: bool) {
        let [xs, ys] = ["xs", "ys"].map(|f| self.n(f));
        if nil {
            for id in [xs.clone(), ys.clone()] {
                let [snoc, ..] = self.ea(id);
                self.eq(snoc, c(0));
            }
        } else {
            for (list, prefix, entry) in [("xs", "xp", "x"), ("ys", "yp", "y")] {
                self.array(false, self.n(list), self.n(prefix), self.n(entry));
            }
            self.premise(0, Bus::ParameterPairs, [self.n("xp"), self.n("yp")]);
            self.defeq_optional(1, self.n("x"), self.n("y"), c(0));
        }
        self.conclusion(Bus::ParameterPairs, [xs, ys]);
    }

    pub(super) fn structure_equality(&mut self, a: E, b: E, strict: E) {
        self.delta_free(a.clone(), self.n("a_head"), self.n("a_args"));
        let us = self.structure_constructor(b.clone(), 3);
        self.eq(us, self.n("us"));
        self.optional(8, Bus::Red, self.n("A"), self.n("family"));
        self.need(
            Bus::Spine,
            [
                self.n("family"),
                self.n("family_head"),
                self.n("family_params"),
            ],
        );
        self.ex(self.n("family_head"), CONST, &[self.n("c"), self.n("vs")]);
        let [_, _, _, count, _] = self.la(self.n("vs"));
        let id = self.n("c");
        let arity = slot(&mut self.s, &self.g, id).u;
        self.eq(count, arity);
        self.optional(9, Bus::LevelEqArray, self.n("us"), self.n("vs"));
        self.premise(
            10,
            Bus::ParameterPairs,
            [self.n("params"), self.n("family_params")],
        );
        let [ty_a, ty_b] = ["A", "B"].map(|name| self.n(name));
        self.premise(0, Bus::Infer, [a.clone(), ty_a.clone()]);
        self.premise(1, Bus::Infer, [b, ty_b.clone()]);
        self.defeq_optional(2, ty_a, ty_b, strict);
        self.premise(5, Bus::EtaFields, [self.n("c"), a, self.n("fields"), c(0)]);
    }

    pub(super) fn eta_major(&mut self) {
        let [a, b, ty, family, head, id, params, fields, levels] = [
            "a",
            "b",
            "A",
            "family",
            "family_head",
            "c",
            "params",
            "fields",
            "us",
        ]
        .map(|name| self.n(name));
        let ctor_levels = self.structure_constructor(b.clone(), 2);
        let [_, _, _, count, _] = self.la(levels.clone());
        let arity = slot(&mut self.s, &self.g, id.clone()).u;
        self.eq(count, arity);
        self.eq(levels.clone(), ctor_levels);
        self.ex(head.clone(), CONST, &[id.clone(), levels]);
        self.need(Bus::Spine, [family.clone(), head, params]);
        self.premise(0, Bus::Infer, [a.clone(), ty.clone()]);
        self.optional(1, Bus::Red, ty, family.clone());
        self.premise(4, Bus::EtaFields, [id, a.clone(), fields, c(1)]);
        self.premise(5, Bus::EtaData, [family]);
        self.conclusion(Bus::EtaMajor, [a, b]);
    }

    pub(super) fn eta_data(&mut self) {
        let family = self.n("family");
        self.projection_sort(family.clone(), ["S", "sort", "l"], 0, false);
        self.conclusion(Bus::EtaData, [family]);
    }
}
