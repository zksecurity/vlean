use super::*;

impl Rule<'_> {
    pub(super) fn peel_args(&mut self, form: &str) {
        let [t, args] = ["t", "args"].map(|key| self.n(key));
        let (mode, out) = if form == "start" {
            let [snoc, ..] = self.ea(args.clone());
            self.eq(snoc, c(0));
            (self.s.flag(&self.g, "checked"), t.clone())
        } else {
            let mode = c(u32::from(form == "checked"));
            let [p, x, cursor, a, b, one, opened] =
                ["p", "x", "cursor", "A", "body", "args_one", "opened"].map(|key| self.n(key));
            self.array(false, args.clone(), p.clone(), x.clone());
            self.premise(
                0,
                Bus::PeelArgs,
                [mode.clone(), t.clone(), p, cursor.clone()],
            );
            self.ex(cursor, PI, &[a.clone(), b.clone()]);
            if form == "checked" {
                self.premise(1, Bus::Check, [x.clone(), self.n("T")]);
                self.defeq_optional(2, self.n("T"), a, c(0));
            }
            let [_, _, entry, len, ..] = self.ea(one.clone());
            self.eq(len, c(1));
            self.eq(entry, x);
            self.inst(b, one, opened.clone());
            (mode, opened)
        };
        self.conclusion(Bus::PeelArgs, [mode, t, args, out]);
    }

    pub(super) fn iota_certificate(&mut self, indexed: bool) {
        let key = [
            "r",
            "us",
            "before_major",
            "k",
            "family_slot",
            "ctor_levels",
            "ctor_prefix",
            "ctor_args",
            "indices",
            "ctor_rank",
        ]
        .map(|f| self.n(f));
        let [r, us, before, k, parent, ctor_levels, prefix, args, indices, ctor_rank] = key.clone();
        let rec = slot(&mut self.s, &self.g, r);
        self.need(Bus::LInst, [rec.ty, us, self.n("rec_instance")]);
        self.premise(
            1,
            Bus::PeelArgs,
            [c(0), self.n("rec_instance"), before, self.n("major_pi")],
        );
        self.ex(self.n("major_pi"), PI, &[self.n("domain")]);
        self.need(
            Bus::Spine,
            [
                self.n("domain"),
                self.n("domain_head"),
                self.n("domain_args"),
            ],
        );
        self.ex(self.n("domain_head"), CONST, &[parent, self.n("vs")]);
        self.need(
            Bus::Concat,
            [
                self.n("params"),
                self.n("domain_indices"),
                self.n("domain_args"),
            ],
        );
        self.optional(2, Bus::LevelEqArray, ctor_levels, self.n("vs"));
        self.premise(3, Bus::ParameterPairs, [prefix.clone(), self.n("params")]);
        let ctor = slot(&mut self.s, &self.g, k.clone());
        let [_, _, _, arity, _] = self.la(self.n("vs"));
        let q = self.premise(0, Bus::ConstType, [k, arity, ctor.ty.clone()]);
        self.eq(q, ctor_rank);
        self.need(Bus::LInst, [ctor.ty, self.n("vs"), self.n("ctor_instance")]);
        self.premise(
            4,
            Bus::PeelArgs,
            [c(1), self.n("ctor_instance"), args, self.n("residual")],
        );
        let [nonempty, ..] = self.ea(indices.clone());
        self.eq(nonempty, c(u32::from(indexed)));
        if indexed {
            self.need(
                Bus::Spine,
                [
                    self.n("residual"),
                    self.n("residual_head"),
                    self.n("residual_args"),
                ],
            );
            self.need(
                Bus::Concat,
                [
                    self.n("residual_params"),
                    self.n("residual_indices"),
                    self.n("residual_args"),
                ],
            );
            let prefix_len = self.ea(prefix)[3].clone();
            let residual_len = self.ea(self.n("residual_params"))[3].clone();
            self.eq(prefix_len, residual_len);
            self.premise(
                5,
                Bus::ParameterPairs,
                [self.n("residual_indices"), indices],
            );
        }
        self.conclusion(Bus::IotaCertificate, key);
    }
}
