use super::*;

impl Rule<'_> {
    pub(super) fn quotient_admission(&mut self, index: usize) {
        self.point_admission();
        let package = vlean_hash::quotient::package();
        let eq = self.n("eq");
        let equality = slot(&mut self.s, &self.g, eq.clone());
        self.eq(equality.kind, c(IND));
        self.need(
            Bus::Address,
            std::iter::once(eq.clone()).chain(package.eq.map(E::constant)),
        );
        self.need(
            Bus::ExprHash,
            std::iter::once(equality.ty.clone()).chain(package.eq_ty.map(E::constant)),
        );
        self.premise(0, Bus::ConstType, [eq, c(1), equality.ty]);
        if index == 2 {
            let id = self.n("k");
            let ctor = slot(&mut self.s, &self.g, id.clone());
            let mk = &package.members[1];
            self.eq(ctor.kind, c(QUOT + 1));
            self.need(
                Bus::Address,
                std::iter::once(id.clone()).chain(mk.hashes.address.map(E::constant)),
            );
            self.premise(2, Bus::ConstType, [id, c(mk.universes as u32), ctor.ty]);
        }

        let id = self.n("c");
        let member = &package.members[index];
        let s = slot(&mut self.s, &self.g, id.clone());
        self.eq(s.kind, c(QUOT + index as u32));
        self.eq(s.u.clone(), c(member.universes as u32));
        self.eq(s.rank, self.rank.clone());
        self.s
            .digest_eq(&self.g, &s.name, &member.name.map(E::constant));
        self.need(
            Bus::ExprHash,
            std::iter::once(s.ty.clone()).chain(member.ty.map(E::constant)),
        );
        self.premise(1, Bus::Check, [s.ty.clone(), self.n("S")]);
        let ty = expression(&mut self.s, &self.g, s.ty.clone());
        let empty = crate::axiom::empty();
        for ax in [s.ax, ty.ax] {
            let (_, _, d) = crate::axiom::set(&mut self.s, ax, &self.g);
            self.s.digest_eq(&self.g, &d, &empty.map(E::constant));
        }
        let addr = member.hashes.address.map(E::constant);
        self.s.digest_eq(&self.g, &s.address, &addr);
        self.give(Bus::Address, std::iter::once(id.clone()).chain(addr));
        let core = vlean_hash::core(&member.hashes.address, &member.hashes.info, &empty);
        self.give(
            Bus::ExportCore,
            std::iter::once(id.clone()).chain(core.map(E::constant)),
        );
        self.conclusion(Bus::ConstType, [id.clone(), s.u, s.ty]);
        self.conclusion(Bus::Admitted, [id]);
    }

    pub(super) fn quotient_reduction(&mut self, lift: bool) -> E {
        let rec = if lift { 2 } else { 3 };
        for (i, slot_key, head_key, index) in [(0, "c", "head", rec), (1, "k", "ctor_head", 1)] {
            let id = self.n(slot_key);
            let levels = self
                .ex(self.n(head_key), CONST, std::slice::from_ref(&id))
                .fields[1]
                .clone();
            if i == 1 {
                self.eq(levels, self.n("vs"));
            } else if lift {
                let [snoc, prefix, ..] = self.la(levels);
                self.eq(snoc, c(1));
                self.eq(prefix, self.n("first"));
            } else {
                self.eq(levels, self.n("first"));
            }

            let s = slot(&mut self.s, &self.g, id.clone());
            self.eq(s.kind, c(QUOT + index as u32));
            let member = &vlean_hash::quotient::package().members[index];
            self.need(
                Bus::Address,
                std::iter::once(id.clone()).chain(member.hashes.address.map(E::constant)),
            );
            self.premise(i, Bus::ConstType, [id, c(member.universes as u32), s.ty]);
        }
        let [_, _, u, len, _] = self.la(self.n("first"));
        if lift {
            let check = self.s.flag(&self.g, "check_rep");
            let active = self.s.and(self.g.clone(), check.clone());
            let positive = self.s.and(self.g.clone(), c(1) - check);
            self.s.lookup(Bus::Pos, [u], positive);
            self.premise_when(6, Bus::Check, [self.n("x"), self.n("rep_type")], active);
            self.defeq_optional(7, self.n("rep_type"), self.n("alpha"), c(0));
        }
        self.eq(len, c(1));
        self.optional(5, Bus::LevelEqArray, self.n("first"), self.n("vs"));
        for (position, left, right) in
            [(0, "alpha", "ctor_alpha"), (1, "relation", "ctor_relation")]
        {
            self.need(Bus::Get, [self.n("prefix"), c(position), self.n(left)]);
            self.need(Bus::Get, [self.n("ctor_args"), c(position), self.n(right)]);
            // `Red` facts carry no mode: the comparison must hold in eager mode as well.
            self.defeq_optional(3 + position as usize, self.n(left), self.n(right), c(1));
        }
        self.need(Bus::Spine, [self.n("e"), self.n("head"), self.n("args")]);
        let [_, _, _, len, ..] = self.ea(self.n("prefix"));
        self.eq(len, c(if lift { 5 } else { 4 }));
        self.array(false, self.n("through"), self.n("prefix"), self.n("major"));
        self.need(
            Bus::Concat,
            [self.n("through"), self.n("tail"), self.n("args")],
        );
        self.need(Bus::Get, [self.n("prefix"), c(3), self.n("function")]);
        self.optional(2, Bus::Red, self.n("major"), self.n("mk"));
        self.need(
            Bus::Spine,
            [self.n("mk"), self.n("ctor_head"), self.n("ctor_args")],
        );
        let [_, _, _, len, ..] = self.ea(self.n("ctor_args"));
        self.eq(len, c(3));
        self.need(Bus::Get, [self.n("ctor_args"), c(2), self.n("x")]);
        self.ex(self.n("fx"), APP, &[self.n("function"), self.n("x")]);
        self.need(Bus::Apps, [self.n("fx"), self.n("tail"), self.n("e_prime")]);
        self.n("e_prime")
    }
}
