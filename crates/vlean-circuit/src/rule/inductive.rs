use super::*;

impl Rule<'_> {
    pub(super) fn empty_admission(&mut self) {
        let (id, rec_id) = (self.n("c"), self.n("r"));
        let (ind, rec, major, result) = self.inductive_header(&id, &rec_id);
        self.recursor_result(result, major, c(0));

        let ty = self.s.record(Bus::ExprHash, ind.ty.clone(), &self.g);
        let spec = self.s.tagged(
            &self.g,
            tag::IND_SPEC,
            &[c(0)],
            &[ind.name.clone(), ty.clone()],
        );
        let rec_ty = self.s.record(Bus::ExprHash, rec.ty.clone(), &self.g);
        self.publish_inductive((id, ind, ty), (rec_id, rec, rec_ty), spec, c(0), c(0));
    }

    // Checks the declarations and the first (motive) binder of a large recursor.
    fn inductive_header(&mut self, id: &E, rec_id: &E) -> (Slot, Slot, E, E) {
        let ind = slot(&mut self.s, &self.g, id.clone());
        let rec = slot(&mut self.s, &self.g, rec_id.clone());
        self.eq(ind.kind.clone(), c(IND));
        self.eq(rec.kind.clone(), c(REC));
        self.eq(rec.u.clone(), ind.u.clone() + c(1));
        self.ex(ind.ty.clone(), SORT, &[]);

        let [motive, result, _] = self.ex(rec.ty.clone(), PI, &[]).fields;
        let [major, sort, _] = self.ex(motive, PI, &[]).fields;
        self.inductive_const(major.clone(), id, ind.u.clone(), 1);
        let [universe, ..] = self.ex(sort, SORT, &[]).fields;
        self.lev(universe, PARAM, &[c(0)]);
        let rec_name = self.s.tagged(
            &self.g,
            tag::NAME_STR,
            &[c(3), c('r' as u32), c('e' as u32), c('c' as u32)],
            std::slice::from_ref(&ind.name),
        );
        self.s.digest_eq(&self.g, &rec.name, &rec_name);
        (ind, rec, major, result)
    }

    fn inductive_const(&mut self, expr: E, id: &E, u: E, start: u32) -> E {
        let levels = self.ex(expr, CONST, std::slice::from_ref(id)).fields[1].clone();
        let [_, _, _, len, _] = self.la(levels.clone());
        self.eq(len, u);
        self.need(Bus::LevelParams, [levels.clone(), c(start)]);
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
        (rec_id, rec, rec_chain): (E, Slot, D),
        spec: D,
        minors: E,
        recursive: E,
    ) -> D {
        let block = self.s.tagged(
            &self.g,
            tag::ADDR_BLOCK,
            &[ind.u.clone(), c(0), c(1)],
            &[spec],
        );
        let ind_info = self.s.tagged(
            &self.g,
            tag::INFO_IND,
            &[ind.u.clone(), c(0), c(0), minors.clone(), recursive],
            &[ty],
        );
        let rec_info = self.s.tagged(
            &self.g,
            tag::INFO_REC,
            &[
                rec.u.clone(),
                c(0),
                c(0),
                c(1),
                minors.clone(),
                c(0),
                minors,
            ],
            &[rec_chain],
        );
        self.publish_inductive_member(id, ind, 0, c(0), &block, ind_info);
        self.publish_inductive_member(rec_id, rec, 2, c(0), &block, rec_info);
        block
    }

    fn publish_inductive_member(
        &mut self,
        id: E,
        slot: Slot,
        role: u32,
        index: E,
        block: &D,
        info: D,
    ) {
        self.eq(slot.rank, self.rank.clone());
        self.eq(slot.has_value, c(0));
        let empty = crate::axiom::empty().map(E::constant);
        let [_, _, a, b, d, e, f, h, i, j] = self.s.record(Bus::AxiomSet, slot.ax, &self.g);
        self.s.digest_eq(&self.g, &[a, b, d, e, f, h, i, j], &empty);
        let address = self.s.tagged(
            &self.g,
            tag::ADDR_MEMBER,
            &[c(role), c(0), index],
            std::slice::from_ref(block),
        );
        self.s.digest_eq(&self.g, &address, &slot.address);
        self.give(
            Bus::Address,
            std::iter::once(id.clone()).chain(address.clone()),
        );
        let core = self
            .s
            .tagged(&self.g, tag::CORE, &[], &[address, info, empty]);
        self.give(Bus::ExportCore, std::iter::once(id.clone()).chain(core));
        self.conclusion(Bus::Admitted, [id.clone()]);
        self.conclusion(Bus::ConstType, [id, slot.u, slot.ty]);
    }
}
