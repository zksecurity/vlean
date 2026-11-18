use super::*;

impl Rule<'_> {
    pub(super) fn natural_addition(&mut self, nil: bool) {
        let ids = ["a", "b", "sum"].map(|name| self.n(name));
        let counts = ids
            .clone()
            .map(|id| self.ex(id, NAT, &[]).fields[0].clone());
        let (end, next) = if nil {
            (c(0), c(0))
        } else {
            let index = self.n("i");
            let carry = self.s.flag(&self.g, "carry");
            let next = self.s.flag(&self.g, "next");
            self.need(
                Bus::NatAdd,
                ids.clone()
                    .into_iter()
                    .chain([index.clone(), carry.clone()]),
            );
            let [da, db, ds] = ["da", "db", "ds"].map(|name| self.n(name));
            for ((id, count), digit) in
                ids.clone()
                    .into_iter()
                    .zip(counts)
                    .zip([da.clone(), db.clone(), ds.clone()])
            {
                let present = self.s.less_than(&self.g, index.clone(), count);
                let active = self.s.and(self.g.clone(), present);
                self.s.lookup(
                    Bus::NatDigit,
                    [id, index.clone(), digit.clone()],
                    active.clone(),
                );
                self.s.eq(self.g.clone() - active, digit, c(0));
            }
            self.eq(
                da + db + carry,
                ds + next.clone().scale(1 << vlean_hash::NAT_BASE_BITS),
            );
            (index + c(1), next)
        };
        self.give(Bus::NatAdd, ids.into_iter().chain([end, next]));
    }

    pub(super) fn natural_reduction(&mut self) -> E {
        let [e, out, app, op, a, b, left, right, id, ty] =
            ["e", "e_prime", "f", "op", "a", "b", "A", "B", "c", "t"].map(|name| self.n(name));
        self.ex(e, APP, &[app.clone(), b.clone()]);
        self.ex(app, APP, &[op.clone(), a.clone()]);
        let [_, us, _] = self.ex(op, CONST, std::slice::from_ref(&id)).fields;
        let [seq, ..] = self.la(us);
        self.eq(seq, c(0));
        self.need(
            Bus::Address,
            std::iter::once(id.clone()).chain(vlean_hash::nat_add_address().map(E::constant)),
        );
        self.premise(2, Bus::ConstType, [id, c(0), ty]);
        self.optional(0, Bus::Red, a, left.clone());
        self.optional(1, Bus::Red, b, right.clone());
        let ids = [left, right, out.clone()];
        let counts = ids.clone().map(|id| {
            self.need(Bus::LiteralValid, [id.clone()]);
            self.ex(id, NAT, &[]).fields[0].clone()
        });
        let input = self
            .s
            .maximum(&self.g, counts[0].clone(), counts[1].clone());
        let length = self.s.maximum(&self.g, input, counts[2].clone());
        self.need(Bus::NatAdd, ids.into_iter().chain([length, c(0)]));
        out
    }
}
