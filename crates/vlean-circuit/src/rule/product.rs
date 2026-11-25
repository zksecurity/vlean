use super::*;

const HALF: u32 = 1 << 12;
const BASE: u32 = HALF * HALF;

impl Rule<'_> {
    pub(super) fn literal_length(&mut self, id: E) -> E {
        self.need(Bus::LiteralValid, [id.clone()]);
        self.ex(id, NAT, &[]).fields[0].clone()
    }

    // Both index and length are bounded on enabled rows.
    pub(super) fn product_digit(&mut self, gate: E, id: E, len: E, index: E, digit: E) {
        let present = self.s.less_than(&gate, index.clone(), len);
        let read = self.s.and(gate.clone(), present);
        self.s
            .lookup(Bus::NatDigit, [id, index, digit.clone()], read.clone());
        self.s.eq(gate - read, digit, c(0));
    }

    fn multiply_limb(&mut self, u: E, carry: E, next: E) {
        let [al, ah, bl, bh, lo, hi, bridge] =
            ["al", "ah", "bl", "bh", "cross_lo", "cross_hi", "bridge"].map(|s| self.n(s));
        for part in [&al, &ah, &bl, &bh, &lo] {
            self.lt(part.clone(), c(HALF));
        }
        self.lt(hi.clone(), c(2 * HALF));
        self.lt(bridge.clone(), c(4));
        for value in [&carry, &next] {
            self.lt(value.clone(), c(BASE));
        }
        self.eq(self.n("da"), al.clone() + ah.clone().scale(HALF));
        self.eq(self.n("db"), bl.clone() + bh.clone().scale(HALF));
        let cross1 = self.s.and(al.clone(), bh.clone());
        let cross2 = self.s.and(ah.clone(), bl.clone());
        self.eq(cross1 + cross2, lo.clone() + hi.clone().scale(HALF));
        let low = self.s.and(al, bl);
        let high = self.s.and(ah, bh);
        self.eq(
            u + carry + low + lo.scale(HALF),
            self.n("dv") + bridge.clone().scale(BASE),
        );
        self.eq(next, high + hi + bridge);
    }

    pub(super) fn natural_product(&mut self, form: &str) {
        let [b, v] = ["b", "v"].map(|s| self.n(s));
        let nb = self.literal_length(b.clone());
        let nv = self.literal_length(v.clone());
        match form {
            "product-small" => {
                let a = self.n("a");
                let na = self.literal_length(a.clone());
                for (id, len, field) in [
                    (a.clone(), na, "da"),
                    (b.clone(), nb, "db"),
                    (v.clone(), nv, "dv"),
                ] {
                    self.le(len.clone(), c(1));
                    self.product_digit(self.g.clone(), id, len, c(0), self.n(field));
                }
                self.multiply_limb(c(0), c(0), c(0));
                self.give(Bus::NatProduct, [a, b, v]);
            }
            "product-complete" => {
                let a = self.n("a");
                self.literal_length(a.clone());
                let swap = self.n("swap");
                self.s.boolean(self.g.clone(), swap.clone());
                let swapped = self.s.and(self.g.clone(), swap);
                self.s.lookup(
                    Bus::NatProductPrefix,
                    [a.clone(), b.clone(), c(0), v.clone()],
                    self.g.clone() - swapped.clone(),
                );
                self.s.lookup(
                    Bus::NatProductPrefix,
                    [b.clone(), a.clone(), c(0), v.clone()],
                    swapped,
                );
                self.give(Bus::NatProduct, [a, b, v]);
            }
            "product-start" | "product-step" => {
                let [a, i] = ["a", "i"].map(|s| self.n(s));
                let na = self.literal_length(a.clone());
                if form == "product-start" {
                    self.eq(i.clone(), na);
                    self.eq(nv, c(0));
                } else {
                    let [u, da] = ["u", "da"].map(|s| self.n(s));
                    let nu = self.literal_length(u.clone());
                    self.lt(i.clone(), na);
                    self.need(Bus::NatDigit, [a.clone(), i.clone(), da.clone()]);
                    self.need(
                        Bus::NatProductPrefix,
                        [a.clone(), b.clone(), i.clone() + c(1), u.clone()],
                    );
                    let first = self.s.product_step_maximum(&self.g, nu + c(1), nb);
                    let end = self.s.product_step_maximum(&self.g, first, nv);
                    self.need(
                        Bus::NatProductInner,
                        [b.clone(), u, v.clone(), da, end, c(0)],
                    );
                }
                self.give(Bus::NatProductPrefix, [a, b, i, v]);
            }
            "product-inner-start" | "product-inner-step" => {
                let [u, da] = ["u", "da"].map(|s| self.n(s));
                let nu = self.literal_length(u.clone());
                self.lt(da.clone(), c(BASE));
                let (end, next) = if form == "product-inner-start" {
                    (c(0), c(0))
                } else {
                    let [j, carry, next, du, db, dv] =
                        ["j", "carry", "next", "du", "db", "dv"].map(|s| self.n(s));
                    self.need(
                        Bus::NatProductInner,
                        [
                            b.clone(),
                            u.clone(),
                            v.clone(),
                            da.clone(),
                            j.clone(),
                            carry.clone(),
                        ],
                    );
                    let first = self.s.is_zero(&self.g, j.clone());
                    let first = self.s.and(self.g.clone(), first);
                    self.s.eq(first.clone(), du.clone(), c(0));
                    self.product_digit(
                        self.g.clone() - first,
                        u.clone(),
                        nu,
                        j.clone() - c(1),
                        du.clone(),
                    );
                    self.product_digit(self.g.clone(), b.clone(), nb, j.clone(), db);
                    self.product_digit(self.g.clone(), v.clone(), nv, j.clone(), dv);
                    self.multiply_limb(du, carry, next.clone());
                    (j + c(1), next)
                };
                self.give(Bus::NatProductInner, [b, u, v, da, end, next]);
            }
            _ => unreachable!(),
        }
    }
}
