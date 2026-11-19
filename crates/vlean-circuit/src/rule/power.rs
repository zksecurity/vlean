use super::*;

fn pack(bits: &[E]) -> E {
    bits.iter()
        .enumerate()
        .fold(c(0), |v, (i, b)| v + b.clone().scale(1 << i))
}

impl Rule<'_> {
    pub(super) fn natural_power(&mut self, form: &str) {
        let [a, v] = ["a", "v"].map(|k| self.n(k));
        let (lo, hi) = if form == "power-zero" {
            self.literal_length(a.clone());
            let len = self.literal_length(v.clone());
            self.eq(len, c(1));
            self.need(Bus::NatDigit, [v.clone(), c(0), c(1)]);
            (c(0), c(0))
        } else {
            let [lo, hi, p, q, carry, u] =
                ["lo", "hi", "prev_lo", "prev_hi", "carry", "u"].map(|s| self.n(s));
            for x in [&lo, &p] {
                self.lt(x.clone(), c(1 << 24));
            }
            for x in [&hi, &q] {
                self.lt(x.clone(), c(256));
            }
            self.s.boolean(self.g.clone(), carry.clone());
            let odd = form == "power-odd";
            self.eq(
                p.clone().scale(2) + c(odd as u32),
                lo.clone() + carry.clone().scale(1 << 24),
            );
            self.eq(q.clone().scale(2) + carry, hi.clone());
            self.lt(c(0), lo.clone() + hi.clone());
            self.need(Bus::NatPower, [a.clone(), p, q, u.clone()]);
            let sq = if odd { self.n("sq") } else { v.clone() };
            self.need(Bus::NatProduct, [u.clone(), u, sq.clone()]);
            if odd {
                self.need(Bus::NatProduct, [sq, a.clone(), v.clone()]);
            }
            (lo, hi)
        };
        self.give(Bus::NatPower, [a, lo, hi, v]);
    }

    pub(super) fn power_reduction(&mut self, form: &str, a: E, b: E, v: E) {
        let [lo, hi] = ["lo", "hi"].map(|s| self.n(s));
        let nb = self.literal_length(b.clone());
        self.le(nb.clone(), c(2));
        self.product_digit(self.g.clone(), b.clone(), nb.clone(), c(0), lo.clone());
        self.product_digit(self.g.clone(), b, nb.clone(), c(1), hi.clone());
        self.lt(hi.clone(), c(256));
        if form == "nat-pow-base" {
            let da = self.n("da");
            let na = self.literal_length(a.clone());
            self.le(na.clone(), c(1));
            self.product_digit(self.g.clone(), a.clone(), na, c(0), da.clone());
            self.le(da, c(1));
            let zero = self.s.is_zero(&self.g, nb);
            let zero = self.s.and(self.g.clone(), zero);
            let nv = self.literal_length(v.clone());
            self.s.eq(zero.clone(), nv, c(1));
            self.s
                .lookup(Bus::NatDigit, [v.clone(), c(0), c(1)], zero.clone());
            self.s.eq(self.g.clone() - zero, v, a);
        } else {
            let w = self.n("words");
            self.need(Bus::NatWords, [a.clone(), w.clone()]);
            self.le(hi.clone(), c(1));
            let w = self.s.bits::<27>(&self.g, w);
            let k = self.s.bits::<24>(&self.g, lo.clone());
            let (wl, wh) = (pack(&w[..12]), pack(&w[12..]));
            let (kl, kh) = (pack(&k[..12]), pack(&k[12..]) + hi.clone().scale(4096));
            let low = self.s.and(wl.clone(), kl.clone());
            let cross = self.s.and(wl, kh.clone()) + self.s.and(wh.clone(), kl);
            let high = self.s.and(wh, kh);
            self.le(cross.clone(), c(4096));
            self.le(high.clone(), c(1));
            self.le(
                low + cross.scale(4096) + high.scale(1 << 24),
                c(vlean_hash::NAT_MAX_WORDS),
            );
            self.need(Bus::NatPower, [a, lo, hi, v]);
        }
    }
}
