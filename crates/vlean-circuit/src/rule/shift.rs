use super::*;

const BASE: u32 = 1 << 24;

impl Rule<'_> {
    // 24q+s in two base-2^24 digits. The largest low product is below 2^29.
    fn shift_count(&mut self, q: E, s: E) -> [E; 2] {
        let bits = self.s.bits::<28>(&self.g, q);
        let pack = |b: &[E]| {
            b.iter()
                .enumerate()
                .fold(c(0), |acc, (i, bit)| acc + bit.clone().scale(1 << i))
        };
        let carry = self.n("carry");
        self.lt(carry.clone(), c(24));
        let low = pack(&bits[..24]).scale(24) + s - carry.clone().scale(BASE);
        self.s.range(&self.g, low.clone());
        self.lt(low.clone(), c(BASE));
        [low, pack(&bits[24..]).scale(24) + carry]
    }

    pub(super) fn shift_reduction(&mut self, form: &str, a: E, b: E, v: E) {
        let na = self.literal_length(a.clone());
        let nb = self.literal_length(b.clone());
        let nv = self.literal_length(v.clone());
        if form == "nat-shift-left-zero" {
            self.eq(na, c(0));
            self.eq(nv, c(0));
            return;
        }
        let [lo, hi] = ["lo", "hi"].map(|s| self.n(s));
        self.product_digit(self.g.clone(), b.clone(), nb.clone(), c(0), lo.clone());
        self.product_digit(self.g.clone(), b, nb.clone(), c(1), hi.clone());
        if form == "nat-shift-right-zero" {
            self.eq(nv, c(0));
            let [bl, bh] = self.shift_count(na, c(0));
            let short = self.s.less_than(&self.g, nb, c(3));
            let short = self.s.and(self.g.clone(), short);
            self.s.le(&short, bh.clone(), hi.clone());
            let equal = self.s.is_zero(&short, bh - hi);
            let same = self.s.and(short, equal);
            self.s.le(&same, bl, lo);
            return;
        }
        self.le(nb, c(2));
        let [q, s] = ["q", "s"].map(|s| self.n(s));
        self.lt(s.clone(), c(24));
        let [bl, bh] = self.shift_count(q.clone(), s.clone());
        self.eq(lo, bl);
        self.eq(hi, bh);
        let right = form == "nat-shift-right";
        let end = if right {
            self.lt(q.clone(), na.clone());
            na - q.clone()
        } else {
            let words = self.n("words");
            self.need(Bus::NatWords, [a.clone(), words.clone()]);
            self.le(words.clone(), c(vlean_hash::NAT_MAX_WORDS));
            self.lt(q.clone(), c(1 << 26));
            let mid = self.s.less_than(&self.g, c(7), s.clone());
            let high = self.s.less_than(&self.g, c(15), s.clone());
            self.le(
                words.scale(8) + q.clone().scale(3) + mid + high + c(1),
                c(vlean_hash::NAT_MAX_WORDS * 8),
            );
            na + q.clone() + c(1)
        };
        self.le(nv, end.clone());
        self.need(Bus::NatShift, [a, v, q, s, c(right as u32), end]);
    }

    pub(super) fn natural_shift(&mut self, form: &str) {
        let [a, v, q, s] = ["a", "v", "q", "s"].map(|k| self.n(k));
        let na = self.literal_length(a.clone());
        let nv = self.literal_length(v.clone());
        self.lt(s.clone(), c(24));
        let right = form == "shift-right";
        let (dir, end) = if form == "shift-nil" {
            let dir = self.n("dir");
            self.s.boolean(self.g.clone(), dir.clone());
            (dir, c(0))
        } else {
            let [i, da, db, dv] = ["i", "da", "db", "dv"].map(|k| self.n(k));
            let dir = c(right as u32);
            self.need(
                Bus::NatShift,
                [
                    a.clone(),
                    v.clone(),
                    q.clone(),
                    s.clone(),
                    dir.clone(),
                    i.clone(),
                ],
            );
            self.product_digit(self.g.clone(), v.clone(), nv, i.clone(), dv.clone());
            if right {
                let j = i.clone() + q.clone();
                self.lt(j.clone(), na.clone());
                self.product_digit(self.g.clone(), a.clone(), na.clone(), j.clone(), da.clone());
                self.product_digit(self.g.clone(), a.clone(), na, j + c(1), db.clone());
            } else {
                let before = self.s.less_than(&self.g, i.clone(), q.clone());
                let prior = self.s.and(self.g.clone(), before);
                self.s.eq(prior.clone(), da.clone(), c(0));
                let j = i.clone() - q.clone();
                self.product_digit(
                    self.g.clone() - prior,
                    a.clone(),
                    na.clone(),
                    j.clone(),
                    da.clone(),
                );
                let has_prev = self.s.less_than(&self.g, q.clone(), i.clone());
                let prev = self.s.and(self.g.clone(), has_prev);
                self.s.eq(self.g.clone() - prev.clone(), db.clone(), c(0));
                self.product_digit(prev, a.clone(), na, j - c(1), db.clone());
            }
            let mut scale = c(0);
            let mut complement = c(0);
            for k in 0..24 {
                let bit = self.s.is_zero(&self.g, s.clone() - c(k));
                scale = scale + bit.clone().scale(1 << k);
                complement = complement + bit.scale(1 << (24 - k));
            }
            let (split, other) = if right {
                (scale, complement)
            } else {
                (complement, scale)
            };
            let [al, ah, bl, bh] = ["al", "ah", "bl", "bh"].map(|k| self.n(k));
            for (digit, low, high) in [(da, al.clone(), ah.clone()), (db, bl.clone(), bh.clone())] {
                self.lt(low.clone(), split.clone());
                self.lt(high.clone(), other.clone());
                let top = self.s.and(split.clone(), high);
                self.eq(digit, low + top);
            }
            let out = if right {
                self.s.and(other, bl) + ah
            } else {
                self.s.and(other, al) + bh
            };
            self.eq(dv, out);
            (dir, i + c(1))
        };
        self.give(Bus::NatShift, [a, v, q, s, dir, end]);
    }
}
