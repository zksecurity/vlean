use super::*;
use num_bigint::BigUint;

fn limb_fields(a: u64, b: u64, u: u64, carry: u64) -> [(&'static str, u64); 7] {
    let (al, ah) = (a % 4096, a / 4096);
    let (bl, bh) = (b % 4096, b / 4096);
    let cross = al * bh + ah * bl;
    let bridge = (u + carry + al * bl + 4096 * (cross % 4096)) >> 24;
    [
        ("al", al),
        ("ah", ah),
        ("bl", bl),
        ("bh", bh),
        ("cross_lo", cross % 4096),
        ("cross_hi", cross / 4096),
        ("bridge", bridge),
    ]
}

impl Recording {
    pub(super) fn record_product(&mut self, tc: &mut TypeChecker<'_>, a: E, b: E, v: E) -> R<()> {
        let [a_id, b_id, v_id] = [a, b, v].map(|x| match tc.env.store.node(x) {
            ExprNode::NatLit(id) => id,
            _ => unreachable!(),
        });
        let [ad, bd, vd] = [a_id, b_id, v_id].map(|id| tc.env.store.nat_digits(id));
        let mut fields = vec![("a", a as u64), ("b", b as u64), ("v", v as u64)];
        let digit = |ds: &[u32], i: usize| u64::from(ds.get(i).copied().unwrap_or(0));
        if ad.len().max(bd.len()).max(vd.len()) <= 1 {
            let (da, db) = (digit(&ad, 0), digit(&bd, 0));
            fields.extend([("da", da), ("db", db), ("dv", digit(&vd, 0))]);
            fields.extend(limb_fields(da, db, 0, 0));
            return self.provide_structural(tc, "nat-product-small", &fields);
        }
        let swap = ad.len() > bd.len();
        let (outer, inner, digits, bs, multiplier) = if swap {
            (b, a, bd, ad, a_id)
        } else {
            (a, b, ad, bd, b_id)
        };
        let mut value = BigUint::default();
        let mut acc = tc.env.store.nat_lit(value.clone());
        self.provide_structural(
            tc,
            "nat-product-start",
            &[
                ("a", outer as u64),
                ("b", inner as u64),
                ("i", digits.len() as u64),
                ("v", acc as u64),
            ],
        )?;
        let mut prev = vec![];
        for (i, &d) in digits.iter().enumerate().rev() {
            let da = u64::from(d);
            value = (value << 24) + &tc.env.store.nats[multiplier as usize] * d;
            let out = tc.env.store.nat_lit(value.clone());
            let ExprNode::NatLit(id) = tc.env.store.node(out) else {
                unreachable!()
            };
            let ds = tc.env.store.nat_digits(id);
            let common = [
                ("b", inner as u64),
                ("u", acc as u64),
                ("v", out as u64),
                ("da", da),
            ];
            self.provide_structural(tc, "nat-product-inner-start", &common)?;
            let mut carry = 0;
            for j in 0..(prev.len() + 1).max(bs.len()).max(ds.len()) {
                let db = digit(&bs, j);
                let du = j.checked_sub(1).map_or(0, |k| digit(&prev, k));
                let next = (da * db + du + carry) >> 24;
                let mut row = common.to_vec();
                row.extend([
                    ("j", j as u64),
                    ("du", du),
                    ("db", db),
                    ("dv", digit(&ds, j)),
                    ("carry", carry),
                    ("next", next),
                ]);
                row.extend(limb_fields(da, db, du, carry));
                self.provide_structural(tc, "nat-product-inner-step", &row)?;
                carry = next;
            }
            let mut row = common.to_vec();
            row.extend([("a", outer as u64), ("i", i as u64)]);
            self.provide_structural(tc, "nat-product-step", &row)?;
            acc = out;
            prev = ds;
        }
        fields.push(("swap", swap as u64));
        self.provide_structural(tc, "nat-product-complete", &fields)
    }
}

impl Recording {
    pub(super) fn record_power(
        &mut self,
        tc: &mut TypeChecker<'_>,
        a: E,
        id: u32,
        k: u32,
    ) -> R<()> {
        let base = tc.env.store.nats[id as usize].clone();
        let mut value = BigUint::from(1u32);
        let mut u = tc.env.store.nat_lit(value.clone());
        self.provide_structural(tc, "nat-power-zero", &[("a", a as u64), ("v", u as u64)])?;
        let mut prev = 0u32;
        for i in (0..32 - k.leading_zeros()).rev() {
            let prefix = k >> i;
            let odd = prefix & 1 != 0;
            value = &value * &value;
            let sq = tc.env.store.nat_lit(value.clone());
            self.record_product(tc, u, u, sq)?;
            let mut fields = vec![
                ("a", a as u64),
                ("u", u as u64),
                ("lo", u64::from(prefix & 0xffffff)),
                ("hi", u64::from(prefix >> 24)),
                ("prev_lo", u64::from(prev & 0xffffff)),
                ("prev_hi", u64::from(prev >> 24)),
                ("carry", u64::from((prev >> 23) & 1)),
            ];
            u = if odd {
                value *= &base;
                let out = tc.env.store.nat_lit(value.clone());
                self.record_product(tc, sq, a, out)?;
                fields.push(("sq", sq as u64));
                out
            } else {
                sq
            };
            fields.push(("v", u as u64));
            self.provide_structural(
                tc,
                if odd {
                    "nat-power-odd"
                } else {
                    "nat-power-even"
                },
                &fields,
            )?;
            prev = prefix;
        }
        Ok(())
    }
}
