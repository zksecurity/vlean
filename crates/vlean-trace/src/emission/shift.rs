use super::*;

impl Recording {
    pub(super) fn record_shift(
        &mut self,
        tc: &TypeChecker<'_>,
        ids: [E; 3],
        right: bool,
    ) -> R<(&'static str, Vec<(&'static str, u64)>)> {
        let [a, amount, out] = ids.map(|e| match tc.env.store.node(e) {
            ExprNode::NatLit(id) => tc.env.store.nat_digits(id),
            _ => unreachable!(),
        });
        let [left, _, result] = ids;
        let base = 1 << 24;
        if a.is_empty() && !right {
            return Ok(("red-nat-shift-left-zero", vec![]));
        }
        let lo = u64::from(amount.first().copied().unwrap_or(0));
        let hi = u64::from(amount.get(1).copied().unwrap_or(0));
        let k = lo + base * hi;
        let mut fields = vec![("lo", lo), ("hi", hi)];
        let len = a.len() as u64;
        if right && (amount.len() > 2 || k >= 24 * len) {
            fields.push(("carry", 24 * (len % base) / base));
            return Ok(("red-nat-shift-right-zero", fields));
        }
        let (q, s) = (k / 24, k % 24);
        fields.extend([("q", q), ("s", s), ("carry", (24 * (q % base) + s) / base)]);
        if !right {
            fields.push(("words", vlean_hash::nat_words(&a)));
        }
        let inputs = [("a", left as u64), ("v", result as u64), ("q", q), ("s", s)];
        let mut nil = inputs.to_vec();
        nil.push(("dir", u64::from(right)));
        self.provide_structural(tc, "nat-shift-nil", &nil)?;
        let at =
            |i: Option<u64>| u64::from(i.and_then(|i| a.get(i as usize)).copied().unwrap_or(0));
        let end = if right { len - q } else { len + q + 1 };
        for i in 0..end {
            let (da, db) = if right {
                (at(Some(i + q)), at(Some(i + q + 1)))
            } else {
                (at(i.checked_sub(q)), at(i.checked_sub(q + 1)))
            };
            let split = 1 << (if right { s } else { 24 - s });
            let mut row = inputs.to_vec();
            row.extend([
                ("i", i),
                ("da", da),
                ("db", db),
                ("dv", u64::from(out.get(i as usize).copied().unwrap_or(0))),
                ("al", da % split),
                ("ah", da / split),
                ("bl", db % split),
                ("bh", db / split),
            ]);
            self.provide_structural(
                tc,
                if right {
                    "nat-shift-right"
                } else {
                    "nat-shift-left"
                },
                &row,
            )?;
        }
        Ok((
            if right {
                "red-nat-shift-right"
            } else {
                "red-nat-shift-left"
            },
            fields,
        ))
    }
}
