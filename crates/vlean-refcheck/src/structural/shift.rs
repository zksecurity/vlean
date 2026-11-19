use super::*;

impl Structural {
    pub(super) fn shift(&self, row: &RuleInstance, stores: &Stores<'_>) -> Result<()> {
        let n = |key| number(&row.fields, key);
        let a = nat_digits(stores, n("a"))?;
        let v = nat_digits(stores, n("v"))?;
        let q = n("q");
        let s = n("s");
        require(s < 24, "invalid intra-limb shift")?;
        if row.rule == "nat-shift-nil" {
            return require(n("dir") <= 1, "invalid shift direction");
        }
        let right = row.rule == "nat-shift-right";
        let i = n("i");
        if right {
            require(q + i < a.len() as u64, "shift position outside source")?;
        }
        let digit =
            |j: Option<u64>| u64::from(j.and_then(|j| a.get(j as usize)).copied().unwrap_or(0));
        let (da, db) = if right {
            (digit(Some(i + q)), digit(Some(i + q + 1)))
        } else {
            (digit(i.checked_sub(q)), digit(i.checked_sub(q + 1)))
        };
        let dv = u64::from(v.get(i as usize).copied().unwrap_or(0));
        require(
            [da, db, dv] == ["da", "db", "dv"].map(n),
            "invalid shift opening",
        )?;
        let split = if right { s } else { 24 - s };
        let (al, ah) = (da % (1 << split), da >> split);
        let (bl, bh) = (db % (1 << split), db >> split);
        require(
            [al, ah, bl, bh] == ["al", "ah", "bl", "bh"].map(n)
                && dv
                    == if right {
                        ah + (bl << (24 - s))
                    } else {
                        (al << s) + bh
                    },
            "invalid shifted digit",
        )?;
        self.premise(Fact::NatShift(n("a"), n("v"), q, s, u64::from(right), i))
    }
}
