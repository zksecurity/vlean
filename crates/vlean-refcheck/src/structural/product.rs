use super::*;

impl Structural {
    pub(super) fn product(&self, row: &RuleInstance, stores: &Stores<'_>) -> Result<()> {
        let n = |key| number(&row.fields, key);
        let digits = |key| nat_digits(stores, n(key));
        let b = digits("b")?;
        let v = digits("v")?;
        let digit = |d: &[u32], i: u64| u64::from(d.get(i as usize).copied().unwrap_or(0));
        let limb = |u: u64, carry: u64, next: u64| {
            let [al, ah, bl, bh, lo, hi, k] =
                ["al", "ah", "bl", "bh", "cross_lo", "cross_hi", "bridge"].map(n);
            let h = 4096;
            require(
                [al, ah, bl, bh, lo].into_iter().all(|x| x < h)
                    && hi < 2 * h
                    && k < 4
                    && carry < h * h
                    && next < h * h
                    && n("da") == al + h * ah
                    && n("db") == bl + h * bh
                    && al * bh + ah * bl == lo + h * hi
                    && u + carry + al * bl + h * lo == n("dv") + h * h * k
                    && next == ah * bh + hi + k,
                "invalid schoolbook limb product",
            )
        };
        match row.rule.as_str() {
            "nat-product-small" => {
                for (ds, key) in [(digits("a")?, "da"), (b, "db"), (v, "dv")] {
                    require(
                        ds.len() <= 1 && digit(ds, 0) == n(key),
                        "invalid small product opening",
                    )?;
                }
                limb(0, 0, 0)
            }
            "nat-product-complete" => {
                digits("a")?;
                let (a, b) = match n("swap") {
                    0 => (n("a"), n("b")),
                    1 => (n("b"), n("a")),
                    _ => return Err(Error("invalid operand order".into())),
                };
                self.premise(Fact::NatProductPrefix(a, b, 0, n("v")))
            }
            "nat-product-start" => require(
                n("i") == digits("a")?.len() as u64 && v.is_empty(),
                "invalid initial product",
            ),
            "nat-product-step" => {
                let a = digits("a")?;
                let i = n("i");
                require(
                    i < (a.len() as u64) && digit(a, i) == n("da"),
                    "invalid multiplier digit",
                )?;
                self.premise(Fact::NatProductPrefix(n("a"), n("b"), i + 1, n("u")))?;
                let len = (digits("u")?.len() + 1).max(v.len()).max(b.len());
                self.premise(Fact::NatProductInner(
                    n("b"),
                    n("u"),
                    n("v"),
                    n("da"),
                    len as u64,
                    0,
                ))
            }
            "nat-product-inner-start" => {
                digits("u")?;
                require(n("da") < 1 << 24, "invalid multiplier digit")
            }
            "nat-product-inner-step" => {
                let j = n("j");
                let u = digits("u")?;
                let du = j.checked_sub(1).map_or(0, |i| digit(u, i));
                require(
                    n("du") == du && n("dv") == digit(v, j) && n("db") == digit(b, j),
                    "invalid product digit opening",
                )?;
                self.premise(Fact::NatProductInner(
                    n("b"),
                    n("u"),
                    n("v"),
                    n("da"),
                    j,
                    n("carry"),
                ))?;
                limb(du, n("carry"), n("next"))
            }
            _ => unreachable!(),
        }
    }
}
