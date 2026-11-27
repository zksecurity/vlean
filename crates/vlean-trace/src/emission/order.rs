//! The kernel's level order, normal form and `is_geq` as certificate rows (`docs/rules.md`
//! section 5). Each emitter follows the port's own computation (`crate::level`) and records the
//! branch it takes; universe parameters are ordered by their position in the recording scope.
use super::*;

impl Recording {
    fn level_node(tc: &TypeChecker<'_>, l: L) -> LevelNode {
        tc.env.store.levels.node(l)
    }

    fn position(&self, n: N) -> R<u64> {
        self.scope
            .iter()
            .position(|&p| p == n)
            .map(|i| i as u64)
            .ok_or_else(|| KernelError::operational("undeclared universe parameter".into()))
    }

    fn succ_n(tc: &mut TypeChecker<'_>, mut l: L, k: u64) -> L {
        for _ in 0..k {
            l = tc.env.store.levels.succ(l);
        }
        l
    }

    fn max_leaves(tc: &TypeChecker<'_>, l: L) -> Vec<L> {
        let mut leaves = Vec::new();
        tc.env.store.levels.push_max_args(l, &mut leaves);
        leaves
    }

    /// `LLt(a, b)`: the kernel's `is_norm_lt(a, b)`; not applicable when it is false.
    pub(super) fn llt(&mut self, tc: &TypeChecker<'_>, a: L, b: L) -> R<()> {
        let key = self.key("llt", &[], vec![a as u64, b as u64]);
        if self.memo.contains_key(&key) {
            return Ok(());
        }
        let (x, ka) = self.loffset(tc, a)?;
        let (y, kb) = self.loffset(tc, b)?;
        let mut fs = vec![("a", a as u64), ("b", b as u64), ("ka", ka), ("kb", kb)];
        let rank = |node: LevelNode| match node {
            LevelNode::Zero => 0,
            LevelNode::Succ(_) => 1,
            LevelNode::Max(..) => 2,
            LevelNode::IMax(..) => 3,
            LevelNode::Param(_) => 4,
        };
        let name = if x == y {
            if ka >= kb {
                return Err(KernelError::not_applicable("levels are not in order"));
            }
            fs.push(("base", x as u64));
            "llt-offset"
        } else {
            let (nx, ny) = (Self::level_node(tc, x), Self::level_node(tc, y));
            fs.extend([("x", x as u64), ("y", y as u64)]);
            if rank(nx) != rank(ny) {
                if rank(nx) > rank(ny) {
                    return Err(KernelError::not_applicable("levels are not in order"));
                }
                match nx {
                    LevelNode::Zero => "llt-zero",
                    LevelNode::Max(..) => "llt-max",
                    LevelNode::IMax(..) => "llt-imax",
                    _ => unreachable!("a parameter has the largest kind"),
                }
            } else {
                match (nx, ny) {
                    (LevelNode::Param(i), LevelNode::Param(j)) => {
                        let (i, j) = (self.position(i)?, self.position(j)?);
                        if i >= j {
                            return Err(KernelError::not_applicable("levels are not in order"));
                        }
                        fs.extend([("i", i), ("j", j)]);
                        "llt-param"
                    }
                    (LevelNode::Max(p, q), LevelNode::Max(p2, q2))
                    | (LevelNode::IMax(p, q), LevelNode::IMax(p2, q2)) => {
                        fs.extend([("p", p as u64), ("q", q as u64), ("q_prime", q2 as u64)]);
                        if p != p2 {
                            self.llt(tc, p, p2)?;
                            fs.push(("p_prime", p2 as u64));
                            "llt-lhs"
                        } else {
                            self.llt(tc, q, q2)?;
                            "llt-rhs"
                        }
                    }
                    _ => unreachable!("distinct zero bases"),
                }
            }
        };
        self.provide_structural(tc, name, &fs)?;
        self.memo_insert(key, 0);
        Ok(())
    }

    /// The bit that orders two different levels for an `LLt` witness of their difference.
    pub(super) fn distinct_bit(&mut self, tc: &TypeChecker<'_>, p: L, q: L) -> R<u64> {
        if tc.env.store.levels.is_norm_lt(p, q, &self.scope) {
            self.llt(tc, p, q)?;
            Ok(0)
        } else {
            self.llt(tc, q, p)?;
            Ok(1)
        }
    }

    /// `LFlat(m, t)`: `t` is a leaf of the `max` tree of `m`.
    fn lflat(&mut self, tc: &TypeChecker<'_>, m: L, t: L) -> R<()> {
        let key = self.key("lflat", &[], vec![m as u64, t as u64]);
        if self.memo.contains_key(&key) {
            return Ok(());
        }
        match Self::level_node(tc, m) {
            LevelNode::Max(a, b) => {
                let left = Self::max_leaves(tc, a).contains(&t);
                self.lflat(tc, if left { a } else { b }, t)?;
                self.provide_structural(
                    tc,
                    if left { "lflat-l" } else { "lflat-r" },
                    &[
                        ("m", m as u64),
                        ("a", a as u64),
                        ("b", b as u64),
                        ("t", t as u64),
                    ],
                )?;
            }
            _ if m == t => self.provide_structural(tc, "lflat-leaf", &[("t", t as u64)])?,
            _ => return Err(KernelError::operational("not a leaf of the maximum".into())),
        }
        self.memo_insert(key, 0);
        Ok(())
    }

    /// `LNorm(l) = n`: the kernel's `normalize(l)`.
    pub(super) fn lnorm(&mut self, tc: &mut TypeChecker<'_>, l: L) -> R<L> {
        let key = self.key("lnorm", &[], vec![l as u64]);
        if let Some(&n) = self.memo.get(&key) {
            return Ok(n as L);
        }
        let n = self.lnorm_uncached(tc, l)?;
        let scope = self.scope.clone();
        if n != tc.env.store.levels.normalize(l, &scope) {
            return Err(KernelError::operational(
                "recorded normal form differs from the kernel's".into(),
            ));
        }
        self.memo_insert(key, n as u64);
        Ok(n)
    }

    fn lnorm_uncached(&mut self, tc: &mut TypeChecker<'_>, l: L) -> R<L> {
        let (r, k) = self.loffset(tc, l)?;
        let mut fs = vec![("l", l as u64), ("r", r as u64), ("k", k)];
        let (name, n) = match Self::level_node(tc, r) {
            LevelNode::Zero => ("lnorm-atom", l),
            LevelNode::Param(p) => {
                self.position(p)?;
                ("lnorm-atom", l)
            }
            LevelNode::IMax(a, b) => {
                let a2 = self.lnorm(tc, a)?;
                let b2 = self.lnorm(tc, b)?;
                let m = self.limaxs(tc, a2, b2)?;
                let (base, km) = self.loffset(tc, m)?;
                let n = Self::succ_n(tc, m, k);
                self.loffset(tc, n)?;
                fs.extend([
                    ("a", a as u64),
                    ("b", b as u64),
                    ("a_prime", a2 as u64),
                    ("b_prime", b2 as u64),
                    ("m", m as u64),
                    ("base", base as u64),
                    ("n", n as u64),
                    ("km", km),
                ]);
                ("lnorm-imax", n)
            }
            LevelNode::Max(..) => {
                let (n, first, args, maxoff) = self.normal_max(tc, r, k)?;
                fs.extend([
                    ("n", n as u64),
                    ("first", first as u64),
                    ("args", args),
                    ("maxoff", maxoff),
                ]);
                ("lnorm-max", n)
            }
            LevelNode::Succ(_) => unreachable!("an offset base is not a successor"),
        };
        self.provide_structural(tc, name, &fs)?;
        Ok(n)
    }

    /// The `max` case of `normalize` for `succ^k r`: the kernel's `rargs`, their right fold, and
    /// the rows `LNList` and `LDom` that pin both.
    fn normal_max(&mut self, tc: &mut TypeChecker<'_>, r: L, k: u64) -> R<(L, L, u64, u64)> {
        // `args`: the leaves of the normal forms of the leaves of `r`, with a witness leaf.
        let mut args = Vec::new();
        let mut witness = HashMap::new();
        for t in Self::max_leaves(tc, r) {
            let nt = self.lnorm(tc, t)?;
            for x in Self::max_leaves(tc, nt) {
                args.push(x);
                witness.entry(x).or_insert((t, nt));
            }
        }
        let scope = self.scope.clone();
        let levels = &tc.env.store.levels;
        args.sort_by(|&a, &b| {
            if levels.is_norm_lt(a, b, &scope) {
                std::cmp::Ordering::Less
            } else if levels.is_norm_lt(b, a, &scope) {
                std::cmp::Ordering::Greater
            } else {
                std::cmp::Ordering::Equal
            }
        });
        // The kernel's deduplication, explicit universes first.
        let mut rargs: Vec<L> = Vec::new();
        let mut i = 0;
        if levels.is_explicit(args[0]) {
            while i + 1 < args.len() && levels.is_explicit(args[i + 1]) {
                i += 1;
            }
            let k_explicit = levels.to_offset(args[i]).1;
            if args[i + 1..]
                .iter()
                .any(|&a| levels.to_offset(a).1 >= k_explicit)
            {
                i += 1;
            }
        }
        rargs.push(args[i]);
        let mut previous = levels.to_offset(args[i]);
        for &a in &args[i + 1..] {
            let current = levels.to_offset(a);
            if previous.0 == current.0 {
                if previous.1 < current.1 {
                    previous = current;
                    rargs.pop();
                    rargs.push(a);
                }
            } else {
                previous = current;
                rargs.push(a);
            }
        }
        // The argument list in decreasing order, folded from its largest entry.
        let reversed: Vec<L> = rargs.iter().rev().copied().collect();
        let mut fold: Option<(L, L, u64)> = None;
        for (j, &x) in reversed.iter().enumerate() {
            let (t, nt) = witness[&x];
            self.lflat(tc, r, t)?;
            self.lflat(tc, nt, x)?;
            self.provide_structural(
                tc,
                "lnorm-arg",
                &[
                    ("r", r as u64),
                    ("t", t as u64),
                    ("nt", nt as u64),
                    ("x", x as u64),
                ],
            )?;
            let (base, kx) = self.loffset(tc, x)?;
            let xs = Self::succ_n(tc, x, k);
            self.loffset(tc, xs)?;
            let list = self.level_array(&reversed[..=j]);
            let mut fs = vec![
                ("r", r as u64),
                ("k", k),
                ("args", list),
                ("x", x as u64),
                ("base", base as u64),
                ("kx", kx),
            ];
            let (out, maxoff) = match fold {
                None => {
                    fs.extend([("out", xs as u64), ("nil", 0)]);
                    self.provide_structural(tc, "lnlist-one", &fs)?;
                    (xs, kx)
                }
                Some((o, y, m)) => {
                    let (base_y, ky) = self.loffset(tc, y)?;
                    self.llt(tc, base, base_y)?;
                    let out = self.lmaxs(tc, xs, o)?;
                    let maxoff = kx.max(m);
                    fs.extend([
                        ("p", self.level_array(&reversed[..j])),
                        ("xs", xs as u64),
                        ("y", y as u64),
                        ("base_y", base_y as u64),
                        ("o", o as u64),
                        ("out", out as u64),
                        ("ky", ky),
                        ("m", m),
                        ("maxoff", maxoff),
                    ]);
                    self.provide_structural(tc, "lnlist-snoc", &fs)?;
                    (out, maxoff)
                }
            };
            fold = Some((out, x, maxoff));
        }
        let (n, first, maxoff) = fold.expect("a maximum has arguments");
        let list = self.level_array(&reversed);
        self.ldom(tc, r, &reversed, list)?;
        Ok((n, first, list, maxoff))
    }

    /// `LDom(m, list)` over the leaves of `m`.
    fn ldom(&mut self, tc: &mut TypeChecker<'_>, m: L, list: &[L], id: u64) -> R<()> {
        let key = self.key("ldom", &[], vec![m as u64, id]);
        if self.memo.contains_key(&key) {
            return Ok(());
        }
        if let LevelNode::Max(a, b) = Self::level_node(tc, m) {
            self.ldom(tc, a, list, id)?;
            self.ldom(tc, b, list, id)?;
            self.provide_structural(
                tc,
                "ldom-max",
                &[
                    ("m", m as u64),
                    ("a", a as u64),
                    ("b", b as u64),
                    ("args", id),
                ],
            )?;
        } else {
            let nt = self.lnorm(tc, m)?;
            self.ldomn(tc, nt, list, id)?;
            self.provide_structural(
                tc,
                "ldom-leaf",
                &[("t", m as u64), ("nt", nt as u64), ("args", id)],
            )?;
        }
        self.memo_insert(key, 0);
        Ok(())
    }

    /// `LDomN(m, list)` over the leaves of the normal form `m`.
    fn ldomn(&mut self, tc: &mut TypeChecker<'_>, m: L, list: &[L], id: u64) -> R<()> {
        let key = self.key("ldomn", &[], vec![m as u64, id]);
        if self.memo.contains_key(&key) {
            return Ok(());
        }
        if let LevelNode::Max(a, b) = Self::level_node(tc, m) {
            self.ldomn(tc, a, list, id)?;
            self.ldomn(tc, b, list, id)?;
            self.provide_structural(
                tc,
                "ldomn-max",
                &[
                    ("m", m as u64),
                    ("a", a as u64),
                    ("b", b as u64),
                    ("args", id),
                ],
            )?;
        } else {
            let (base_a, ka) = self.loffset(tc, m)?;
            let numeral = Self::level_node(tc, base_a) == LevelNode::Zero;
            let mut found = None;
            for (i, &x) in list.iter().enumerate() {
                let (base_x, kx) = self.loffset(tc, x)?;
                if kx >= ka && (numeral || base_x == base_a) {
                    found = Some((i, x, base_x, kx));
                    break;
                }
            }
            let (i, x, base_x, kx) = found
                .ok_or_else(|| KernelError::operational("normal form misses an argument".into()))?;
            self.get_level(tc, id, i, x)?;
            self.provide_structural(
                tc,
                "ldomn-leaf",
                &[
                    ("a", m as u64),
                    ("x", x as u64),
                    ("base_a", base_a as u64),
                    ("base_x", base_x as u64),
                    ("args", id),
                    ("i", i as u64),
                    ("ka", ka),
                    ("kx", kx),
                ],
            )?;
        }
        self.memo_insert(key, 0);
        Ok(())
    }

    /// The kernel's `is_equivalent(a, b)`: the common normal form (or `a` when the ids agree).
    pub(crate) fn level_eq(&mut self, tc: &mut TypeChecker<'_>, a: L, b: L) -> R<L> {
        if a == b {
            return Ok(a);
        }
        let n = self.lnorm(tc, a)?;
        if self.lnorm(tc, b)? != n {
            return Err(KernelError::not_applicable("levels are not equivalent"));
        }
        Ok(n)
    }

    /// `LvlLeq(u, 0, v, 0)`: the kernel's `is_geq(v, u)`. With the test-only switch
    /// `ForgeLevelLeq` a false inequality cites rank 1, as a malicious prover would.
    pub fn level_leq(&mut self, tc: &mut TypeChecker<'_>, u: L, v: L) -> R<u64> {
        match self.attempt(|s| s.geq(tc, u, v)) {
            Err(error)
                if error.is_not_applicable()
                    && crate::lenient::skip(crate::lenient::Check::ForgeLevelLeq) =>
            {
                Ok(1)
            }
            result => result,
        }
    }

    fn geq(&mut self, tc: &mut TypeChecker<'_>, u: L, v: L) -> R<u64> {
        let key = self.key("geq", &[], vec![u as u64, v as u64]);
        if let Some(&rank) = self.memo.get(&key) {
            return Ok(rank);
        }
        let rank = self.geq_uncached(tc, u, v)?;
        self.memo_insert(key, rank);
        Ok(rank)
    }

    /// `is_geq_core(normalize(v), normalize(u))`, branch by branch.
    fn geq_uncached(&mut self, tc: &mut TypeChecker<'_>, u: L, v: L) -> R<u64> {
        let n1 = self.lnorm(tc, v)?;
        let n2 = self.lnorm(tc, u)?;
        let mut fs = vec![("u", u as u64), ("v", v as u64)];
        if n1 == n2 {
            fs.push(("n", n1 as u64));
            return self.push(tc, "geq-eq", &fs, &[], true);
        }
        let (node1, node2) = (Self::level_node(tc, n1), Self::level_node(tc, n2));
        if node2 == LevelNode::Zero {
            fs.push(("n2", n2 as u64));
            return self.push(tc, "geq-zero", &fs, &[], true);
        }
        fs.extend([("n1", n1 as u64), ("n2", n2 as u64)]);
        // A `max` right side returns its conjunction; an `imax` one does too, after a `max`
        // left side failed below.
        match node2 {
            LevelNode::Max(a, b) | LevelNode::IMax(a, b)
                if matches!(node2, LevelNode::Max(..)) || !matches!(node1, LevelNode::Max(..)) =>
            {
                let ra = self.geq(tc, a, n1)?;
                let rb = self.geq(tc, b, n1)?;
                fs.extend([("a", a as u64), ("b", b as u64)]);
                let name = if matches!(node2, LevelNode::Max(..)) {
                    "geq-max-r"
                } else {
                    "geq-imax-r"
                };
                return self.push(tc, name, &fs, &[(0, ra), (1, rb)], true);
            }
            _ => (),
        }
        if let LevelNode::Max(a, b) = node1 {
            for c in [a, b] {
                if let Some(r) = self.alternative(|s| s.geq(tc, n2, c))? {
                    fs.extend([("a", a as u64), ("b", b as u64), ("c", c as u64)]);
                    return self.push(tc, "geq-max-l", &fs, &[(0, r)], true);
                }
            }
            if let LevelNode::IMax(a, b) = node2 {
                let ra = self.geq(tc, a, n1)?;
                let rb = self.geq(tc, b, n1)?;
                fs.extend([("a", a as u64), ("b", b as u64)]);
                return self.push(tc, "geq-imax-r", &fs, &[(0, ra), (1, rb)], true);
            }
        }
        if let LevelNode::IMax(a, b) = node1 {
            let r = self.geq(tc, n2, b)?;
            fs.extend([("a", a as u64), ("b", b as u64)]);
            return self.push(tc, "geq-imax-l", &fs, &[(0, r)], true);
        }
        let (b1, k1) = self.loffset(tc, n1)?;
        let (b2, k2) = self.loffset(tc, n2)?;
        fs.extend([("b1", b1 as u64), ("b2", b2 as u64)]);
        if b1 == b2 || Self::level_node(tc, b2) == LevelNode::Zero {
            if k2 > k1 {
                return Err(KernelError::not_applicable("level inequality is false"));
            }
            fs.extend([("k1", k1), ("k2", k2)]);
            return self.push(tc, "geq-offset", &fs, &[], true);
        }
        if k1 == k2 && k1 > 0 {
            let r = self.geq(tc, b2, b1)?;
            fs.push(("k", k1));
            return self.push(tc, "geq-succ", &fs, &[(0, r)], true);
        }
        Err(KernelError::not_applicable("level inequality is false"))
    }
}
