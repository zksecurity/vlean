use super::*;
impl Recording {
    pub(super) fn linst(&mut self, tc: &mut TypeChecker<'_>, l: L, ps: &[N], ls: &[L]) -> R<L> {
        let args = std::iter::once(l as u64)
            .chain(ls.iter().map(|&l| l as u64))
            .collect();
        let key = self.key("linstl", ps, args);
        if let Some(&out) = self.memo.get(&key) {
            return Ok(out as L);
        }
        let out = self.linst_uncached(tc, l, ps, ls)?;
        self.memo_insert(key, out as u64);
        Ok(out)
    }
    fn linst_uncached(&mut self, tc: &mut TypeChecker<'_>, l: L, ps: &[N], ls: &[L]) -> R<L> {
        let us = self.level_array(ls);
        let mut fs = vec![("l", l as u64), ("us", us)];
        let (name, out) = if !tc.env.store.levels.has_param(l) {
            ("linstl-skip", l)
        } else {
            match tc.env.store.levels.node(l) {
                LevelNode::Param(n) => {
                    let i = ps.iter().position(|&p| p == n).ok_or_else(|| {
                        KernelError::operational("undeclared universe parameter".into())
                    })?;
                    let u = *ls
                        .get(i)
                        .ok_or_else(|| KernelError::operational("universe arity".into()))?;
                    self.get_level(tc, us, i, u)?;
                    fs.extend([("i", i as u64), ("u", u as u64)]);
                    ("linstl-param", u)
                }
                LevelNode::Succ(a) => {
                    let ap = self.linst(tc, a, ps, ls)?;
                    fs.extend([("a", a as u64), ("a_prime", ap as u64)]);
                    ("linstl-succ", tc.env.store.levels.succ(ap))
                }
                LevelNode::Max(a, b) | LevelNode::IMax(a, b) => {
                    let ap = self.linst(tc, a, ps, ls)?;
                    let bp = self.linst(tc, b, ps, ls)?;
                    fs.extend([
                        ("a", a as u64),
                        ("b", b as u64),
                        ("a_prime", ap as u64),
                        ("b_prime", bp as u64),
                    ]);
                    if matches!(tc.env.store.levels.node(l), LevelNode::Max(..)) {
                        ("linstl-max", tc.env.store.levels.mk(LevelNode::Max(ap, bp)))
                    } else {
                        (
                            "linstl-imax",
                            tc.env.store.levels.mk(LevelNode::IMax(ap, bp)),
                        )
                    }
                }
                LevelNode::Zero => unreachable!(),
            }
        };
        if name != "linstl-skip" && name != "linstl-param" {
            fs.push(("l_prime", out as u64));
        }
        self.structural_scoped(tc, ps, name, &fs)?;
        Ok(out)
    }
    pub(super) fn get_level(&mut self, tc: &TypeChecker<'_>, a: u64, i: usize, e: L) -> R<()> {
        let key = self.key("lget", &[], vec![a, i as u64, e as u64]);
        if self.memo.contains_key(&key) {
            return Ok(());
        }
        self.get_level_uncached(tc, a, i, e)?;
        self.memo_insert(key, 0);
        Ok(())
    }
    fn get_level_uncached(&mut self, tc: &TypeChecker<'_>, a: u64, i: usize, e: L) -> R<()> {
        let Some((p, tail)) = self.level_arrays[a as usize] else {
            return Err(KernelError::operational("level array index".into()));
        };
        let mut len = 1;
        let mut cur = p;
        while let Some((prev, _)) = self.level_arrays[cur as usize] {
            len += 1;
            cur = prev;
        }
        if i >= len {
            return Err(KernelError::operational("level array index".into()));
        }
        let last = i + 1 == len;
        if !last {
            self.get_level(tc, p, i, e)?;
        }
        let mut fs = vec![("a", a), ("p", p), ("e", e as u64), ("i", i as u64)];
        if !last {
            fs.push(("tail", tail as u64));
        }
        self.provide_structural(tc, if last { "lget-last" } else { "lget-prev" }, &fs)
    }
    pub(super) fn linst_array(
        &mut self,
        tc: &mut TypeChecker<'_>,
        vs: &[L],
        ps: &[N],
        ls: &[L],
    ) -> R<Vec<L>> {
        let vs_id = self.level_array(vs);
        let ls_id = self.level_array(ls);
        let key = self.key("linsta", ps, vec![vs_id, ls_id]);
        if let Some(out) = self.memo_arrays.get(&key) {
            return Ok(out.clone());
        }
        let out = self.linst_array_uncached(tc, vs, ps, ls)?;
        self.memo_array_insert(key, out.clone());
        Ok(out)
    }
    fn linst_array_uncached(
        &mut self,
        tc: &mut TypeChecker<'_>,
        vs: &[L],
        ps: &[N],
        ls: &[L],
    ) -> R<Vec<L>> {
        let us = self.level_array(ls);
        let mut out = vec![];
        self.structural_scoped(
            tc,
            ps,
            "linsta-nil",
            &[("vs", 0), ("us", us), ("vs_prime", 0)],
        )?;
        for (i, &u) in vs.iter().enumerate() {
            let up = self.linst(tc, u, ps, ls)?;
            let p = self.level_array(&vs[..i]);
            let pp = self.level_array(&out);
            out.push(up);
            let v = self.level_array(&vs[..=i]);
            let vp = self.level_array(&out);
            self.structural_scoped(
                tc,
                ps,
                "linsta-snoc",
                &[
                    ("vs", v),
                    ("p", p),
                    ("us", us),
                    ("p_prime", pp),
                    ("vs_prime", vp),
                    ("u", u as u64),
                    ("u_prime", up as u64),
                ],
            )?;
        }
        Ok(out)
    }
    pub(super) fn sign(&mut self, tc: &TypeChecker<'_>, l: L, positive: bool) -> R<bool> {
        let key = self.key("sign", &[], vec![l as u64, positive as u64]);
        if self.memo.contains_key(&key) {
            return Ok(true);
        }
        self.attempt_bool(|s| {
            if s.sign_uncached(tc, l, positive)? {
                s.memo_insert(key, 0);
                Ok(true)
            } else {
                Ok(false)
            }
        })
    }
    fn sign_uncached(&mut self, tc: &TypeChecker<'_>, l: L, positive: bool) -> R<bool> {
        let mut fs = vec![("l", l as u64)];
        let name = match tc.env.store.levels.node(l) {
            LevelNode::Zero if !positive => "lz-zero",
            LevelNode::Succ(a) if positive => {
                fs.push(("a", a as u64));
                "lp-succ"
            }
            LevelNode::Max(a, b) => {
                fs.extend([("a", a as u64), ("b", b as u64)]);
                if positive {
                    if self.sign(tc, a, true)? {
                        "lp-max-l"
                    } else if self.sign(tc, b, true)? {
                        "lp-max-r"
                    } else {
                        return Ok(false);
                    }
                } else if self.sign(tc, a, false)? && self.sign(tc, b, false)? {
                    "lz-max"
                } else {
                    return Ok(false);
                }
            }
            LevelNode::IMax(a, b) => {
                fs.extend([("a", a as u64), ("b", b as u64)]);
                if !self.sign(tc, b, positive)? {
                    return Ok(false);
                }
                if positive {
                    "lp-imax"
                } else {
                    "lz-imax"
                }
            }
            _ => return Ok(false),
        };
        self.provide_structural(tc, name, &fs)?;
        Ok(true)
    }
    fn sign_value(tc: &TypeChecker<'_>, l: L) -> Option<bool> {
        fn visit(tc: &TypeChecker<'_>, l: L, memo: &mut HashMap<L, Option<bool>>) -> Option<bool> {
            if let Some(&sign) = memo.get(&l) {
                return sign;
            }
            let sign = match tc.env.store.levels.node(l) {
                LevelNode::Zero => Some(false),
                LevelNode::Succ(_) => Some(true),
                LevelNode::Param(_) => None,
                LevelNode::IMax(_, b) => visit(tc, b, memo),
                LevelNode::Max(a, b) => match (visit(tc, a, memo), visit(tc, b, memo)) {
                    (Some(true), _) | (_, Some(true)) => Some(true),
                    (Some(false), Some(false)) => Some(false),
                    _ => None,
                },
            };
            memo.insert(l, sign);
            sign
        }
        visit(tc, l, &mut HashMap::new())
    }
    fn unknown_parameter(tc: &TypeChecker<'_>, l: L) -> Option<N> {
        if Self::sign_value(tc, l).is_some() {
            return None;
        }
        match tc.env.store.levels.node(l) {
            LevelNode::Param(n) => Some(n),
            LevelNode::Max(a, b) => {
                Self::unknown_parameter(tc, a).or_else(|| Self::unknown_parameter(tc, b))
            }
            LevelNode::IMax(_, b) => Self::unknown_parameter(tc, b),
            _ => None,
        }
    }
    fn split_parameter(tc: &TypeChecker<'_>, l: L) -> Option<N> {
        fn visit(tc: &TypeChecker<'_>, l: L, seen: &mut std::collections::HashSet<L>) -> Option<N> {
            if !seen.insert(l) {
                return None;
            }
            match tc.env.store.levels.node(l) {
                LevelNode::IMax(a, b) => Recording::unknown_parameter(tc, b)
                    .or_else(|| visit(tc, a, seen))
                    .or_else(|| visit(tc, b, seen)),
                LevelNode::Max(a, b) => visit(tc, a, seen).or_else(|| visit(tc, b, seen)),
                LevelNode::Succ(a) => visit(tc, a, seen),
                _ => None,
            }
        }
        visit(tc, l, &mut std::collections::HashSet::new())
    }
    fn lsub(&mut self, tc: &mut TypeChecker<'_>, l: L, n: N, w: L) -> R<L> {
        let key = self.key("lsub", &[], vec![l as u64, n as u64, w as u64]);
        if let Some(&out) = self.memo.get(&key) {
            return Ok(out as L);
        }
        let out = self.lsub_uncached(tc, l, n, w)?;
        self.memo_insert(key, out as u64);
        Ok(out)
    }
    fn lsub_uncached(&mut self, tc: &mut TypeChecker<'_>, l: L, n: N, w: L) -> R<L> {
        let i = self
            .scope
            .iter()
            .position(|&p| p == n)
            .ok_or_else(|| KernelError::operational("undeclared universe parameter".into()))?
            as u64;
        let mut fs = vec![("l", l as u64), ("i", i), ("w", w as u64)];
        let (name, out) = match tc.env.store.levels.node(l) {
            LevelNode::Zero => ("lsub-zero", l),
            LevelNode::Param(j) if j == n => ("lsub-param-hit", w),
            LevelNode::Param(j) => {
                let j = self.scope.iter().position(|&p| p == j).ok_or_else(|| {
                    KernelError::operational("undeclared universe parameter".into())
                })?;
                fs.push(("j", j as u64));
                ("lsub-param-miss", l)
            }
            LevelNode::Succ(a) => {
                let ap = self.lsub(tc, a, n, w)?;
                fs.extend([("a", a as u64), ("a_prime", ap as u64)]);
                ("lsub-succ", tc.env.store.levels.succ(ap))
            }
            LevelNode::Max(a, b) | LevelNode::IMax(a, b) => {
                let ap = self.lsub(tc, a, n, w)?;
                let bp = self.lsub(tc, b, n, w)?;
                fs.extend([
                    ("a", a as u64),
                    ("b", b as u64),
                    ("a_prime", ap as u64),
                    ("b_prime", bp as u64),
                ]);
                if matches!(tc.env.store.levels.node(l), LevelNode::Max(..)) {
                    ("lsub-max", tc.env.store.levels.mk(LevelNode::Max(ap, bp)))
                } else {
                    ("lsub-imax", tc.env.store.levels.mk(LevelNode::IMax(ap, bp)))
                }
            }
        };
        if matches!(name, "lsub-succ" | "lsub-max" | "lsub-imax") {
            fs.push(("l_prime", out as u64));
        }
        self.provide_structural(tc, name, &fs)?;
        Ok(out)
    }
    /// Construct the level-order certificate, including case splits for unresolved imax.
    pub fn level_leq(&mut self, tc: &mut TypeChecker<'_>, u: L, ku: u64, v: L, kv: u64) -> R<u64> {
        match self.attempt(|s| s.leq(tc, u, ku, v, kv)) {
            Err(error)
                if error.is_not_applicable()
                    && crate::lenient::skip(crate::lenient::Check::ForgeLevelLeq) =>
            {
                Ok(1)
            }
            result => result,
        }
    }
    fn leq(&mut self, tc: &mut TypeChecker<'_>, u: L, ku: u64, v: L, kv: u64) -> R<u64> {
        let key = self.key("leq", &[], vec![u as u64, ku, v as u64, kv]);
        if let Some(&rank) = self.memo.get(&key) {
            return Ok(rank);
        }
        let rank = self.leq_uncached(tc, u, ku, v, kv)?;
        self.memo_insert(key, rank);
        Ok(rank)
    }
    fn leq_uncached(&mut self, tc: &mut TypeChecker<'_>, u: L, ku: u64, v: L, kv: u64) -> R<u64> {
        let mut fs = vec![("u", u as u64), ("v", v as u64), ("ku", ku), ("kv", kv)];
        let mut ps = vec![];
        let name = if let Some(n) =
            Self::split_parameter(tc, u).or_else(|| Self::split_parameter(tc, v))
        {
            let i =
                self.scope.iter().position(|&p| p == n).ok_or_else(|| {
                    KernelError::operational("undeclared universe parameter".into())
                })?;
            let p = tc.env.store.levels.param(n);
            let w = tc.env.store.levels.succ(p);
            let u0 = self.lsub(tc, u, n, 0)?;
            let v0 = self.lsub(tc, v, n, 0)?;
            let u1 = self.lsub(tc, u, n, w)?;
            let v1 = self.lsub(tc, v, n, w)?;
            fs.extend([
                ("i", i as u64),
                ("zero", 0),
                ("p_i", p as u64),
                ("w", w as u64),
                ("u0", u0 as u64),
                ("v0", v0 as u64),
                ("u1", u1 as u64),
                ("v1", v1 as u64),
            ]);
            ps.push((0, self.leq(tc, u0, ku, v0, kv)?));
            ps.push((1, self.leq(tc, u1, ku, v1, kv)?));
            "leq-split"
        } else {
            match (tc.env.store.levels.node(u), tc.env.store.levels.node(v)) {
                (LevelNode::Zero, _) if ku <= kv => "leq-zero",
                (LevelNode::Param(i), LevelNode::Param(j)) if i == j && ku <= kv => {
                    let i = self.scope.iter().position(|&p| p == i).ok_or_else(|| {
                        KernelError::operational("undeclared universe parameter".into())
                    })?;
                    fs.push(("i", i as u64));
                    "leq-param"
                }
                (LevelNode::Succ(a), _) => {
                    fs.push(("a", a as u64));
                    ps.push((
                        0,
                        self.leq(
                            tc,
                            a,
                            ku.checked_add(1).ok_or_else(|| {
                                KernelError::operational("level offset overflow".into())
                            })?,
                            v,
                            kv,
                        )?,
                    ));
                    "leq-succ-l"
                }
                (_, LevelNode::Succ(b)) => {
                    fs.push(("b", b as u64));
                    ps.push((
                        0,
                        self.leq(
                            tc,
                            u,
                            ku,
                            b,
                            kv.checked_add(1).ok_or_else(|| {
                                KernelError::operational("level offset overflow".into())
                            })?,
                        )?,
                    ));
                    "leq-succ-r"
                }
                (LevelNode::Max(a, b), _) => {
                    fs.extend([("a", a as u64), ("b", b as u64)]);
                    ps.push((0, self.leq(tc, a, ku, v, kv)?));
                    ps.push((1, self.leq(tc, b, ku, v, kv)?));
                    "leq-max-l"
                }
                (LevelNode::IMax(a, b), _) => {
                    fs.extend([("a", a as u64), ("b", b as u64)]);
                    if self.sign(tc, b, false)? {
                        fs.push(("zero", 0));
                        ps.push((0, self.leq(tc, 0, ku, v, kv)?));
                        "leq-imax-l0"
                    } else {
                        if !self.sign(tc, b, true)? {
                            return Self::unsupported("undecided level sign");
                        }
                        ps.push((0, self.leq(tc, a, ku, v, kv)?));
                        ps.push((1, self.leq(tc, b, ku, v, kv)?));
                        "leq-imax-l+"
                    }
                }
                (_, LevelNode::Max(a, b)) => {
                    fs.extend([("a", a as u64), ("b", b as u64)]);
                    if let Some(r) = self.alternative(|s| s.leq(tc, u, ku, a, kv))? {
                        ps.push((0, r));
                        "leq-max-r1"
                    } else {
                        ps.push((0, self.leq(tc, u, ku, b, kv)?));
                        "leq-max-r2"
                    }
                }
                (_, LevelNode::IMax(a, b)) => {
                    fs.extend([("a", a as u64), ("b", b as u64)]);
                    if self.sign(tc, b, false)? {
                        fs.push(("zero", 0));
                        ps.push((0, self.leq(tc, u, ku, 0, kv)?));
                        "leq-imax-r0"
                    } else {
                        if !self.sign(tc, b, true)? {
                            return Self::unsupported("undecided level sign");
                        }
                        if let Some(r) = self.alternative(|s| s.leq(tc, u, ku, a, kv))? {
                            ps.push((0, r));
                            "leq-imax-r1"
                        } else {
                            ps.push((0, self.leq(tc, u, ku, b, kv)?));
                            "leq-imax-r2"
                        }
                    }
                }
                _ => return Err(KernelError::not_applicable("level inequality is false")),
            }
        };
        self.push(tc, name, &fs, &ps, true)
    }
    pub(super) fn level_eq_array(
        &mut self,
        tc: &mut TypeChecker<'_>,
        us: &[L],
        vs: &[L],
    ) -> R<u64> {
        if us.len() != vs.len() {
            return Err(KernelError::operational("universe arity".into()));
        }
        let mut r = self.push(tc, "lvleqa-nil", &[("us", 0), ("vs", 0)], &[], true)?;
        for i in 0..us.len() {
            let p = self.level_array(&us[..i]);
            let pp = self.level_array(&vs[..i]);
            let u = self.level_array(&us[..=i]);
            let v = self.level_array(&vs[..=i]);
            let uv = self.level_leq(tc, us[i], 0, vs[i], 0)?;
            let vu = self.level_leq(tc, vs[i], 0, us[i], 0)?;
            r = self.push(
                tc,
                "lvleqa-snoc",
                &[
                    ("us", u),
                    ("vs", v),
                    ("p", p),
                    ("p_prime", pp),
                    ("u", us[i] as u64),
                    ("v", vs[i] as u64),
                ],
                &[(0, r), (1, uv), (2, vu)],
                true,
            )?;
        }
        Ok(r)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn failed_sign_attempt_restores_rows_and_memoised_subfacts() {
        let (mut env, _) = crate::env::load(std::io::Cursor::new("")).unwrap();
        let zeros = env.store.levels.mk(LevelNode::Max(0, 0));
        let one = env.store.levels.one();
        let mixed = env.store.levels.mk(LevelNode::Max(zeros, one));
        let tc = TypeChecker::new(
            &mut env,
            crate::tc::Options {
                unfold_theorems: false,
            },
        );
        let mut r = Recording::new();
        assert!(!r.sign(&tc, mixed, false).unwrap());
        assert!(r.rules.is_empty());
        assert!(r.memo.is_empty());
        assert!(r.sign(&tc, mixed, true).unwrap());
        assert!(r.rules.iter().all(|e| e.instance.rule.starts_with("lp-")));
        let rows = r.rules.len();
        assert!(r.sign(&tc, zeros, false).unwrap());
        assert!(r.rules.len() > rows); // a discarded memo entry cannot hide its provider
    }
}
