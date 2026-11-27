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
            let n = self.level_eq(tc, us[i], vs[i])?;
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
                    ("n", n as u64),
                ],
                &[(0, r)],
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
        let mut env = crate::env::Env::default();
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
