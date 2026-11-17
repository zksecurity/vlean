use super::*;
impl Recording {
    /// Independent result check: the port's level normalizer is incomplete on
    /// the literal, unsimplified imax trees required by check-pi.
    pub(crate) fn result_agrees(
        &mut self,
        tc: &mut TypeChecker<'_>,
        expected: E,
        actual: E,
    ) -> R<bool> {
        if expected == actual {
            return Ok(true);
        }
        if let (ExprNode::Sort(u), ExprNode::Sort(v)) =
            (tc.env.store.node(expected), tc.env.store.node(actual))
        {
            self.level_leq(tc, u, 0, v, 0)?;
            self.level_leq(tc, v, 0, u, 0)?;
            return Ok(true);
        }
        tc.is_def_eq(expected, actual)
    }

    /// Returns zero without emitting a fact for identical ids; callers must omit
    /// the optional premise in that case. Non-reflexive successes return a rank.
    pub fn defeq(&mut self, tc: &mut TypeChecker<'_>, a: E, b: E) -> R<u64> {
        if a == b {
            return Ok(0);
        } // Reflexivity is represented only by an omitted optional premise.
        self.attempt(|s| s.defeq_core(tc, a, b))
    }
    fn defeq_core(&mut self, tc: &mut TypeChecker<'_>, a: E, b: E) -> R<u64> {
        if tc.env.store.lbr(a) != 0 || tc.env.store.lbr(b) != 0 {
            return Err(KernelError("open equality subject".into()));
        }
        // The kernel's quick binding/sort cases precede lazy delta.
        match (tc.env.store.node(a), tc.env.store.node(b)) {
            (ExprNode::Sort(u), ExprNode::Sort(v)) => {
                let uv = self.level_leq(tc, u, 0, v, 0)?;
                let vu = self.level_leq(tc, v, 0, u, 0)?;
                return self.push(
                    "defeq-sort",
                    &[
                        ("a", a as u64),
                        ("b", b as u64),
                        ("u", u as u64),
                        ("v", v as u64),
                    ],
                    &[(0, uv), (1, vu)],
                    true,
                );
            }
            (ExprNode::Lam(at, s), ExprNode::Lam(bt, t))
            | (ExprNode::Pi(at, s), ExprNode::Pi(bt, t)) => {
                let mut ps = vec![];
                self.optional_eq(tc, at, bt, 0, &mut ps)?;
                let (z, d) = self.open_binder(tc, at, &[a, b])?;
                let args = self.expression_array(&[z]);
                let sp = self.instantiate(tc, s, &[z], 0)?;
                let tp = self.instantiate(tc, t, &[z], 0)?;
                self.optional_eq(tc, sp, tp, 1, &mut ps)?;
                let name = if matches!(tc.env.store.node(a), ExprNode::Lam(..)) {
                    "defeq-lam"
                } else {
                    "defeq-pi"
                };
                return self.push(
                    name,
                    &[
                        ("a", a as u64),
                        ("b", b as u64),
                        ("A", at as u64),
                        ("A_prime", bt as u64),
                        ("s", s as u64),
                        ("t", t as u64),
                        ("z", z as u64),
                        ("s_prime", sp as u64),
                        ("t_prime", tp as u64),
                        ("args", args),
                        ("nil", 0),
                        ("d", d),
                    ],
                    &ps,
                    true,
                );
            }
            _ => (),
        }
        let (an, ar) = self.reduce(tc, a, true)?;
        if an != a {
            let mut ps = vec![(0, ar.unwrap())];
            self.optional_eq(tc, an, b, 1, &mut ps)?;
            return self.push(
                "defeq-red",
                &[("a", a as u64), ("b", b as u64), ("a_prime", an as u64)],
                &ps,
                true,
            );
        }
        let (bn, br) = self.reduce(tc, b, true)?;
        if bn != b {
            let mut ps = vec![(0, br.unwrap())];
            self.optional_eq(tc, bn, a, 1, &mut ps)?;
            let r = self.push(
                "defeq-red",
                &[("a", b as u64), ("b", a as u64), ("a_prime", bn as u64)],
                &ps,
                true,
            )?;
            return self.push(
                "defeq-symm",
                &[("a", a as u64), ("b", b as u64)],
                &[(0, r)],
                true,
            );
        }
        // Failed congruence/eta paths must not leak partial witness rows.
        if let Ok(r) = self.attempt(|s| s.congruence(tc, a, b)) {
            return Ok(r);
        }
        if let Ok(r) = self.attempt(|s| s.eta(tc, a, b)) {
            return Ok(r);
        }
        if let Ok(r) = self.attempt(|s| s.eta(tc, b, a)) {
            return self.push(
                "defeq-symm",
                &[("a", a as u64), ("b", b as u64)],
                &[(0, r)],
                true,
            );
        }
        let (p, pr) = self.infer(tc, a, true)?;
        let (s, sr) = self.infer(tc, p, true)?;
        let (sort_l, red) = self.reduce(tc, s, true)?;
        let ExprNode::Sort(l) = tc.env.store.node(sort_l) else {
            return Err(KernelError("equality failed".into()));
        };
        let lr = self.level_leq(tc, l, 0, 0, 0)?;
        let (q, qr) = self.infer(tc, b, true)?;
        let mut ps = vec![(0, pr), (1, sr), (3, lr), (4, qr)];
        self.optional_red(s, sort_l, red, 2, &mut ps)?;
        self.optional_eq(tc, p, q, 5, &mut ps)?;
        self.push(
            "defeq-irrel",
            &[
                ("a", a as u64),
                ("b", b as u64),
                ("P", p as u64),
                ("S", s as u64),
                ("sort_l", sort_l as u64),
                ("Q", q as u64),
                ("l", l as u64),
                ("zero", 0),
            ],
            &ps,
            true,
        )
    }
    fn congruence(&mut self, tc: &mut TypeChecker<'_>, a: E, b: E) -> R<u64> {
        match (tc.env.store.node(a), tc.env.store.node(b)) {
            (ExprNode::App(f, x), ExprNode::App(g, y)) => {
                let mut ps = vec![];
                self.optional_eq(tc, f, g, 0, &mut ps)?;
                self.optional_eq(tc, x, y, 1, &mut ps)?;
                self.push(
                    "defeq-app",
                    &[
                        ("a", a as u64),
                        ("b", b as u64),
                        ("f", f as u64),
                        ("x", x as u64),
                        ("g", g as u64),
                        ("y", y as u64),
                    ],
                    &ps,
                    true,
                )
            }
            (ExprNode::Const(c, us), ExprNode::Const(d, vs)) if c == d => {
                let us = tc.env.store.llist(us).to_vec();
                let vs = tc.env.store.llist(vs).to_vec();
                let r = self.level_eq_array(tc, &us, &vs)?;
                let u = self.level_array(&us);
                let v = self.level_array(&vs);
                self.push(
                    "defeq-const",
                    &[
                        ("a", a as u64),
                        ("b", b as u64),
                        ("c", c as u64),
                        ("us", u),
                        ("vs", v),
                    ],
                    &[(0, r)],
                    true,
                )
            }
            _ => Err(KernelError("no congruence rule".into())),
        }
    }
    fn eta(&mut self, tc: &mut TypeChecker<'_>, a: E, f: E) -> R<u64> {
        let ExprNode::Lam(at, s) = tc.env.store.node(a) else {
            return Err(KernelError("not an eta branch".into()));
        };
        let (ft, fr) = self.infer(tc, f, true)?;
        let (p, red) = self.reduce(tc, ft, true)?;
        let ExprNode::Pi(ap, b) = tc.env.store.node(p) else {
            return Err(KernelError("eta requires a function".into()));
        };
        let mut ps = vec![(0, fr)];
        self.optional_red(ft, p, red, 1, &mut ps)?;
        self.optional_eq(tc, at, ap, 2, &mut ps)?;
        let (z, d) = self.open_binder(tc, at, &[a, f])?;
        let args = self.expression_array(&[z]);
        let y = tc.env.store.app(f, z);
        let sp = self.instantiate(tc, s, &[z], 0)?;
        self.optional_eq(tc, sp, y, 3, &mut ps)?;
        self.push(
            "defeq-eta",
            &[
                ("a", a as u64),
                ("A", at as u64),
                ("s", s as u64),
                ("f", f as u64),
                ("F", ft as u64),
                ("P", p as u64),
                ("A_prime", ap as u64),
                ("B", b as u64),
                ("z", z as u64),
                ("y", y as u64),
                ("s_prime", sp as u64),
                ("args", args),
                ("nil", 0),
                ("d", d),
            ],
            &ps,
            true,
        )
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn result_check_rejects_unequal_sorts_and_discards_partial_level_facts() {
        let mut env = crate::env::Env {
            store: crate::expr::Store::new(),
            consts: Default::default(),
            names: vec![],
            prims: Default::default(),
            quot_initialized: false,
        };
        let zero = env.store.sort(0);
        let one = env.store.levels.succ(0);
        let higher = env.store.sort(one);
        let mut tc = TypeChecker::new(&mut env, crate::tc::Options::default());
        let mut r = Recording::new();
        for (a, b) in [(zero, higher), (higher, zero)] {
            assert!(r.attempt(|r| r.result_agrees(&mut tc, a, b)).is_err());
            assert!(r.rules().is_empty());
        }
    }
}
