use super::*;
impl Recording {
    pub fn instantiate(&mut self, tc: &mut TypeChecker<'_>, e: E, xs: &[E], k: u32) -> R<E> {
        self.atomic(|r| {
            // These hold for every subterm that the walk below reaches.
            if xs.iter().any(|&x| tc.env.store.lbr(x) != 0) {
                return Err(KernelError::operational("open substitution".into()));
            }
            r.fvb(tc, e)?;
            for &x in xs {
                r.fvb(tc, x)?;
            }
            let s = r.expression_array(xs);
            r.instantiate_memo(tc, e, (xs, s), k)
        })
    }
    fn instantiate_memo(
        &mut self,
        tc: &mut TypeChecker<'_>,
        e: E,
        xs: (&[E], u64),
        k: u32,
    ) -> R<E> {
        let key = self.key("inst", &[], [e as u64, k as u64, xs.1]);
        if let Some(&out) = self.memo.get(&key) {
            return Ok(out as E);
        }
        let out = self.instantiate_uncached(tc, e, xs, k)?;
        self.memo_insert(key, out as u64);
        Ok(out)
    }
    /// `s` is the array of the substitution `xs`.
    fn instantiate_uncached(
        &mut self,
        tc: &mut TypeChecker<'_>,
        e: E,
        (xs, s): (&[E], u64),
        k: u32,
    ) -> R<E> {
        let mut fs = Vec::with_capacity(10);
        fs.extend([("e", e as u64), ("s", s), ("k", k as u64)]);
        let (name, out) = if tc.env.store.lbr(e) <= k {
            ("inst-skip", e)
        } else {
            match tc.env.store.node(e) {
                ExprNode::BVar(i) if i >= k && ((i - k) as usize) < xs.len() => {
                    let x = xs[(i - k) as usize];
                    self.get_expr(tc, s, (i - k) as usize, x)?;
                    fs.extend([("i", i as u64), ("x", x as u64)]);
                    ("inst-var", x)
                }
                ExprNode::App(f, a) => {
                    fs.extend([("f", f as u64), ("a", a as u64)]);
                    // The parent did not qualify for inst-skip. Always
                    // recurse into at least one child with the same xs.
                    if tc.env.store.lbr(f) <= k {
                        let ap = self.instantiate_memo(tc, a, (xs, s), k)?;
                        fs.push(("a_prime", ap as u64));
                        ("inst-app-skip-fn", tc.env.store.app(f, ap))
                    } else if tc.env.store.lbr(a) <= k {
                        let fp = self.instantiate_memo(tc, f, (xs, s), k)?;
                        fs.push(("f_prime", fp as u64));
                        ("inst-app-skip-arg", tc.env.store.app(fp, a))
                    } else {
                        let fp = self.instantiate_memo(tc, f, (xs, s), k)?;
                        let ap = self.instantiate_memo(tc, a, (xs, s), k)?;
                        fs.extend([("f_prime", fp as u64), ("a_prime", ap as u64)]);
                        ("inst-app", tc.env.store.app(fp, ap))
                    }
                }
                ExprNode::Lam(a, b) | ExprNode::Pi(a, b) => {
                    let skip = tc.env.store.lbr(a) <= k;
                    let ap = if skip {
                        a
                    } else {
                        let ap = self.instantiate_memo(tc, a, (xs, s), k)?;
                        fs.push(("A_prime", ap as u64));
                        ap
                    };
                    let bp = self.instantiate_memo(tc, b, (xs, s), k + 1)?;
                    fs.extend([("A", a as u64), ("b", b as u64), ("b_prime", bp as u64)]);
                    if matches!(tc.env.store.node(e), ExprNode::Lam(..)) {
                        let rule = if skip {
                            "inst-lam-skip-domain"
                        } else {
                            "inst-lam"
                        };
                        (rule, tc.env.store.lam(ap, bp))
                    } else {
                        let rule = if skip {
                            "inst-pi-skip-domain"
                        } else {
                            "inst-pi"
                        };
                        (rule, tc.env.store.pi(ap, bp))
                    }
                }
                ExprNode::Let(a, v, b) => {
                    let ap = self.instantiate_memo(tc, a, (xs, s), k)?;
                    let vp = self.instantiate_memo(tc, v, (xs, s), k)?;
                    let bp = self.instantiate_memo(tc, b, (xs, s), k + 1)?;
                    fs.extend([
                        ("A", a as u64),
                        ("v", v as u64),
                        ("b", b as u64),
                        ("A_prime", ap as u64),
                        ("v_prime", vp as u64),
                        ("b_prime", bp as u64),
                    ]);
                    ("inst-let", tc.env.store.mk(ExprNode::Let(ap, vp, bp)))
                }
                ExprNode::Proj(c, i, x) => {
                    let xp = self.instantiate_memo(tc, x, (xs, s), k)?;
                    fs.extend([
                        ("c", c as u64),
                        ("i", i as u64),
                        ("x", x as u64),
                        ("x_prime", xp as u64),
                    ]);
                    ("inst-proj", tc.env.store.mk(ExprNode::Proj(c, i, xp)))
                }
                ExprNode::BVar(_) => {
                    return Err(KernelError::operational(
                        "substitution index out of range".into(),
                    ));
                }
                node => {
                    return Self::unsupported(&format!(
                        "inst cannot carry {node:?} (expression {e}, cutoff {k})"
                    ))
                }
            }
        };
        if name != "inst-skip" && name != "inst-var" {
            fs.push(("e_prime", out as u64));
        }
        self.provide_structural(tc, name, &fs)?;
        Ok(out)
    }
    pub(super) fn get_expr(&mut self, tc: &TypeChecker<'_>, a: u64, i: usize, e: E) -> R<()> {
        let key = self.key("get", &[], [a, i as u64, e as u64]);
        if self.memo.contains_key(&key) {
            return Ok(());
        }
        self.get_expr_uncached(tc, a, i, e)?;
        self.memo_insert(key, 0);
        Ok(())
    }
    fn get_expr_uncached(&mut self, tc: &TypeChecker<'_>, a: u64, i: usize, e: E) -> R<()> {
        let Some((p, tail)) = self.expression_arrays[a as usize] else {
            return Err(KernelError::operational("array index".into()));
        };
        let mut len = 1;
        let mut cur = p;
        while let Some((prev, _)) = self.expression_arrays[cur as usize] {
            len += 1;
            cur = prev;
        }
        if i >= len {
            return Err(KernelError::operational("array index".into()));
        }
        let last = i + 1 == len;
        if !last {
            self.get_expr(tc, p, i, e)?;
        }
        let mut fs = vec![("a", a), ("p", p), ("e", e as u64), ("i", i as u64)];
        if !last {
            fs.push(("tail", tail as u64));
        }
        self.provide_structural(tc, if last { "get-last" } else { "get-prev" }, &fs)
    }
    pub fn abstract_vars(
        &mut self,
        tc: &mut TypeChecker<'_>,
        e: E,
        xs: &[E],
        d: u64,
        k: u32,
    ) -> R<E> {
        self.atomic(|r| {
            for (j, &x) in xs.iter().enumerate() {
                if !matches!(tc.env.store.node(x), ExprNode::FVar(_))
                    || r.fvb(tc, x)? != d + xs.len() as u64 - j as u64
                {
                    return Err(KernelError::operational("abstraction telescope".into()));
                }
            }
            let s = r.expression_array(xs);
            r.abstract_vars_memo(tc, e, (xs, s, d), k, &mut Default::default())
        })
    }
    fn abstract_vars_memo(
        &mut self,
        tc: &mut TypeChecker<'_>,
        e: E,
        telescope: (&[E], u64, u64),
        k: u32,
        bounds: &mut fvars::Bounds,
    ) -> R<E> {
        let (_, s, d) = telescope;
        let key = self.key("abs", &[], [e as u64, d, k as u64, s]);
        if let Some(&out) = self.memo.get(&key) {
            return Ok(out as E);
        }
        let out = self.abstract_vars_uncached(tc, e, telescope, k, bounds)?;
        self.memo_insert(key, out as u64);
        Ok(out)
    }
    /// The telescope is `(xs, s, d)`, with `s` the array of `xs`. No variable is registered
    /// during the walk, so all of it shares the free-variable bounds.
    fn abstract_vars_uncached(
        &mut self,
        tc: &mut TypeChecker<'_>,
        e: E,
        telescope: (&[E], u64, u64),
        k: u32,
        bounds: &mut fvars::Bounds,
    ) -> R<E> {
        let (xs, s, d) = telescope;
        let mut fs = Vec::with_capacity(12);
        fs.extend([("e", e as u64), ("s", s), ("d", d), ("k", k as u64)]);
        let bound = self.fvb_shared(tc, e, bounds)?;
        let (name, out) = if bound <= d {
            ("abs-skip", e)
        } else {
            match tc.env.store.node(e) {
                ExprNode::FVar(_) => {
                    let ty = tc.env.store.local_decl(e).unwrap().ty;
                    fs.extend([("A", ty as u64), ("fv_level", bound - 1)]);
                    if let Some(j) = xs.iter().position(|&x| x == e) {
                        self.get_expr(tc, s, j, e)?;
                        fs.push(("j", j as u64));
                        ("abs-hit", tc.env.store.bvar(k + j as u32))
                    } else {
                        ("abs-keep", e)
                    }
                }
                ExprNode::App(f, a) => {
                    let fp = self.abstract_vars_memo(tc, f, telescope, k, bounds)?;
                    let ap = self.abstract_vars_memo(tc, a, telescope, k, bounds)?;
                    fs.extend([
                        ("f", f as u64),
                        ("a", a as u64),
                        ("f_prime", fp as u64),
                        ("a_prime", ap as u64),
                    ]);
                    ("abs-app", tc.env.store.app(fp, ap))
                }
                ExprNode::Lam(a, b) | ExprNode::Pi(a, b) => {
                    let ap = self.abstract_vars_memo(tc, a, telescope, k, bounds)?;
                    let bp = self.abstract_vars_memo(tc, b, telescope, k + 1, bounds)?;
                    fs.extend([
                        ("A", a as u64),
                        ("b", b as u64),
                        ("A_prime", ap as u64),
                        ("b_prime", bp as u64),
                    ]);
                    if matches!(tc.env.store.node(e), ExprNode::Lam(..)) {
                        ("abs-lam", tc.env.store.lam(ap, bp))
                    } else {
                        ("abs-pi", tc.env.store.pi(ap, bp))
                    }
                }
                ExprNode::Let(a, v, b) => {
                    let ap = self.abstract_vars_memo(tc, a, telescope, k, bounds)?;
                    let vp = self.abstract_vars_memo(tc, v, telescope, k, bounds)?;
                    let bp = self.abstract_vars_memo(tc, b, telescope, k + 1, bounds)?;
                    fs.extend([
                        ("A", a as u64),
                        ("v", v as u64),
                        ("b", b as u64),
                        ("A_prime", ap as u64),
                        ("v_prime", vp as u64),
                        ("b_prime", bp as u64),
                    ]);
                    ("abs-let", tc.env.store.mk(ExprNode::Let(ap, vp, bp)))
                }
                ExprNode::Proj(c, i, x) => {
                    let xp = self.abstract_vars_memo(tc, x, telescope, k, bounds)?;
                    fs.extend([
                        ("c", c as u64),
                        ("i", i as u64),
                        ("x", x as u64),
                        ("x_prime", xp as u64),
                    ]);
                    ("abs-proj", tc.env.store.mk(ExprNode::Proj(c, i, xp)))
                }
                _ => return Self::unsupported("abs outside base calculus"),
            }
        };
        if name != "abs-skip" && name != "abs-keep" {
            fs.push(("e_prime", out as u64));
        }
        self.provide_structural(tc, name, &fs)?;
        Ok(out)
    }
    pub fn instantiate_lparams(
        &mut self,
        tc: &mut TypeChecker<'_>,
        e: E,
        ps: &[N],
        ls: &[L],
    ) -> R<E> {
        self.atomic(|r| r.instantiate_lparams_memo(tc, e, ps, ls))
    }
    fn instantiate_lparams_memo(
        &mut self,
        tc: &mut TypeChecker<'_>,
        e: E,
        ps: &[N],
        ls: &[L],
    ) -> R<E> {
        let args = std::iter::once(e as u64).chain(ls.iter().map(|&l| l as u64));
        let key = self.key("linst", ps, args);
        if let Some(&out) = self.memo.get(&key) {
            return Ok(out as E);
        }
        let out = self.instantiate_lparams_uncached(tc, e, ps, ls)?;
        self.memo_insert(key, out as u64);
        Ok(out)
    }
    fn instantiate_lparams_uncached(
        &mut self,
        tc: &mut TypeChecker<'_>,
        e: E,
        ps: &[N],
        ls: &[L],
    ) -> R<E> {
        if tc.env.store.has_fvar(e) {
            return Err(KernelError::operational(
                "LInst of free variable term".into(),
            ));
        }
        let us = self.level_array(ls);
        let mut fs = vec![("e", e as u64), ("us", us)];
        let (name, out) = if !tc.env.store.has_lparam(e) {
            ("linst-skip", e)
        } else {
            match tc.env.store.node(e) {
                ExprNode::Sort(l) => {
                    let lp = self.linst(tc, l, ps, ls)?;
                    fs.extend([("l", l as u64), ("l_prime", lp as u64)]);
                    ("linst-sort", tc.env.store.sort(lp))
                }
                ExprNode::Const(c, vs) => {
                    let old = tc.env.store.llist(vs).to_vec();
                    let new = self.linst_array(tc, &old, ps, ls)?;
                    let vs = self.level_array(&old);
                    let vp = self.level_array(&new);
                    fs.extend([("c", c as u64), ("vs", vs), ("vs_prime", vp)]);
                    ("linst-const", tc.env.store.cnst(c, &new))
                }
                ExprNode::App(f, a) => {
                    let fp = self.instantiate_lparams(tc, f, ps, ls)?;
                    let ap = self.instantiate_lparams(tc, a, ps, ls)?;
                    fs.extend([
                        ("f", f as u64),
                        ("a", a as u64),
                        ("f_prime", fp as u64),
                        ("a_prime", ap as u64),
                    ]);
                    ("linst-app", tc.env.store.app(fp, ap))
                }
                ExprNode::Lam(a, b) | ExprNode::Pi(a, b) => {
                    let ap = self.instantiate_lparams(tc, a, ps, ls)?;
                    let bp = self.instantiate_lparams(tc, b, ps, ls)?;
                    fs.extend([
                        ("A", a as u64),
                        ("b", b as u64),
                        ("A_prime", ap as u64),
                        ("b_prime", bp as u64),
                    ]);
                    if matches!(tc.env.store.node(e), ExprNode::Lam(..)) {
                        ("linst-lam", tc.env.store.lam(ap, bp))
                    } else {
                        ("linst-pi", tc.env.store.pi(ap, bp))
                    }
                }
                ExprNode::Let(a, v, b) => {
                    let ap = self.instantiate_lparams(tc, a, ps, ls)?;
                    let vp = self.instantiate_lparams(tc, v, ps, ls)?;
                    let bp = self.instantiate_lparams(tc, b, ps, ls)?;
                    fs.extend([
                        ("A", a as u64),
                        ("v", v as u64),
                        ("b", b as u64),
                        ("A_prime", ap as u64),
                        ("v_prime", vp as u64),
                        ("b_prime", bp as u64),
                    ]);
                    ("linst-let", tc.env.store.mk(ExprNode::Let(ap, vp, bp)))
                }
                ExprNode::Proj(c, i, x) => {
                    let xp = self.instantiate_lparams(tc, x, ps, ls)?;
                    fs.extend([
                        ("c", c as u64),
                        ("i", i as u64),
                        ("x", x as u64),
                        ("x_prime", xp as u64),
                    ]);
                    ("linst-proj", tc.env.store.mk(ExprNode::Proj(c, i, xp)))
                }
                _ => return Self::unsupported("LInst outside base calculus"),
            }
        };
        if name != "linst-skip" {
            fs.push(("e_prime", out as u64));
        }
        self.structural_scoped(tc, ps, name, &fs)?;
        Ok(out)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::env::Env;

    #[test]
    fn a_walk_checks_its_whole_input_first() {
        let mut env = Env::default();
        let ty = env.store.sort(0);
        let body = env.store.bvar(0);
        let options = crate::tc::Options {
            unfold_theorems: false,
        };
        let mut tc = TypeChecker::new(&mut env, options);
        let mut r = Recording::new();
        let x = r.fresh(&mut tc, ty, 0).unwrap();
        let y = r.fresh(&mut tc, ty, 1).unwrap();
        let foreign = tc.env.store.mk_fvar(ty, None);
        let before = r.clone();
        let mut inst = |e, xs: &[E]| r.instantiate(&mut tc, e, xs, 0).map_err(|e| e.0);
        assert_eq!(inst(body, &[body]).unwrap_err(), "open substitution");
        assert!(inst(body, &[foreign]).is_err());
        // The term may be closed otherwise, and its variable deep inside.
        assert!(inst(foreign, &[x]).is_err());
        assert_eq!(inst(body, &[x]), Ok(x));
        let mut abs = |e, xs: &[E], d| r.abstract_vars(&mut tc, e, xs, d, 0).map_err(|e| e.0);
        for (xs, d) in [(&[ty][..], 0), (&[x], 1), (&[x, y], 0)] {
            assert_eq!(abs(x, xs, d).unwrap_err(), "abstraction telescope");
        }
        assert!(abs(foreign, &[x], 0).is_err());
        assert_eq!(abs(x, &[x], 0), Ok(body));
        assert!(r.rules.len() > before.rules.len());
    }
}
