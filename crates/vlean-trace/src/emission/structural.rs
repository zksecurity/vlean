use super::*;
impl Recording {
    pub fn instantiate(&mut self, tc: &mut TypeChecker<'_>, e: E, xs: &[E], k: u32) -> R<E> {
        self.atomic(|r| r.instantiate_memo(tc, e, xs, k))
    }
    fn instantiate_memo(&mut self, tc: &mut TypeChecker<'_>, e: E, xs: &[E], k: u32) -> R<E> {
        let args = [e as u64, k as u64]
            .into_iter()
            .chain(xs.iter().map(|&e| e as u64))
            .collect();
        let key = self.key("inst", &[], args);
        if let Some(&out) = self.memo.get(&key) {
            return Ok(out as E);
        }
        let out = self.instantiate_uncached(tc, e, xs, k)?;
        self.memo_insert(key, out as u64);
        Ok(out)
    }
    fn instantiate_uncached(&mut self, tc: &mut TypeChecker<'_>, e: E, xs: &[E], k: u32) -> R<E> {
        if xs.iter().any(|&x| tc.env.store.lbr(x) != 0) {
            return Err(KernelError::operational("open substitution".into()));
        }
        self.fvb(tc, e)?;
        for &x in xs {
            self.fvb(tc, x)?;
        }
        let s = self.expression_array(xs);
        let mut fs = vec![("e", e as u64), ("s", s), ("k", k as u64)];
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
                        let ap = self.instantiate(tc, a, xs, k)?;
                        fs.push(("a_prime", ap as u64));
                        ("inst-app-skip-fn", tc.env.store.app(f, ap))
                    } else if tc.env.store.lbr(a) <= k {
                        let fp = self.instantiate(tc, f, xs, k)?;
                        fs.push(("f_prime", fp as u64));
                        ("inst-app-skip-arg", tc.env.store.app(fp, a))
                    } else {
                        let fp = self.instantiate(tc, f, xs, k)?;
                        let ap = self.instantiate(tc, a, xs, k)?;
                        fs.extend([("f_prime", fp as u64), ("a_prime", ap as u64)]);
                        ("inst-app", tc.env.store.app(fp, ap))
                    }
                }
                ExprNode::Lam(a, b) | ExprNode::Pi(a, b) => {
                    let skip = tc.env.store.lbr(a) <= k;
                    let ap = if skip {
                        a
                    } else {
                        let ap = self.instantiate(tc, a, xs, k)?;
                        fs.push(("A_prime", ap as u64));
                        ap
                    };
                    let bp = self.instantiate(tc, b, xs, k + 1)?;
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
                    let ap = self.instantiate(tc, a, xs, k)?;
                    let vp = self.instantiate(tc, v, xs, k)?;
                    let bp = self.instantiate(tc, b, xs, k + 1)?;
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
                    let xp = self.instantiate(tc, x, xs, k)?;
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
        let key = self.key("get", &[], vec![a, i as u64, e as u64]);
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
        self.atomic(|r| r.abstract_vars_memo(tc, e, xs, d, k))
    }
    fn abstract_vars_memo(
        &mut self,
        tc: &mut TypeChecker<'_>,
        e: E,
        xs: &[E],
        d: u64,
        k: u32,
    ) -> R<E> {
        let args = [e as u64, d, k as u64]
            .into_iter()
            .chain(xs.iter().map(|&e| e as u64))
            .collect();
        let key = self.key("abs", &[], args);
        if let Some(&out) = self.memo.get(&key) {
            return Ok(out as E);
        }
        let out = self.abstract_vars_uncached(tc, e, xs, d, k)?;
        self.memo_insert(key, out as u64);
        Ok(out)
    }
    fn abstract_vars_uncached(
        &mut self,
        tc: &mut TypeChecker<'_>,
        e: E,
        xs: &[E],
        d: u64,
        k: u32,
    ) -> R<E> {
        for (j, &x) in xs.iter().enumerate() {
            if !matches!(tc.env.store.node(x), ExprNode::FVar(_))
                || self.fvb(tc, x)? != d + xs.len() as u64 - j as u64
            {
                return Err(KernelError::operational("abstraction telescope".into()));
            }
        }
        let s = self.expression_array(xs);
        let mut fs = vec![("e", e as u64), ("s", s), ("d", d), ("k", k as u64)];
        let (name, out) = if self.fvb(tc, e)? <= d {
            ("abs-skip", e)
        } else {
            match tc.env.store.node(e) {
                ExprNode::FVar(_) => {
                    let ty = tc.env.store.local_decl(e).unwrap().ty;
                    fs.extend([("A", ty as u64), ("fv_level", self.fvb(tc, e)? - 1)]);
                    if let Some(j) = xs.iter().position(|&x| x == e) {
                        self.get_expr(tc, s, j, e)?;
                        fs.push(("j", j as u64));
                        ("abs-hit", tc.env.store.bvar(k + j as u32))
                    } else {
                        ("abs-keep", e)
                    }
                }
                ExprNode::App(f, a) => {
                    let fp = self.abstract_vars(tc, f, xs, d, k)?;
                    let ap = self.abstract_vars(tc, a, xs, d, k)?;
                    fs.extend([
                        ("f", f as u64),
                        ("a", a as u64),
                        ("f_prime", fp as u64),
                        ("a_prime", ap as u64),
                    ]);
                    ("abs-app", tc.env.store.app(fp, ap))
                }
                ExprNode::Lam(a, b) | ExprNode::Pi(a, b) => {
                    let ap = self.abstract_vars(tc, a, xs, d, k)?;
                    let bp = self.abstract_vars(tc, b, xs, d, k + 1)?;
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
                    let ap = self.abstract_vars(tc, a, xs, d, k)?;
                    let vp = self.abstract_vars(tc, v, xs, d, k)?;
                    let bp = self.abstract_vars(tc, b, xs, d, k + 1)?;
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
                    let xp = self.abstract_vars(tc, x, xs, d, k)?;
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
        let args = std::iter::once(e as u64)
            .chain(ls.iter().map(|&l| l as u64))
            .collect();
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
