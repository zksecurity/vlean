//! Simplifying universe instantiation (`docs/rules.md` section 3.10).
//!
//! Lean's `instantiate_lparams` rebuilds a `max` or `imax` node whose children changed with
//! `mk_max` or `mk_imax`, which simplify. The recorder re-runs the port's own decisions
//! (`Levels::max_case`, `Levels::imax_case`) and records the branch the port takes, so the
//! certified result is the port's result; every emission checks this and fails otherwise.
use super::*;
use crate::level::{IMaxCase, MaxCase};

impl Recording {
    /// `LInstS(e, us) = e'`: the kernel's `instantiate_lparams(e, ps, ls)`.
    pub fn instantiate_lparams_simplifying(
        &mut self,
        tc: &mut TypeChecker<'_>,
        e: E,
        ps: &[N],
        ls: &[L],
    ) -> R<E> {
        let out = self.atomic(|r| r.linsts(tc, e, ps, ls))?;
        if out != tc.env.store.instantiate_lparams(e, ps, ls) {
            return Err(KernelError::operational(
                "simplifying universe instantiation differs from the kernel's".into(),
            ));
        }
        Ok(out)
    }

    fn linsts(&mut self, tc: &mut TypeChecker<'_>, e: E, ps: &[N], ls: &[L]) -> R<E> {
        let args = std::iter::once(e as u64)
            .chain(ls.iter().map(|&l| l as u64))
            .collect();
        let key = self.key("linsts", ps, args);
        if let Some(&out) = self.memo.get(&key) {
            return Ok(out as E);
        }
        let out = self.linsts_uncached(tc, e, ps, ls)?;
        self.memo_insert(key, out as u64);
        Ok(out)
    }

    fn linsts_uncached(&mut self, tc: &mut TypeChecker<'_>, e: E, ps: &[N], ls: &[L]) -> R<E> {
        if tc.env.store.has_fvar(e) {
            return Err(KernelError::operational(
                "LInstS of free variable term".into(),
            ));
        }
        let us = self.level_array(ls);
        let mut fs = vec![("e", e as u64), ("us", us)];
        let (name, out) = if !tc.env.store.has_lparam(e) {
            ("linsts-skip", e)
        } else {
            match tc.env.store.node(e) {
                ExprNode::Sort(l) => {
                    let lp = self.linstls(tc, l, ps, ls)?;
                    fs.extend([("l", l as u64), ("l_prime", lp as u64)]);
                    ("linsts-sort", tc.env.store.sort(lp))
                }
                ExprNode::Const(c, vs) => {
                    let old = tc.env.store.llist(vs).to_vec();
                    let new = self.linstas(tc, &old, ps, ls)?;
                    let vs = self.level_array(&old);
                    let vp = self.level_array(&new);
                    fs.extend([("c", c as u64), ("vs", vs), ("vs_prime", vp)]);
                    ("linsts-const", tc.env.store.cnst(c, &new))
                }
                ExprNode::App(f, a) => {
                    let fp = self.linsts(tc, f, ps, ls)?;
                    let ap = self.linsts(tc, a, ps, ls)?;
                    fs.extend([
                        ("f", f as u64),
                        ("a", a as u64),
                        ("f_prime", fp as u64),
                        ("a_prime", ap as u64),
                    ]);
                    ("linsts-app", tc.env.store.app(fp, ap))
                }
                ExprNode::Lam(a, b) | ExprNode::Pi(a, b) => {
                    let ap = self.linsts(tc, a, ps, ls)?;
                    let bp = self.linsts(tc, b, ps, ls)?;
                    fs.extend([
                        ("A", a as u64),
                        ("b", b as u64),
                        ("A_prime", ap as u64),
                        ("b_prime", bp as u64),
                    ]);
                    if matches!(tc.env.store.node(e), ExprNode::Lam(..)) {
                        ("linsts-lam", tc.env.store.lam(ap, bp))
                    } else {
                        ("linsts-pi", tc.env.store.pi(ap, bp))
                    }
                }
                ExprNode::Let(a, v, b) => {
                    let ap = self.linsts(tc, a, ps, ls)?;
                    let vp = self.linsts(tc, v, ps, ls)?;
                    let bp = self.linsts(tc, b, ps, ls)?;
                    fs.extend([
                        ("A", a as u64),
                        ("v", v as u64),
                        ("b", b as u64),
                        ("A_prime", ap as u64),
                        ("v_prime", vp as u64),
                        ("b_prime", bp as u64),
                    ]);
                    ("linsts-let", tc.env.store.mk(ExprNode::Let(ap, vp, bp)))
                }
                ExprNode::Proj(c, i, x) => {
                    let xp = self.linsts(tc, x, ps, ls)?;
                    fs.extend([
                        ("c", c as u64),
                        ("i", i as u64),
                        ("x", x as u64),
                        ("x_prime", xp as u64),
                    ]);
                    ("linsts-proj", tc.env.store.mk(ExprNode::Proj(c, i, xp)))
                }
                _ => return Self::unsupported("LInstS outside base calculus"),
            }
        };
        if name != "linsts-skip" {
            fs.push(("e_prime", out as u64));
        }
        self.structural(name, &fs)?;
        self.rules.last_mut().unwrap().source_scope = Some(ps.to_vec());
        Ok(out)
    }

    /// `LInstLS(l, us) = l'`: the kernel's level `instantiate(l, ps, ls)`.
    fn linstls(&mut self, tc: &mut TypeChecker<'_>, l: L, ps: &[N], ls: &[L]) -> R<L> {
        let args = std::iter::once(l as u64)
            .chain(ls.iter().map(|&l| l as u64))
            .collect();
        let key = self.key("linstls", ps, args);
        if let Some(&out) = self.memo.get(&key) {
            return Ok(out as L);
        }
        let out = self.linstls_uncached(tc, l, ps, ls)?;
        self.memo_insert(key, out as u64);
        Ok(out)
    }

    fn linstls_uncached(&mut self, tc: &mut TypeChecker<'_>, l: L, ps: &[N], ls: &[L]) -> R<L> {
        let us = self.level_array(ls);
        let mut fs = vec![("l", l as u64), ("us", us)];
        let node = tc.env.store.levels.node(l);
        let (name, out) = if !tc.env.store.levels.has_param(l) {
            ("linstls-skip", l)
        } else {
            match node {
                LevelNode::Param(n) => {
                    let i = ps.iter().position(|&p| p == n).ok_or_else(|| {
                        KernelError::operational("undeclared universe parameter".into())
                    })?;
                    let u = *ls
                        .get(i)
                        .ok_or_else(|| KernelError::operational("universe arity".into()))?;
                    self.get_level(us, i, u)?;
                    fs.extend([("i", i as u64), ("u", u as u64)]);
                    ("linstls-param", u)
                }
                LevelNode::Succ(a) => {
                    let ap = self.linstls(tc, a, ps, ls)?;
                    fs.extend([("a", a as u64), ("a_prime", ap as u64)]);
                    ("linstls-succ", tc.env.store.levels.succ(ap))
                }
                LevelNode::Max(a, b) | LevelNode::IMax(a, b) => {
                    let max = matches!(node, LevelNode::Max(..));
                    let ap = self.linstls(tc, a, ps, ls)?;
                    let bp = self.linstls(tc, b, ps, ls)?;
                    fs.extend([
                        ("a", a as u64),
                        ("b", b as u64),
                        ("a_prime", ap as u64),
                        ("b_prime", bp as u64),
                    ]);
                    // The kernel's `update_max` keeps a node whose children are unchanged; the
                    // plain combination case then names that same node.
                    let unchanged = ap == a && bp == b;
                    let out = match (max, unchanged) {
                        (true, true) => self.lmaxs_plain(tc, a, b)?,
                        (false, true) => self.limaxs_plain(tc, a, b)?,
                        (true, false) => self.lmaxs(tc, ap, bp)?,
                        (false, false) => self.limaxs(tc, ap, bp)?,
                    };
                    if unchanged && out != l {
                        return Err(KernelError::operational(
                            "unchanged level node is not hash-consed".into(),
                        ));
                    }
                    (if max { "linstls-max" } else { "linstls-imax" }, out)
                }
                LevelNode::Zero => unreachable!("zero has no parameters"),
            }
        };
        if !matches!(name, "linstls-skip" | "linstls-param") {
            fs.push(("l_prime", out as u64));
        }
        self.structural(name, &fs)?;
        self.rules.last_mut().unwrap().source_scope = Some(ps.to_vec());
        Ok(out)
    }

    /// `LInstAS(vs, us) = vs'`, entry by entry.
    fn linstas(&mut self, tc: &mut TypeChecker<'_>, vs: &[L], ps: &[N], ls: &[L]) -> R<Vec<L>> {
        let vs_id = self.level_array(vs);
        let ls_id = self.level_array(ls);
        let key = self.key("linstas", ps, vec![vs_id, ls_id]);
        if let Some(out) = self.memo_arrays.get(&key) {
            return Ok(out.clone());
        }
        let us = self.level_array(ls);
        let mut out = vec![];
        self.structural("linstas-nil", &[("vs", 0), ("us", us), ("vs_prime", 0)])?;
        self.rules.last_mut().unwrap().source_scope = Some(ps.to_vec());
        for (i, &u) in vs.iter().enumerate() {
            let up = self.linstls(tc, u, ps, ls)?;
            let p = self.level_array(&vs[..i]);
            let pp = self.level_array(&out);
            out.push(up);
            let v = self.level_array(&vs[..=i]);
            let vp = self.level_array(&out);
            self.structural(
                "linstas-snoc",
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
            self.rules.last_mut().unwrap().source_scope = Some(ps.to_vec());
        }
        self.memo_array_insert(key, out.clone());
        Ok(out)
    }

    /// `LOffset(l) = (base, k)`: `l` is `succ^k base` and `base` is not a successor.
    fn loffset(&mut self, tc: &TypeChecker<'_>, l: L) -> R<(L, u64)> {
        let key = self.key("loffset", &[], vec![l as u64]);
        if let Some(&packed) = self.memo.get(&key) {
            return Ok(((packed >> 32) as L, packed & u64::from(u32::MAX)));
        }
        let (base, k) = match tc.env.store.levels.node(l) {
            LevelNode::Succ(a) => {
                let (base, k) = self.loffset(tc, a)?;
                self.structural(
                    "loffset-succ",
                    &[
                        ("l", l as u64),
                        ("a", a as u64),
                        ("base", base as u64),
                        ("k", k),
                    ],
                )?;
                (base, k + 1)
            }
            _ => {
                self.structural("loffset-base", &[("l", l as u64)])?;
                (l, 0)
            }
        };
        if k > u64::from(u32::MAX) {
            return Err(KernelError::operational("level offset overflow".into()));
        }
        self.memo_insert(key, (u64::from(base) << 32) | k);
        Ok((base, k))
    }

    /// `LMaxS(a, b) = out` by the branch of `mk_max` that the port takes.
    fn lmaxs(&mut self, tc: &mut TypeChecker<'_>, a: L, b: L) -> R<L> {
        let case = tc.env.store.levels.max_case(a, b);
        let out = tc.env.store.levels.max(a, b);
        let key = self.key("lmaxs", &[], vec![a as u64, b as u64, out as u64]);
        if self.memo.contains_key(&key) {
            return Ok(out);
        }
        let (name, mut fs) = match case {
            MaxCase::Explicit | MaxCase::Offset => {
                let (base_a, ka) = self.loffset(tc, a)?;
                let (base_b, kb) = self.loffset(tc, b)?;
                let mut fs = vec![("ka", ka), ("kb", kb), ("out", out as u64)];
                if case == MaxCase::Explicit {
                    fs.extend([("base_a", base_a as u64), ("base_b", base_b as u64)]);
                    ("lmax-explicit", fs)
                } else {
                    fs.push(("base", base_a as u64));
                    ("lmax-offset", fs)
                }
            }
            MaxCase::Same => ("lmax-same", vec![]),
            MaxCase::ZeroLeft => ("lmax-zero-l", vec![]),
            MaxCase::ZeroRight => ("lmax-zero-r", vec![]),
            MaxCase::AbsorbRight | MaxCase::AbsorbLeft => {
                let outer = if case == MaxCase::AbsorbRight { b } else { a };
                let LevelNode::Max(x, y) = tc.env.store.levels.node(outer) else {
                    unreachable!("absorption by a maximum")
                };
                let name = if case == MaxCase::AbsorbRight {
                    "lmax-absorb-r"
                } else {
                    "lmax-absorb-l"
                };
                (name, vec![("x", x as u64), ("y", y as u64)])
            }
            MaxCase::Plain => ("lmax-plain", vec![("out", out as u64)]),
        };
        fs.push(("a", a as u64));
        if case != MaxCase::Same {
            fs.push(("b", b as u64));
        }
        self.structural(name, &fs)?;
        self.memo_insert(key, 0);
        Ok(out)
    }

    /// The plain case `LMaxS(a, b) = max a b`, used where the kernel keeps an unchanged node.
    fn lmaxs_plain(&mut self, tc: &mut TypeChecker<'_>, a: L, b: L) -> R<L> {
        let out = tc.env.store.levels.mk(LevelNode::Max(a, b));
        let key = self.key("lmaxs", &[], vec![a as u64, b as u64, out as u64]);
        if !self.memo.contains_key(&key) {
            self.structural(
                "lmax-plain",
                &[("a", a as u64), ("b", b as u64), ("out", out as u64)],
            )?;
            self.memo_insert(key, 0);
        }
        Ok(out)
    }

    /// `LIMaxS(a, b) = out` by the branch of `mk_imax` that the port takes.
    fn limaxs(&mut self, tc: &mut TypeChecker<'_>, a: L, b: L) -> R<L> {
        let case = tc.env.store.levels.imax_case(a, b);
        let out = tc.env.store.levels.imax(a, b);
        let key = self.key("limaxs", &[], vec![a as u64, b as u64, out as u64]);
        if self.memo.contains_key(&key) {
            return Ok(out);
        }
        let mut fs = vec![("a", a as u64)];
        let name = match case {
            IMaxCase::NotZero => {
                if self.lmaxs(tc, a, b)? != out {
                    return Err(KernelError::operational(
                        "imax of a nonzero level differs from max".into(),
                    ));
                }
                fs.extend([("b", b as u64), ("out", out as u64)]);
                "limax-pos"
            }
            IMaxCase::ZeroRight => {
                fs.push(("b", b as u64));
                "limax-zero-r"
            }
            IMaxCase::ZeroLeft => {
                fs.push(("b", b as u64));
                "limax-zero-l"
            }
            IMaxCase::OneLeft => {
                fs.extend([("b", b as u64), ("z", crate::level::ZERO as u64)]);
                "limax-one-l"
            }
            IMaxCase::Same => "limax-same",
            IMaxCase::Plain => {
                fs.extend([("b", b as u64), ("out", out as u64)]);
                "limax-plain"
            }
        };
        self.structural(name, &fs)?;
        self.memo_insert(key, 0);
        Ok(out)
    }

    /// The plain case `LIMaxS(a, b) = imax a b`, used where the kernel keeps an unchanged node.
    fn limaxs_plain(&mut self, tc: &mut TypeChecker<'_>, a: L, b: L) -> R<L> {
        let out = tc.env.store.levels.mk(LevelNode::IMax(a, b));
        let key = self.key("limaxs", &[], vec![a as u64, b as u64, out as u64]);
        if !self.memo.contains_key(&key) {
            self.structural(
                "limax-plain",
                &[("a", a as u64), ("b", b as u64), ("out", out as u64)],
            )?;
            self.memo_insert(key, 0);
        }
        Ok(out)
    }
}
