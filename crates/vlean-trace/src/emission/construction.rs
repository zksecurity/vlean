use super::*;

impl Recording {
    pub fn concat(&mut self, left: &[E], right: &[E]) -> R<u64> {
        self.concat_with(None, left, right)
    }
    pub(super) fn concat_with(
        &mut self,
        tc: Option<&TypeChecker<'_>>,
        left: &[E],
        right: &[E],
    ) -> R<u64> {
        self.atomic(|r| {
            let a = r.expression_array(left);
            let mut b = 0;
            let mut out = a;
            r.structural_once(tc, "concat-nil", &[("a", a), ("b", b)])?;
            for &x in right {
                let (p, q) = (b, out);
                b = r.expression_snoc(p, x);
                out = r.expression_snoc(q, x);
                r.structural_once(
                    tc,
                    "concat-snoc",
                    &[
                        ("a", a),
                        ("b", b),
                        ("p", p),
                        ("out", out),
                        ("q", q),
                        ("x", x as u64),
                    ],
                )?;
            }
            Ok(out)
        })
    }

    pub fn apps(&mut self, tc: &mut TypeChecker<'_>, head: E, args: &[E]) -> R<E> {
        self.atomic(|r| {
            let mut xs = 0;
            let mut out = head;
            r.structural_once(Some(tc), "apps-nil", &[("f", head as u64), ("xs", 0)])?;
            for &x in args {
                let (p, g) = (xs, out);
                xs = r.expression_snoc(p, x);
                out = tc.env.store.app(g, x);
                r.structural_once(
                    Some(tc),
                    "apps-snoc",
                    &[
                        ("f", head as u64),
                        ("xs", xs),
                        ("p", p),
                        ("x", x as u64),
                        ("g", g as u64),
                        ("out", out as u64),
                    ],
                )?;
            }
            Ok(out)
        })
    }

    /// Close registered locals in binder order. Each binder's carried type is
    /// copied syntactically, and the body is abstracted once at that binder.
    pub fn close_telescope(
        &mut self,
        tc: &mut TypeChecker<'_>,
        e: E,
        locals: &[E],
        pi: bool,
    ) -> R<E> {
        self.atomic(|r| {
            if tc.env.store.lbr(e) != 0 {
                return Self::unsupported("telescope closing input has loose bound variables");
            }
            let mut xs = r.expression_array(locals);
            let mut current = e;
            let mut frames = Vec::with_capacity(locals.len());
            while let Some((p, x)) = r.expression_arrays[xs as usize] {
                let (depth, ty) = r
                    .free_variables
                    .get(&x)
                    .map(|v| (v.level, v.ty))
                    .ok_or_else(|| {
                        KernelError::operational("unregistered telescope binder".into())
                    })?;
                let args = r.expression_array(&[x]);
                let body = r.abstract_vars(tc, current, &[x], depth, 0)?;
                if r.fvb(tc, body)? > depth {
                    return Self::unsupported("telescope closing left a free variable");
                }
                let wrapped = if pi {
                    tc.env.store.pi(ty, body)
                } else {
                    tc.env.store.lam(ty, body)
                };
                frames.push([
                    ("e", current as u64),
                    ("xs", xs),
                    ("p", p),
                    ("x", x as u64),
                    ("A", ty as u64),
                    ("d", depth),
                    ("nil", 0),
                    ("args", args),
                    ("body", body as u64),
                    ("wrapped", wrapped as u64),
                ]);
                current = wrapped;
                xs = p;
            }
            let nil_rule = if pi { "close-pi-nil" } else { "close-lam-nil" };
            let snoc_rule = if pi {
                "close-pi-snoc"
            } else {
                "close-lam-snoc"
            };
            r.provide_structural(tc, nil_rule, &[("e", current as u64), ("xs", 0)])?;
            for frame in frames.into_iter().rev() {
                let mut fields = frame.to_vec();
                fields.push(("out", current as u64));
                r.provide_structural(tc, snoc_rule, &fields)?;
            }
            Ok(current)
        })
    }

    pub(super) fn binder_tail(
        &mut self,
        tc: &TypeChecker<'_>,
        term: E,
        count: usize,
        pi: bool,
    ) -> R<E> {
        let mut frames = Vec::new();
        let mut current = term;
        for n in (1..=count).rev() {
            let body = match tc.env.store.node(current) {
                ExprNode::Pi(_, b) if pi => b,
                ExprNode::Lam(_, b) if !pi => b,
                _ => return Recording::unsupported("missing syntactic binder"),
            };
            frames.push((current, body, n as u64));
            current = body;
        }
        let (nil, step) = if pi {
            ("pi-tail-nil", "pi-tail-step")
        } else {
            ("lam-tail-nil", "lam-tail-step")
        };
        self.provide_structural(tc, nil, &[("t", current as u64)])?;
        for (cursor, body, n) in frames.into_iter().rev() {
            self.provide_structural(
                tc,
                step,
                &[
                    ("t", cursor as u64),
                    ("body", body as u64),
                    ("tail", current as u64),
                    ("n", n),
                ],
            )?;
        }
        Ok(current)
    }

    pub(super) fn reverse(&mut self, tc: &TypeChecker<'_>, xs: &[E]) -> R<Vec<E>> {
        let mut reversed = Vec::new();
        let mut p = 0;
        let mut prev = 0;
        self.provide_structural(tc, "reverse-nil", &[("xs", 0)])?;
        for &x in xs {
            let args = self.expression_array(&[x]);
            let out = self.concat_with(Some(tc), &[x], &reversed)?;
            let xs = self.expression_snoc(p, x);
            self.provide_structural(
                tc,
                "reverse-snoc",
                &[
                    ("xs", xs),
                    ("p", p),
                    ("x", x as u64),
                    ("prev", prev),
                    ("out", out),
                    ("args", args),
                    ("nil", 0),
                ],
            )?;
            reversed.insert(0, x);
            p = xs;
            prev = out;
        }
        Ok(reversed)
    }
}
