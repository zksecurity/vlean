use super::*;
use crate::env::ConstKind;
impl Recording {
    pub(super) fn literal_member(
        &self,
        tc: &TypeChecker<'_>,
        member: Option<N>,
        field: &'static str,
        index: usize,
        fields: &mut Vec<(&'static str, u64)>,
        premises: &mut Vec<(usize, u64)>,
    ) -> R<()> {
        let info = member.and_then(|id| tc.env.get(id)).ok_or_else(|| {
            KernelError::not_applicable(format!("missing literal package member {field}"))
        })?;
        fields.push((field, info.name.into()));
        premises.push((index, self.constant_fact_rank(info)?));
        Ok(())
    }

    pub fn infer(&mut self, tc: &mut TypeChecker<'_>, e: E, infer_only: bool) -> R<(E, u64)> {
        self.atomic(|r| {
            let query = Query::Type(e, infer_only);
            if let Some(provider) = r.lookup(query) {
                return Ok(provider);
            }
            r.fvb(tc, e)?;
            let (ty, rank) = match r.prior_typing(tc, e, infer_only)? {
                Some(provider) => provider,
                None => r.infer_recorded(tc, e, infer_only)?,
            };
            r.remember(query, ty, rank);
            Ok((ty, rank))
        })
    }
    fn infer_recorded(&mut self, tc: &mut TypeChecker<'_>, e: E, infer_only: bool) -> R<(E, u64)> {
        if tc.env.store.lbr(e) != 0 {
            return Err(KernelError::operational(
                "loose bound variable in judgment".into(),
            ));
        }
        let prefix = if infer_only { "infer" } else { "check" };
        let mut fs = vec![("e", e as u64)];
        let mut ps = vec![];
        let (suffix, ty) = match tc.env.store.node(e) {
            ExprNode::FVar(_) => {
                let d = tc
                    .env
                    .store
                    .local_decl(e)
                    .ok_or_else(|| KernelError::operational("unknown free variable".into()))?;
                if d.value.is_some() {
                    return Self::unsupported("let-bound free variable");
                }
                fs.extend([("A", d.ty as u64), ("d", self.fvb(tc, e)? - 1)]);
                ("fvar", d.ty)
            }
            ExprNode::Sort(l) => {
                if !infer_only && tc.env.store.levels.undef_param(l, &self.scope).is_some() {
                    return Err(KernelError::operational(
                        "undeclared universe parameter".into(),
                    ));
                }
                let sl = tc.env.store.levels.succ(l);
                let ty = tc.env.store.sort(sl);
                fs.extend([("l", l as u64), ("succ_l", sl as u64), ("T", ty as u64)]);
                ("sort", ty)
            }
            ExprNode::Const(c, ll) => {
                let info = tc
                    .env
                    .get(c)
                    .cloned()
                    .ok_or_else(|| KernelError::operational("unknown constant".into()))?;
                let us = tc.env.store.llist(ll).to_vec();
                if us.len() != info.lparams.len() {
                    return Err(KernelError::operational("universe arity".into()));
                }
                if !infer_only
                    && us
                        .iter()
                        .any(|&l| tc.env.store.levels.undef_param(l, &self.scope).is_some())
                {
                    return Err(KernelError::operational(
                        "undeclared universe parameter".into(),
                    ));
                }
                let ty = self.instantiate_lparams_simplifying(tc, info.ty, &info.lparams, &us)?;
                let us = self.level_array(&us);
                fs.extend([
                    ("c", c as u64),
                    ("us", us),
                    ("n", info.lparams.len() as u64),
                    ("t", info.ty as u64),
                    ("T", ty as u64),
                ]);
                ps.push((0, self.constant_fact_rank(&info)?));
                ("const", ty)
            }
            ExprNode::App(f, a) => {
                let (ft, fr) = self.infer(tc, f, infer_only)?;
                let (p, rp) = self.reduce(tc, ft, true)?;
                let ExprNode::Pi(a_ty, b) = tc.env.store.node(p) else {
                    return Err(KernelError::operational("function expected".into()));
                };
                ps.push((0, fr));
                self.optional_red(ft, p, rp, 1, &mut ps)?;
                fs.extend([
                    ("f", f as u64),
                    ("a", a as u64),
                    ("F", ft as u64),
                    ("P", p as u64),
                    ("A", a_ty as u64),
                    ("B", b as u64),
                ]);
                let mut form = "app";
                if !infer_only {
                    let (at, ar) = self.infer(tc, a, false)?;
                    ps.push((2, ar));
                    fs.push(("A_prime", at as u64));
                    if at != a_ty {
                        // `infer_app` compares in eager mode for an `eagerReduce _ _`
                        // argument. `check-app` takes a fact that holds in eager mode;
                        // `check-app-open` one outside it, for any other argument.
                        let saved = tc.set_eager(tc.is_eager_reduce(a));
                        let result = if crate::lenient::skip(crate::lenient::Check::ForgeDefEq) {
                            Ok(self
                                .attempt(|s| s.defeq_mode(tc, at, a_ty))
                                .unwrap_or((1, true)))
                        } else {
                            self.defeq_mode(tc, at, a_ty)
                        };
                        tc.set_eager(saved);
                        let (rank, strict) = result?;
                        ps.push((3, rank));
                        if !strict {
                            self.open_argument(tc, a)?;
                            form = "app-open";
                        }
                    }
                }
                let ty = self.instantiate(tc, b, &[a], 0)?;
                let args = self.expression_array(&[a]);
                fs.extend([("R", ty as u64), ("args", args), ("nil", 0)]);
                (form, ty)
            }
            ExprNode::Lam(a, b) | ExprNode::Pi(a, b) => {
                let lam = matches!(tc.env.store.node(e), ExprNode::Lam(..));
                fs.extend([("A", a as u64), ("b", b as u64)]);
                let mut u = None;
                if !infer_only || !lam {
                    let (s, sr) = self.infer(tc, a, infer_only)?;
                    let (sort_u, red) = self.reduce(tc, s, true)?;
                    let ExprNode::Sort(ul) = tc.env.store.node(sort_u) else {
                        return Err(KernelError::operational("type expected".into()));
                    };
                    ps.push((0, sr));
                    self.optional_red(s, sort_u, red, 1, &mut ps)?;
                    fs.extend([("S", s as u64), ("sort_u", sort_u as u64), ("u", ul as u64)]);
                    u = Some(ul);
                }
                let (x, d) = self.proof_binder(tc, a, &[e])?;
                let args = self.expression_array(&[x]);
                let bp = self.instantiate(tc, b, &[x], 0)?;
                let (bt, br) = self.infer(tc, bp, infer_only)?;
                fs.extend([
                    ("x", x as u64),
                    ("d", d),
                    ("args", args),
                    ("nil", 0),
                    ("b_prime", bp as u64),
                ]);
                if lam {
                    ps.push((if infer_only { 0 } else { 2 }, br));
                    let body = self.abstract_vars(tc, bt, &[x], d, 0)?;
                    if self.fvb(tc, body)? > d {
                        return Err(KernelError::operational("abstraction freshness".into()));
                    }
                    let ty = tc.env.store.pi(a, body);
                    fs.extend([("B_prime", bt as u64), ("B", body as u64), ("P", ty as u64)]);
                    ("lam", ty)
                } else {
                    ps.push((2, br));
                    let (sort_v, red) = self.reduce(tc, bt, true)?;
                    self.optional_red(bt, sort_v, red, 3, &mut ps)?;
                    let ExprNode::Sort(v) = tc.env.store.node(sort_v) else {
                        return Err(KernelError::operational("type expected".into()));
                    };
                    // `infer_pi`: `mk_imax` of the domain and body sorts.
                    let im = self.limaxs(tc, u.unwrap(), v)?;
                    let ty = tc.env.store.sort(im);
                    fs.extend([
                        ("S_prime", bt as u64),
                        ("sort_v", sort_v as u64),
                        ("v", v as u64),
                        ("imax_uv", im as u64),
                        ("T", ty as u64),
                    ]);
                    ("pi", ty)
                }
            }
            ExprNode::Let(a, v, b) => {
                fs.extend([("A", a as u64), ("v", v as u64), ("b", b as u64)]);
                if !infer_only {
                    let (s, sr) = self.infer(tc, a, false)?;
                    let (sort_u, red) = self.reduce(tc, s, true)?;
                    let ExprNode::Sort(u) = tc.env.store.node(sort_u) else {
                        return Err(KernelError::operational("type expected".into()));
                    };
                    ps.push((0, sr));
                    self.optional_red(s, sort_u, red, 1, &mut ps)?;
                    let (vt, vr) = self.infer(tc, v, false)?;
                    ps.push((2, vr));
                    self.optional_eq(tc, vt, a, 3, &mut ps)?;
                    fs.extend([
                        ("S", s as u64),
                        ("sort_u", sort_u as u64),
                        ("u", u as u64),
                        ("V", vt as u64),
                    ]);
                }
                let bp = self.instantiate(tc, b, &[v], 0)?;
                let (ty, tr) = self.infer(tc, bp, infer_only)?;
                ps.push((if infer_only { 0 } else { 4 }, tr));
                let args = self.expression_array(&[v]);
                fs.extend([
                    ("b_prime", bp as u64),
                    ("T", ty as u64),
                    ("args", args),
                    ("nil", 0),
                ]);
                ("let", ty)
            }
            ExprNode::Proj(..) => return self.record_projection(tc, e, infer_only),
            node @ (ExprNode::NatLit(_) | ExprNode::StrLit(_)) => {
                let (form, primitive) = if matches!(node, ExprNode::NatLit(_)) {
                    ("nat", tc.env.prims.nat)
                } else {
                    ("string", tc.env.prims.string)
                };
                let id =
                    primitive.ok_or_else(|| KernelError::not_applicable("missing literal type"))?;
                let info = tc
                    .env
                    .get(id)
                    .ok_or_else(|| KernelError::not_applicable("unknown literal type"))?;
                if !info.lparams.is_empty() {
                    return Self::unsupported("primitive literal type has universe parameters");
                }
                ps.push((0, self.constant_fact_rank(info)?));
                let declaration_type = info.ty;
                let p = &tc.env.prims;
                self.literal_member(tc, p.nat_zero, "nat_zero", 1, &mut fs, &mut ps)?;
                self.literal_member(tc, p.nat_succ, "nat_succ", 2, &mut fs, &mut ps)?;
                if form == "string" {
                    self.literal_member(
                        tc,
                        p.string_of_list,
                        "string_of_list",
                        3,
                        &mut fs,
                        &mut ps,
                    )?;
                    self.literal_member(tc, p.list_nil, "list_nil", 4, &mut fs, &mut ps)?;
                    self.literal_member(tc, p.list_cons, "list_cons", 5, &mut fs, &mut ps)?;
                    self.literal_member(tc, p.char_of_nat, "char_of_nat", 6, &mut fs, &mut ps)?;
                }
                let ty = tc.env.store.cnst(id, &[]);
                fs.extend([
                    ("c", id as u64),
                    ("t", declaration_type as u64),
                    ("us", 0),
                    ("T", ty as u64),
                ]);
                (form, ty)
            }
            ExprNode::BVar(_) => unreachable!("typing rejects loose variables"),
        };
        let source = match tc.env.store.node(e) {
            ExprNode::Const(c, _) => Some(tc.env.get(c).unwrap().lparams.as_slice()),
            _ => None,
        };
        let rank = self.push_in_scope(
            &format!("{prefix}-{suffix}"),
            &fs,
            &ps,
            true,
            0,
            (Some(tc), source),
        )?;
        Ok((ty, rank))
    }
    pub(super) fn compose(
        &mut self,
        tc: &TypeChecker<'_>,
        e: E,
        mid: E,
        out: E,
        first: Option<u64>,
        second: Option<u64>,
    ) -> R<Option<u64>> {
        if e == out {
            return Ok(None);
        }
        match (first, second) {
            (Some(a), Some(b)) if e != mid && mid != out => self
                .push(
                    tc,
                    "red-trans",
                    &[("e", e as u64), ("e1", mid as u64), ("e2", out as u64)],
                    &[(0, a), (1, b)],
                    true,
                )
                .map(Some),
            (Some(a), _) => Ok(Some(a)),
            (_, Some(b)) => Ok(Some(b)),
            _ => Err(KernelError::operational("missing reduction step".into())),
        }
    }
    /// Contract an application of a syntactic function.
    pub(super) fn beta_step(&mut self, tc: &mut TypeChecker<'_>, e: E) -> R<(E, u64)> {
        let ExprNode::App(f, a) = tc.env.store.node(e) else {
            return Self::unsupported("beta needs an application");
        };
        let ExprNode::Lam(ty, b) = tc.env.store.node(f) else {
            return Self::unsupported("beta needs a function");
        };
        let out = self.instantiate(tc, b, &[a], 0)?;
        let args = self.expression_array(&[a]);
        let rank = self.push(
            tc,
            "red-beta",
            &[
                ("e", e as u64),
                ("f", f as u64),
                ("a", a as u64),
                ("A", ty as u64),
                ("b", b as u64),
                ("e_prime", out as u64),
                ("args", args),
                ("nil", 0),
            ],
            &[],
            true,
        )?;
        Ok((out, rank))
    }
    pub fn unfold(&mut self, tc: &mut TypeChecker<'_>, e: E) -> R<(E, Option<u64>)> {
        self.atomic(|r| r.unfold_recorded(tc, e, &mut Refusal::Other))
    }
    fn unfold_recorded(
        &mut self,
        tc: &mut TypeChecker<'_>,
        e: E,
        stuck: &mut Refusal,
    ) -> R<(E, Option<u64>)> {
        if let Some(guard::Primitive::Binary { .. }) = Self::primitive_application(tc, e) {
            let (out, rank) = self.delta_nat(tc, e)?;
            return Ok((out, Some(rank)));
        }
        match tc.env.store.node(e) {
            ExprNode::Const(c, _) if tc.env.prims.nat_ops.contains_key(&c) => {
                Self::unsupported("a pinned primitive unfolds only applied to two arguments")
            }
            ExprNode::Const(c, ll) => {
                let info = tc
                    .env
                    .get(c)
                    .cloned()
                    .ok_or_else(|| KernelError::operational("unknown constant".into()))?;
                let value = match info.kind {
                    ConstKind::Def { value, .. } => value,
                    ConstKind::Thm { .. } if tc.opts.unfold_theorems => {
                        return Self::unsupported("theorem unfolding")
                            .map_err(|e| e.with_refusal(Refusal::TheoremUnfolding))
                    }
                    _ => return Ok((e, None)),
                };
                let us = tc.env.store.llist(ll).to_vec();
                if us.len() != info.lparams.len() {
                    return Err(KernelError::operational("universe arity".into()));
                }
                let out = self.instantiate_lparams_simplifying(tc, value, &info.lparams, &us)?;
                let us = self.level_array(&us);
                let q = self.constant_fact_rank(&info)?;
                let r = self.push_in_scope(
                    "red-delta",
                    &[
                        ("e", e as u64),
                        ("v", value as u64),
                        ("t", info.ty as u64),
                        ("e_prime", out as u64),
                        ("c", c as u64),
                        ("us", us),
                        ("n", info.lparams.len() as u64),
                    ],
                    &[(0, q), (1, q)],
                    true,
                    0,
                    (Some(tc), Some(&info.lparams)),
                )?;
                Ok((out, Some(r)))
            }
            ExprNode::App(f, a) => {
                let (fp, r) = self.unfold_recorded(tc, f, stuck)?;
                if f == fp {
                    return Ok((e, None));
                }
                let out = tc.env.store.app(fp, a);
                let rank = self.push(
                    tc,
                    "red-app",
                    &[
                        ("e", e as u64),
                        ("f", f as u64),
                        ("a", a as u64),
                        ("f_prime", fp as u64),
                        ("e_prime", out as u64),
                    ],
                    &[(0, r.unwrap())],
                    true,
                )?;
                Ok((out, Some(rank)))
            }
            ExprNode::Proj(..) => self.try_projection(tc, e, Reduction::Whnf, stuck),
            _ => Ok((e, None)),
        }
    }
    fn try_projection(
        &mut self,
        tc: &mut TypeChecker<'_>,
        e: E,
        subject_mode: Reduction,
        stuck: &mut Refusal,
    ) -> R<(E, Option<u64>)> {
        match self.attempt(|r| r.record_projection_reduction(tc, e, subject_mode)) {
            Ok((out, rank)) => Ok((out, Some(rank))),
            Err(err) if err.is_not_applicable() => {
                *stuck = err.refusal();
                Ok((e, None))
            }
            Err(err) => Err(err),
        }
    }
    pub fn reduce(&mut self, tc: &mut TypeChecker<'_>, e: E, delta: bool) -> R<(E, Option<u64>)> {
        self.reduce_explained(tc, e, delta, &mut Refusal::Other)
    }
    pub(super) fn reduce_explained(
        &mut self,
        tc: &mut TypeChecker<'_>,
        e: E,
        delta: bool,
        stuck: &mut Refusal,
    ) -> R<(E, Option<u64>)> {
        self.reduce_mode(tc, e, delta.into(), stuck)
    }

    pub(crate) fn reduce_mode(
        &mut self,
        tc: &mut TypeChecker<'_>,
        e: E,
        mode: Reduction,
        stuck: &mut Refusal,
    ) -> R<(E, Option<u64>)> {
        *stuck = Refusal::Other;
        self.atomic(|r| {
            let query = Query::Reduce(e, mode);
            if let Some((out, rank)) = r.lookup(query) {
                return Ok((out, Some(rank)));
            }
            if let Some(reason) = tc.cached_stuck_reduction(e, mode, &r.scope) {
                *stuck = reason;
                return Ok((e, None));
            }
            let result = r.reduce_recorded(tc, e, mode, stuck)?;
            // A stuck application or projection has no Red provider to retain.
            // Its refusal survives rollback of the speculative witness rows.
            if result == (e, None)
                && matches!(tc.env.store.node(e), ExprNode::App(..) | ExprNode::Proj(..))
            {
                if let Some(cache) = &mut tc.stuck_reductions {
                    cache.insert((e, mode), *stuck);
                }
            }
            // Preserve any refusal explaining where normalization stopped.
            if let (Some(rank), Refusal::Other) = (result.1, *stuck) {
                r.remember(query, result.0, rank);
            }
            Ok(result)
        })
    }
    fn reduce_recorded(
        &mut self,
        tc: &mut TypeChecker<'_>,
        e: E,
        mode: Reduction,
        stuck: &mut Refusal,
    ) -> R<(E, Option<u64>)> {
        let Reduction::Core {
            cheap_rec,
            cheap_proj,
        } = mode
        else {
            // whnf performs cheap reduction on the complete application before
            // taking one head-delta step. Normalizing the partial function
            // first can expose bodies the kernel never unfolds.
            let (mid, first) = self.reduce_mode(tc, e, Reduction::FULL_PROJ, stuck)?;
            if mid != e {
                let (out, second) = self.reduce_explained(tc, mid, true, stuck)?;
                return Ok((out, self.compose(tc, e, mid, out, first, second)?));
            }
            if let Some((out, rank)) = self.reduce_nat_value(tc, e)? {
                return Ok((out, Some(rank)));
            }
            if tc.is_delta(e).is_some() {
                let (mid, first) = self.delta_step(tc, e)?;
                let (out, second) = self.reduce_explained(tc, mid, true, stuck)?;
                return Ok((out, self.compose(tc, e, mid, out, first, second)?));
            }
            return Ok((e, None));
        };
        let (mid, first) = match tc.env.store.node(e) {
            ExprNode::Let(a, v, b) => {
                let out = self.instantiate(tc, b, &[v], 0)?;
                let args = self.expression_array(&[v]);
                let r = self.push(
                    tc,
                    "red-zeta",
                    &[
                        ("e", e as u64),
                        ("A", a as u64),
                        ("v", v as u64),
                        ("b", b as u64),
                        ("e_prime", out as u64),
                        ("args", args),
                        ("nil", 0),
                    ],
                    &[],
                    true,
                )?;
                (out, Some(r))
            }
            ExprNode::App(f, a) => {
                // whnf_core tries iota with the entire argument spine. The
                // rule carries all arguments following the major premise.
                let head = tc.env.store.app_fn(f);
                // Quotient witnesses use the saturated eliminator, then
                // red-app for trailing arguments. This also exposes the
                // constructor-element premise in the quotient mutation tests.
                let constant_spine = match tc.env.store.node(head) {
                    ExprNode::Const(c, _) => !matches!(
                        tc.env.get(c).map(|info| &info.kind),
                        Some(ConstKind::Quot(_))
                    ),
                    _ => false,
                };
                let (fp, fr) = if constant_spine {
                    (f, None)
                } else {
                    self.reduce_mode(tc, f, mode, stuck)?
                };
                if fp != f {
                    let out = tc.env.store.app(fp, a);
                    let r = self.push(
                        tc,
                        "red-app",
                        &[
                            ("e", e as u64),
                            ("f", f as u64),
                            ("a", a as u64),
                            ("f_prime", fp as u64),
                            ("e_prime", out as u64),
                        ],
                        &[(0, fr.unwrap())],
                        true,
                    )?;
                    (out, Some(r))
                } else if matches!(tc.env.store.node(f), ExprNode::Lam(..)) {
                    let (out, r) = self.beta_step(tc, e)?;
                    (out, Some(r))
                } else {
                    match self.attempt(|r| {
                        r.record_iota(tc, e, if cheap_rec { mode } else { Reduction::Whnf })
                    }) {
                        Ok((out, rank)) => (out, Some(rank)),
                        Err(error) if error.is_not_applicable() => {
                            if let ExprNode::Const(c, _) = tc.env.store.node(head) {
                                if matches!(
                                    tc.env.get(c).map(|x| &x.kind),
                                    Some(ConstKind::Rec { .. } | ConstKind::Quot(_))
                                ) && tc.whnf_core(e, cheap_rec, cheap_proj)? != e
                                {
                                    return Err(error);
                                }
                            }
                            if error.refusal() != Refusal::Other {
                                *stuck = error.refusal();
                            }
                            return Ok((e, None));
                        }
                        Err(error) => return Err(error),
                    }
                }
            }
            ExprNode::Proj(..) => self.try_projection(
                tc,
                e,
                if cheap_proj { mode } else { Reduction::Whnf },
                stuck,
            )?,
            ExprNode::FVar(_)
                if tc
                    .env
                    .store
                    .local_decl(e)
                    .is_some_and(|d| d.value.is_some()) =>
            {
                return Self::unsupported("let-bound free variable reduction")
            }
            _ => return Ok((e, None)),
        };
        if mid == e {
            return Ok((e, None));
        }
        let (out, second) = self.reduce_mode(tc, mid, mode, stuck)?;
        let r = self.compose(tc, e, mid, out, first, second)?;
        Ok((out, r))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn stuck_reduction_survives_witness_rollback_but_errors_are_retried() {
        let mut env = crate::env::Env::default();
        let prop = env.store.sort(0);
        let ty = env.store.levels.succ(0);
        let type_ = env.store.sort(ty);
        env.add(crate::env::ConstInfo {
            name: 99,
            lparams: vec![],
            ty: type_,
            kind: ConstKind::Thm { value: prop },
        });
        let theorem = env.store.cnst(99, &[]);
        let body = env.store.bvar(0);
        let identity = env.store.lam(type_, body);
        let redex = env.store.app(identity, theorem);
        let projection = env.store.mk(ExprNode::Proj(1, 0, redex));
        let mut tc = TypeChecker::new(
            &mut env,
            crate::tc::Options {
                unfold_theorems: true,
            },
        );
        tc.stuck_reductions = Some(Default::default());
        let mut r = Recording::new();
        r.set_row_limit(Some(0));
        assert!(r.reduce(&mut tc, projection, true).is_err());
        assert!(r.row_limit_hit());
        assert_eq!(tc.cached_stuck_reduction(projection, true, &[]), None);

        r.set_row_limit(None);
        let cp = r.checkpoint();
        let mut reason = Refusal::Other;
        assert_eq!(
            r.reduce_explained(&mut tc, projection, true, &mut reason)
                .unwrap(),
            (projection, None)
        );
        assert_eq!(reason, Refusal::TheoremUnfolding);
        r.rollback(cp);
        // Recomputing the major's beta step would exceed this budget.
        r.set_row_limit(Some(0));
        reason = Refusal::Other;
        assert_eq!(
            r.reduce_explained(&mut tc, projection, true, &mut reason)
                .unwrap(),
            (projection, None)
        );
        assert_eq!(reason, Refusal::TheoremUnfolding);
        assert!(!r.row_limit_hit());
        assert!(r.rules().is_empty());
    }
}
