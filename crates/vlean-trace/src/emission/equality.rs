use super::*;
impl Recording {
    /// Identify universe occurrences with equal kernel normal forms, then let the port
    /// compare the resulting expressions. This check is not part of the witness, even on
    /// success.
    pub(crate) fn result_agrees(
        &mut self,
        tc: &mut TypeChecker<'_>,
        expected: E,
        actual: E,
    ) -> R<bool> {
        let cp = self.checkpoint();
        let result = (|| {
            let mut representatives = Vec::new();
            let mut memo = std::collections::HashMap::new();
            let a = self.canonical_result(tc, expected, &mut representatives, &mut memo)?;
            let b = self.canonical_result(tc, actual, &mut representatives, &mut memo)?;
            tc.is_def_eq(a, b)
        })();
        self.rollback(cp);
        result
    }

    fn canonical_result(
        &mut self,
        tc: &mut TypeChecker<'_>,
        e: E,
        representatives: &mut Vec<L>,
        memo: &mut std::collections::HashMap<E, E>,
    ) -> R<E> {
        if let Some(&r) = memo.get(&e) {
            return Ok(r);
        }
        let node = match tc.env.store.node(e) {
            ExprNode::Sort(l) => ExprNode::Sort(self.canonical_level(tc, l, representatives)?),
            ExprNode::Const(c, ls) => {
                let ls = tc.env.store.llist(ls).to_vec();
                let ls: Vec<_> = ls
                    .into_iter()
                    .map(|l| self.canonical_level(tc, l, representatives))
                    .collect::<R<Vec<_>>>()?;
                ExprNode::Const(c, tc.env.store.mk_llist(&ls))
            }
            ExprNode::App(a, b) | ExprNode::Lam(a, b) | ExprNode::Pi(a, b) => {
                let a = self.canonical_result(tc, a, representatives, memo)?;
                let b = self.canonical_result(tc, b, representatives, memo)?;
                match tc.env.store.node(e) {
                    ExprNode::App(..) => ExprNode::App(a, b),
                    ExprNode::Lam(..) => ExprNode::Lam(a, b),
                    _ => ExprNode::Pi(a, b),
                }
            }
            ExprNode::Let(a, v, b) => ExprNode::Let(
                self.canonical_result(tc, a, representatives, memo)?,
                self.canonical_result(tc, v, representatives, memo)?,
                self.canonical_result(tc, b, representatives, memo)?,
            ),
            ExprNode::Proj(c, i, a) => {
                ExprNode::Proj(c, i, self.canonical_result(tc, a, representatives, memo)?)
            }
            n => n,
        };
        let r = tc.env.store.mk(node);
        memo.insert(e, r);
        Ok(r)
    }

    fn canonical_level(
        &mut self,
        tc: &mut TypeChecker<'_>,
        l: L,
        representatives: &mut Vec<L>,
    ) -> R<L> {
        for &r in representatives.iter() {
            let cp = self.checkpoint();
            let equal = self.level_eq(tc, l, r);
            self.rollback(cp);
            if match equal {
                Ok(_) => true,
                Err(e) if e.is_not_applicable() => false,
                Err(e) => return Err(e),
            } {
                return Ok(r);
            }
        }
        representatives.push(l);
        Ok(l)
    }

    /// Returns zero without emitting a fact for identical ids; callers must omit
    /// the optional premise in that case. Non-reflexive successes return a rank.
    pub fn defeq(&mut self, tc: &mut TypeChecker<'_>, a: E, b: E) -> R<u64> {
        Ok(self.defeq_mode(tc, a, b)?.0)
    }

    /// `defeq` with the strictness of the fact: whether it holds in the kernel's
    /// eager-reduction mode. In eager mode only strict facts are found or derived.
    pub(super) fn defeq_mode(&mut self, tc: &mut TypeChecker<'_>, a: E, b: E) -> R<(u64, bool)> {
        if a == b {
            return Ok((0, true));
        }
        let eager = tc.eager();
        for strict in [true, false] {
            if strict || !eager {
                if let Some((_, rank)) = self.lookup(Query::Equal(a, b, strict)) {
                    return Ok((rank, strict));
                }
            }
        }
        let result = self.attempt(|s| match s.prior_equality(tc, a, b, eager)? {
            Some(provider) => Ok(provider),
            None => {
                let rank = s.defeq_core(tc, a, b)?;
                Ok((rank, s.strict_fact(a, b, rank)))
            }
        });
        let (rank, strict) = result.map_err(|error| {
            // Tiny mismatches are common in successful searches. Back off
            // only after substantial work has actually been thrown away.
            const DISCARDED_ROWS: usize = 8192;
            if error.is_not_applicable()
                && self
                    .discarded_in_congruence
                    .is_some_and(|n| n >= DISCARDED_ROWS)
            {
                return error.stop_congruence();
            }
            error
        })?;
        if eager && !strict {
            return Err(KernelError::operational(
                "eager comparison produced a fact outside eager mode".into(),
            ));
        }
        self.remember(Query::Equal(a, b, strict), b, rank);
        Ok((rank, strict))
    }

    /// A fact that holds in eager mode, as `red-iota-k`, `red-quot-*` and `eta-fields` need:
    /// their facts carry no mode.
    pub(super) fn strict_defeq(&mut self, tc: &mut TypeChecker<'_>, a: E, b: E) -> R<u64> {
        let saved = tc.set_eager(true);
        let result = self.defeq_mode(tc, a, b);
        tc.set_eager(saved);
        Ok(result?.0)
    }

    /// The non-eager bus also accepts every strict provider. This comparison is
    /// independent of the mode of the judgment that requested it.
    pub(super) fn compare_types(
        &mut self,
        tc: &mut TypeChecker<'_>,
        left: E,
        right: E,
        index: usize,
        premises: &mut Vec<(usize, u64)>,
    ) -> R<()> {
        let saved = tc.set_eager(false);
        let result = self.optional_eq(tc, left, right, index, premises);
        tc.set_eager(saved);
        result
    }

    /// Whether the `DefEq(a, b)` fact at `rank` holds in eager mode.
    pub(super) fn strict_fact(&self, a: E, b: E, rank: u64) -> bool {
        a == b
            || self.memo.contains_key(&self.key(
                "strict-defeq",
                &[],
                vec![a as u64, b as u64, rank],
            ))
    }

    pub(super) fn mark_strict(&mut self, a: E, b: E, rank: u64) {
        let key = self.key("strict-defeq", &[], vec![a as u64, b as u64, rank]);
        self.memo_insert(key, 1);
    }

    /// Push a `DefEq` rule row for `DefEq(a, b)`. `equalities` are its `DefEq` premises
    /// `(index, left, right)`; the row is strict unless it uses a free-variable exemption or
    /// one of them is not.
    #[allow(clippy::too_many_arguments)]
    pub(super) fn push_defeq(
        &mut self,
        tc: &mut TypeChecker<'_>,
        rule: &str,
        conclusion: (E, E),
        fields: Vec<(&'static str, u64)>,
        premises: &[(usize, u64)],
        equalities: &[(usize, E, E)],
        exempt: bool,
    ) -> R<u64> {
        self.push_defeq_scoped(
            tc, rule, conclusion, fields, premises, equalities, exempt, None,
        )
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn push_defeq_scoped(
        &mut self,
        tc: &mut TypeChecker<'_>,
        rule: &str,
        (a, b): (E, E),
        mut fields: Vec<(&'static str, u64)>,
        premises: &[(usize, u64)],
        equalities: &[(usize, E, E)],
        exempt: bool,
        source: Option<&[N]>,
    ) -> R<u64> {
        let strict = !exempt
            && equalities.iter().all(|&(index, x, y)| {
                x == y
                    || premises
                        .iter()
                        .find(|(i, _)| *i == index)
                        .is_some_and(|&(_, rank)| self.strict_fact(x, y, rank))
            });
        if tc.eager() && !strict {
            return Err(KernelError::operational(
                "eager comparison used a free-variable exemption".into(),
            ));
        }
        fields.push(("strict", u64::from(strict)));
        let rank = self.push_in_scope(rule, &fields, premises, true, 0, (Some(tc), source))?;
        if strict {
            self.mark_strict(a, b, rank);
        }
        Ok(rank)
    }

    /// `defeq-symm`: `DefEq(a, b)` from `DefEq(b, a)` at `rank`.
    pub(super) fn push_symm(&mut self, tc: &mut TypeChecker<'_>, a: E, b: E, rank: u64) -> R<u64> {
        self.push_defeq(
            tc,
            "defeq-symm",
            (a, b),
            vec![("a", a as u64), ("b", b as u64)],
            &[(0, rank)],
            &[(0, b, a)],
            false,
        )
    }
    fn defeq_core(&mut self, tc: &mut TypeChecker<'_>, a: E, b: E) -> R<u64> {
        if tc.env.store.lbr(a) != 0 || tc.env.store.lbr(b) != 0 {
            return Err(KernelError::operational("open equality subject".into()));
        }
        // The kernel's quick binding/sort cases precede lazy delta.
        match (tc.env.store.node(a), tc.env.store.node(b)) {
            (ExprNode::Sort(u), ExprNode::Sort(v)) => {
                // With `ForgeLevelLeq`, inequivalent levels get the left side's normal form, as a
                // malicious prover would write it.
                let n = match self.attempt(|r| r.level_eq(tc, u, v)) {
                    Err(error)
                        if error.is_not_applicable()
                            && crate::lenient::skip(crate::lenient::Check::ForgeLevelLeq) =>
                    {
                        self.lnorm(tc, u)?
                    }
                    result => result?,
                };
                return self.push_defeq(
                    tc,
                    "defeq-sort",
                    (a, b),
                    vec![
                        ("a", a as u64),
                        ("b", b as u64),
                        ("u", u as u64),
                        ("v", v as u64),
                        ("n", n as u64),
                    ],
                    &[],
                    &[],
                    false,
                );
            }
            (ExprNode::Lam(at, s), ExprNode::Lam(bt, t))
            | (ExprNode::Pi(at, s), ExprNode::Pi(bt, t)) => {
                let mut ps = vec![];
                self.optional_eq(tc, at, bt, 0, &mut ps)?;
                let (z, d) = self.proof_binder(tc, at, &[a, b])?;
                let args = self.expression_array(&[z]);
                let sp = self.instantiate(tc, s, &[z], 0)?;
                let tp = self.instantiate(tc, t, &[z], 0)?;
                self.optional_eq(tc, sp, tp, 1, &mut ps)?;
                let mut fields = vec![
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
                ];
                let name = if matches!(tc.env.store.node(a), ExprNode::Lam(..)) {
                    let (u, v) = if sp != tp {
                        let (u, left_rank) = self.infer(tc, sp, false)?;
                        let (v, right_rank) = self.infer(tc, tp, false)?;
                        ps.extend([(2, left_rank), (3, right_rank)]);
                        self.compare_types(tc, u, v, 4, &mut ps)?;
                        (u, v)
                    } else {
                        (sp, sp)
                    };
                    fields.extend([("U", u.into()), ("V", v.into())]);
                    "defeq-lam"
                } else {
                    "defeq-pi"
                };
                return self.push_defeq(
                    tc,
                    name,
                    (a, b),
                    fields,
                    &ps,
                    &[(0, at, bt), (1, sp, tp)],
                    false,
                );
            }
            _ => (),
        }
        // Catalogue typing retains literal universe trees. The port's
        // corresponding constants can already be identical after universe
        // simplification; align them by level congruence before delta.
        if let (ExprNode::Const(c, _), ExprNode::Const(d, _)) =
            (tc.env.store.node(a), tc.env.store.node(b))
        {
            if c == d {
                if let Some(rank) = self.alternative(|r| r.congruence(tc, a, b))? {
                    return Ok(rank);
                }
            }
        }
        // The port tries reflection before entering lazy delta. A reversed
        // reduction premise may put the literal on either side of our goal.
        for (term, truth) in [(a, b), (b, a)] {
            if tc.is_const_named(truth, tc.env.prims.bool_true)
                && tc.may_evaluate_closed(term)
                && tc.whnf(term)? == truth
            {
                if let Some(rank) = self.alternative(|r| {
                    let norm = r.reduce(tc, term, true)?;
                    if norm.0 != truth {
                        return Self::unsupported("reflection did not reduce to true");
                    }
                    if term == a {
                        r.reduced_equality(tc, a, b, norm, (b, None))
                    } else {
                        r.reduced_equality(tc, a, b, (a, None), norm)
                    }
                })? {
                    return Ok(rank);
                }
            }
        }
        // Preserve matching instance projections before reducing either side.
        if Self::matching_argument_heads(tc, a, b)
            && Self::primitive_application(tc, a).is_none()
            && Self::primitive_application(tc, b).is_none()
        {
            if let Some(rank) = self.try_early_congruence(tc, a, b)? {
                return Ok(rank);
            }
        }
        // Cheap beta/zeta normalization on both sides precedes proof
        // irrelevance and height-directed delta unfolding.
        let mut left = Refusal::Other;
        let mut right = Refusal::Other;
        let (an, ar) = self.reduce_explained(tc, a, false, &mut left)?;
        let (bn, br) = self.reduce_explained(tc, b, false, &mut right)?;
        if an != a || bn != b {
            return self.reduced_equality(tc, a, b, (an, ar), (bn, br));
        }
        // Restore the port's syntactic quick check for expressions whose
        // only differences are literal (unsimplified) universe trees.
        if let Some(rank) = self.alternative(|r| r.literal_congruence(tc, a, b))? {
            return Ok(rank);
        }
        let ty = tc.infer(a)?;
        if tc.is_prop(ty)? {
            return self.proof_irrelevance(tc, a, b);
        }
        // is_def_eq_offset compares predecessors before arithmetic. In
        // particular, never re-compress a literal we just exposed as succ.
        if let (ExprNode::App(f, _), ExprNode::App(g, _)) =
            (tc.env.store.node(a), tc.env.store.node(b))
        {
            if f == g && tc.is_const_named(f, tc.env.prims.nat_succ) {
                return self.application_congruence(tc, a, b);
            }
        }
        for (literal, other) in [(a, b), (b, a)] {
            if matches!(tc.env.store.node(literal), ExprNode::NatLit(_))
                && matches!(tc.env.store.node(tc.env.store.app_fn(other)), ExprNode::Const(c, _) if Some(c) == tc.env.prims.nat_zero || Some(c) == tc.env.prims.nat_succ)
            {
                if tc.is_nat_zero(literal) != tc.is_nat_zero(other) {
                    return Self::unsupported("different natural constructors");
                }
                if let Some((value, rank)) = self.try_literal_successor(tc, other)? {
                    return if other == a {
                        self.reduced_equality(tc, a, b, (value, Some(rank)), (b, None))
                    } else {
                        self.reduced_equality(tc, a, b, (a, None), (value, Some(rank)))
                    };
                }
                let ctor = self.expand_nat_literal(tc, literal)?;
                return if literal == a {
                    self.reduced_equality(tc, a, b, ctor, (b, None))
                } else {
                    self.reduced_equality(tc, a, b, (a, None), ctor)
                };
            }
        }
        // defeq-string authenticates the literal and the String.ofList head.
        // Retain that syntactic pair while the rule can still be applied.
        for (literal, other) in [(a, b), (b, a)] {
            if let (ExprNode::StrLit(_), ExprNode::App(head, _)) =
                (tc.env.store.node(literal), tc.env.store.node(other))
            {
                if matches!(tc.env.store.node(head),ExprNode::Const(c,us) if Some(c)==tc.env.prims.string_of_list && tc.env.store.llist(us).is_empty())
                {
                    let rank = self.string_equality(tc, literal, other)?;
                    return if literal == a {
                        Ok(rank)
                    } else {
                        self.push_symm(tc, a, b, rank)
                    };
                }
            }
        }
        if tc.may_evaluate_closed(a) && tc.may_evaluate_closed(b) {
            for term in [a, b] {
                if let Some((out, rank)) = self.reduce_nat_value(tc, term)? {
                    let norm = (out, Some(rank));
                    return if term == a {
                        self.reduced_equality(tc, a, b, norm, (b, None))
                    } else {
                        self.reduced_equality(tc, a, b, (a, None), norm)
                    };
                }
            }
        }
        let da = tc.is_delta(a);
        let db = tc.is_delta(b);
        if let (Some(x), Some(y)) = (&da, &db) {
            if x.name == y.name
                && matches!(x.hints(), crate::env::Hints::Regular(_))
                && matches!(tc.env.store.node(a), ExprNode::App(..))
                && matches!(tc.env.store.node(b), ExprNode::App(..))
                && tc.regular_args_equal(a, b)?
            {
                if let Some(r) = self.alternative(|r| r.equal_head_arguments(tc, a, b))? {
                    return Ok(r);
                }
            }
        }
        // In the one-sided delta cases Lean first tries try_unfold_proj_app
        // on the opposite side. Its result may already have the desired head.
        if da.is_some() != db.is_some() {
            let (e, reason) = if da.is_some() {
                (b, &mut right)
            } else {
                (a, &mut left)
            };
            if matches!(
                tc.env.store.node(tc.env.store.app_fn(e)),
                ExprNode::Proj(..)
            ) {
                let norm = self.reduce_mode(tc, e, Reduction::FULL_PROJ, reason)?;
                if norm.0 != e {
                    return if e == a {
                        self.reduced_equality(tc, a, b, norm, (b, None))
                    } else {
                        self.reduced_equality(tc, a, b, (a, None), norm)
                    };
                }
            }
        }
        let order = match (&da, &db) {
            (Some(x), Some(y)) => crate::env::compare_hints(x.hints(), y.hints()),
            (Some(_), None) => -1,
            (None, Some(_)) => 1,
            _ => 0,
        };
        if da.is_some() || db.is_some() {
            // Lazy delta unfolds a primitive without evaluating it in an open comparison
            // outside eager mode, and always below two arguments.
            if order <= 0 && da.is_some() {
                if let Some(Some(rank)) = self.alternative(|r| r.open_unfold(tc, a, b))? {
                    return Ok(rank);
                }
            }
            if order >= 0 && db.is_some() {
                if let Some(Some(rank)) = self.alternative(|r| r.open_unfold(tc, b, a))? {
                    return self.push_symm(tc, a, b, rank);
                }
            }
            let ordered = self.attempt(|r| {
                let (an, ar) = if order <= 0 && da.is_some() {
                    r.delta_step(tc, a)?
                } else {
                    (a, None)
                };
                let (bn, br) = if order >= 0 && db.is_some() {
                    r.delta_step(tc, b)?
                } else {
                    (b, None)
                };
                r.reduced_equality(tc, a, b, (an, ar), (bn, br))
            });
            return match ordered {
                Err(error) if error.is_not_applicable() && da.is_some() && db.is_some() => {
                    // The ordered search can expose a recursor whose normality
                    // K cannot certify. Try a one-sided reduction that reaches
                    // the folded comparison target exactly.
                    for (source, target) in [(a, b), (b, a)] {
                        if let Some(rank) = self.alternative(|r| {
                            let (mid, first) = r.delta_step(tc, source)?;
                            let (out, second) =
                                r.reduce_mode(tc, mid, Reduction::FULL_PROJ, &mut Refusal::Other)?;
                            if out != target {
                                return Self::unsupported(
                                    "one-sided delta did not reach the other side",
                                );
                            }
                            let rank = r.compose(tc, source, mid, out, first, second)?.ok_or_else(
                                || KernelError::operational("missing delta reduction".into()),
                            )?;
                            r.push_reduction(tc, (source, target, out), rank, None)
                        })? {
                            return if source == a {
                                Ok(rank)
                            } else {
                                self.push_symm(tc, a, b, rank)
                            };
                        }
                    }
                    Err(error)
                }
                result => result,
            };
        }
        if let (ExprNode::Proj(c, i, x), ExprNode::Proj(d, j, y)) =
            (tc.env.store.node(a), tc.env.store.node(b))
        {
            if c == d && i == j && tc.lazy_projection_subjects_equal(x, y)? {
                if let Some(rank) = self.alternative(|r| r.congruence(tc, a, b))? {
                    return Ok(rank);
                }
            }
        }
        if [a, b].iter().any(|&e| {
            matches!(
                tc.env.store.node(tc.env.store.app_fn(e)),
                ExprNode::Proj(..)
            )
        }) {
            let (an, ar) = self.reduce_mode(tc, a, Reduction::FULL_PROJ, &mut left)?;
            let (bn, br) = self.reduce_mode(tc, b, Reduction::FULL_PROJ, &mut right)?;
            if an != a || bn != b {
                return self.reduced_equality(tc, a, b, (an, ar), (bn, br));
            }
        }
        // Both projections remained stuck even with a WHNF subject. The
        // remaining projection rule compares their subjects directly.
        if matches!((tc.env.store.node(a), tc.env.store.node(b)),
            (ExprNode::Proj(c, i, _), ExprNode::Proj(d, j, _)) if c == d && i == j)
        {
            if let Some(rank) = self.alternative(|r| r.congruence(tc, a, b))? {
                return Ok(rank);
            }
        }
        let mut app_refusal = None;
        match (tc.env.store.node(a), tc.env.store.node(b)) {
            (ExprNode::Const(c, _), ExprNode::Const(d, _)) if c == d => {
                return self.congruence(tc, a, b)
            }
            (ExprNode::App(..), ExprNode::App(..)) => {
                match self.attempt(|r| r.application_congruence(tc, a, b)) {
                    Ok(rank) => return Ok(rank),
                    Err(error) if error.is_not_applicable() => app_refusal = Some(error),
                    Err(error) => return Err(error),
                }
            }
            (ExprNode::Lam(..), _) => return self.eta(tc, a, b),
            (_, ExprNode::Lam(..)) => {
                let r = self.eta(tc, b, a)?;
                return self.push_symm(tc, a, b, r);
            }
            _ => (),
        }
        if let Some(rank) = self.alternative(|r| r.structure_equality(tc, a, b))? {
            return Ok(rank);
        }
        if let Some(rank) = self.alternative(|r| r.structure_equality(tc, b, a))? {
            return self.push_symm(tc, a, b, rank);
        }
        if let Some(rank) = self.alternative(|r| r.unit_equality(tc, a, b, ty))? {
            return Ok(rank);
        }
        if let Some(error) = app_refusal {
            return Err(error);
        }
        // Inspect the two stuck subjects at the final refusal. Speculative
        // conversions elsewhere in the declaration cannot explain this error.
        let store = &tc.env.store;
        let mut cause = if left == Refusal::Other { right } else { left };
        for subject in [a, b] {
            let head = store.node(store.app_fn(subject));
            let ExprNode::Const(c, _) = head else {
                continue;
            };
            let args = store.app_args(subject);
            if args
                .iter()
                .all(|&e| matches!(store.node(e), ExprNode::NatLit(_)))
            {
                if Some(c) == tc.env.prims.nat_succ && args.len() == 1 {
                    cause = Refusal::NatSuccLiteral;
                    break;
                }
                if let Some(&op) = tc.env.prims.nat_ops.get(&c) {
                    if args.len() == 2 {
                        cause = Refusal::NatOperation(op);
                        break;
                    }
                }
            }
        }
        Err(KernelError::not_applicable(
            "no base equality rule for kernel equality (possible transitivity or extension)",
        )
        .with_refusal(cause))
    }

    pub(super) fn delta_free_spine(&mut self, tc: &mut TypeChecker<'_>, e: E) -> R<(E, u64)> {
        use crate::env::ConstKind;
        if let ExprNode::Const(name, _) = tc.env.store.node(tc.env.store.app_fn(e)) {
            if tc.env.get(name).is_some_and(|info| {
                matches!(info.kind, ConstKind::Def { .. } | ConstKind::Thm { .. })
            }) {
                return Self::unsupported("late equality has an unfoldable head");
            }
        }
        self.record_spine(tc, e)
    }

    fn unit_equality(&mut self, tc: &mut TypeChecker<'_>, a: E, b: E, ty: E) -> R<u64> {
        use crate::env::ConstKind;
        let (a_head, a_args) = self.delta_free_spine(tc, a)?;
        let (b_head, b_args) = self.delta_free_spine(tc, b)?;
        let normal = tc.whnf(ty)?;
        let ExprNode::Const(ind, _) = tc.env.store.node(tc.env.store.app_fn(normal)) else {
            return Self::unsupported("unit-like type has no constant head");
        };
        let Some(info) = tc.env.get(ind).cloned() else {
            return Self::unsupported("unknown unit-like type");
        };
        let ConstKind::Induct {
            num_indices: 0,
            is_rec: false,
            ref ctors,
            ..
        } = info.kind
        else {
            return Self::unsupported("unit-like type must be nonrecursive and unindexed");
        };
        let [ctor] = ctors.as_slice() else {
            return Self::unsupported("unit-like type must have one constructor");
        };
        let ctor = *ctor;
        let Some(constructor) = tc.env.get(ctor) else {
            return Self::unsupported("unit-like constructor is unavailable");
        };
        if !matches!(constructor.kind, ConstKind::Ctor { num_fields: 0, .. }) {
            return Self::unsupported("unit-like constructor has fields");
        }
        let ind_rank = self.constant_fact_rank(&info)?;
        let ctor_rank = self.constant_fact_rank(constructor)?;
        let (ty, a_rank) = self.infer(tc, a, true)?;
        let (reduced, red) = self.reduce(tc, ty, true)?;
        let (head, params) = self.record_spine(tc, reduced)?;
        if !matches!(tc.env.store.node(head), ExprNode::Const(c, _) if c == ind) {
            return Self::unsupported("recorded unit-like type has a different head");
        }
        let (other, b_rank) = self.infer(tc, b, true)?;
        let mut premises = vec![(0, a_rank), (2, ind_rank), (3, ctor_rank), (4, b_rank)];
        self.optional_red(ty, reduced, red, 1, &mut premises)?;
        self.optional_eq(tc, reduced, other, 5, &mut premises)?;
        premises.push((6, self.normal(tc, a, 2)?));
        premises.push((7, self.normal(tc, b, 2)?));
        let check_lambda = matches!(tc.env.store.node(b), ExprNode::Lam(..))
            && matches!(tc.env.store.node(other), ExprNode::Pi(..));
        if check_lambda {
            let (checked, rank) = self.infer(tc, b, false)?;
            if checked != other {
                return Self::unsupported("unit lambda check disagrees with inferred type");
            }
            premises.push((8, rank));
        }
        self.push_defeq(
            tc,
            "defeq-unit",
            (a, b),
            vec![
                ("check_lambda", check_lambda.into()),
                ("a_head", a_head as u64),
                ("a_args", a_args),
                ("b_head", b_head as u64),
                ("b_args", b_args),
                ("a", a as u64),
                ("b", b as u64),
                ("A", ty as u64),
                ("T", reduced as u64),
                ("B", other as u64),
                ("head", head as u64),
                ("params", params),
                ("c", ind as u64),
                ("k", ctor as u64),
            ],
            &premises,
            &[(5, reduced, other)],
            false,
        )
    }

    fn reduced_equality(
        &mut self,
        tc: &mut TypeChecker<'_>,
        a: E,
        b: E,
        (an, ar): (E, Option<u64>),
        (bn, br): (E, Option<u64>),
    ) -> R<u64> {
        // The left reduction already reaches the original right side. Even
        // when both sides stepped, the outer rule takes no equality premise.
        // Reversing an unused proof of b = b could ask for a strict premise
        // when the proof only holds outside eager mode.
        if an == b {
            return self.push_reduction(tc, (a, b, an), ar.unwrap(), None);
        }
        // Nest the two reductions; no DefEq transitivity rule is assumed.
        let inner = if bn != b {
            let rest = if bn != an {
                Some(self.defeq(tc, bn, an)?)
            } else {
                None
            };
            let r = self.push_reduction(tc, (b, an, bn), br.unwrap(), rest)?;
            self.push_symm(tc, an, b, r)?
        } else {
            self.defeq(tc, an, b)?
        };
        if an == a {
            return Ok(inner);
        }
        self.push_reduction(tc, (a, b, an), ar.unwrap(), Some(inner))
    }

    /// Unfold the head, contracting each argument as soon as the head is a function.
    /// Beta after the whole spine was rebuilt would carry the later arguments along twice.
    pub(super) fn delta_step(&mut self, tc: &mut TypeChecker<'_>, e: E) -> R<(E, Option<u64>)> {
        let query = Query::Delta(e);
        if let Some((out, rank)) = self.lookup(query) {
            return Ok((out, Some(rank)));
        }
        let result = self.delta_step_uncached(tc, e)?;
        if let Some(rank) = result.1 {
            self.remember(query, result.0, rank);
        }
        Ok(result)
    }

    fn delta_step_uncached(&mut self, tc: &mut TypeChecker<'_>, e: E) -> R<(E, Option<u64>)> {
        if let Some(super::guard::Primitive::Binary { .. }) = Self::primitive_application(tc, e) {
            let (out, rank) = self.delta_nat(tc, e)?;
            return Ok((out, Some(rank)));
        }
        if let ExprNode::App(f, a) = tc.env.store.node(e) {
            let (fp, r) = self.delta_step(tc, f)?;
            let mid = tc.env.store.app(fp, a);
            let first = self.push(
                tc,
                "red-app",
                &[
                    ("e", e as u64),
                    ("f", f as u64),
                    ("a", a as u64),
                    ("f_prime", fp as u64),
                    ("e_prime", mid as u64),
                ],
                &[(
                    0,
                    r.ok_or_else(|| KernelError::operational("missing delta step".into()))?,
                )],
                true,
            )?;
            if !matches!(tc.env.store.node(fp), ExprNode::Lam(..)) {
                return Ok((mid, Some(first)));
            }
            let (out, second) = self.beta_step(tc, mid)?;
            return Ok((
                out,
                self.compose(tc, e, mid, out, Some(first), Some(second))?,
            ));
        }
        self.unfold(tc, e)
    }

    fn proof_irrelevance(&mut self, tc: &mut TypeChecker<'_>, a: E, b: E) -> R<u64> {
        if matches!(
            (tc.env.store.node(a), tc.env.store.node(b)),
            (ExprNode::Lam(..), ExprNode::Lam(..)) | (ExprNode::Pi(..), ExprNode::Pi(..))
        ) {
            return Self::unsupported(
                "proof irrelevance cannot precede comparison of matching binders",
            );
        }
        let (p, pr) = self.infer(tc, a, true)?;
        let (s, sr) = self.infer(tc, p, true)?;
        let (sort_l, red) = self.reduce(tc, s, true)?;
        let ExprNode::Sort(l) = tc.env.store.node(sort_l) else {
            return Err(KernelError::not_applicable("equality failed"));
        };
        // `is_prop`: the sort's level `normalizes_to_zero`.
        if !tc.normalizes_to_zero(l) {
            return Err(KernelError::not_applicable("equality failed"));
        }
        let (q, qr) = self.infer(tc, b, true)?;
        let mut ps = vec![(0, pr), (1, sr), (3, qr)];
        self.optional_red(s, sort_l, red, 2, &mut ps)?;
        self.optional_eq(tc, p, q, 4, &mut ps)?;
        ps.push((5, self.normal(tc, a, 1)?));
        ps.push((6, self.normal(tc, b, 1)?));
        self.push_defeq(
            tc,
            "defeq-irrel",
            (a, b),
            vec![
                ("a", a as u64),
                ("b", b as u64),
                ("P", p as u64),
                ("S", s as u64),
                ("sort_l", sort_l as u64),
                ("Q", q as u64),
                ("l", l as u64),
            ],
            &ps,
            &[(4, p, q)],
            false,
        )
    }
    fn literal_congruence(&mut self, tc: &mut TypeChecker<'_>, a: E, b: E) -> R<u64> {
        if a == b {
            return Ok(0);
        }
        match (tc.env.store.node(a), tc.env.store.node(b)) {
            (ExprNode::Sort(..), ExprNode::Sort(..)) => self.defeq_core(tc, a, b),
            (ExprNode::Const(c, _), ExprNode::Const(d, _)) if c == d => self.congruence(tc, a, b),
            (ExprNode::App(f, x), ExprNode::App(g, y)) => {
                let fr = self.literal_congruence(tc, f, g)?;
                let xr = self.literal_congruence(tc, x, y)?;
                let mut ps = vec![];
                if f != g {
                    ps.push((0, fr));
                }
                if x != y {
                    ps.push((1, xr));
                }
                self.push_congruence(tc, [a, b, f, x, g, y], ps)
            }
            _ => Err(KernelError::not_applicable(
                "not literal universe congruence",
            )),
        }
    }

    /// Comparing matching projections can repeatedly reconstruct a large
    /// instance that delta would discard. Track discarded work across the
    /// entire speculative tree. After repeated expensive failures roll it
    /// back and resume the original goal with ordinary reduction. This is
    /// neither a cached inequality nor a refusal of the original goal.
    fn try_early_congruence(&mut self, tc: &mut TypeChecker<'_>, a: E, b: E) -> R<Option<u64>> {
        if self.discarded_in_congruence.is_some() {
            return self.alternative(|r| r.application_congruence(tc, a, b));
        }
        self.discarded_in_congruence = Some(0);
        let result = self.alternative(|r| r.application_congruence(tc, a, b));
        self.discarded_in_congruence = None;
        match result {
            Err(error) if error.stops_congruence() => Ok(None),
            other => other,
        }
    }

    /// Two paths through a hierarchy of instances often differ in both the
    /// carrier and its instance, with matching applications on each path.
    /// Asking the oracle to unfold those arguments can expand the whole
    /// hierarchy. Try the ordinary congruence witness directly in this case.
    /// A matching spine is only a search hint. Every differing argument must
    /// still be proved equal and a failed attempt rolls back before delta.
    fn matching_argument_heads(tc: &TypeChecker<'_>, mut a: E, mut b: E) -> bool {
        let store = &tc.env.store;
        let mut different = false;
        let mut first_differs = false;
        while let (ExprNode::App(f, x), ExprNode::App(g, y)) = (store.node(a), store.node(b)) {
            first_differs = x != y;
            if first_differs {
                if store.app_fn(x) != store.app_fn(y)
                    || tc
                        .refused_arguments
                        .as_ref()
                        .is_some_and(|seen| seen.contains(&(x, y, tc.eager())))
                {
                    return false;
                }
                different = true;
            }
            (a, b) = (f, g);
        }
        if !different || a != b {
            return false;
        }
        let name = match store.node(a) {
            ExprNode::Const(name, _) if first_differs => name,
            ExprNode::Const(..) | ExprNode::FVar(..) => return true,
            _ => return false,
        };
        // For non-regular hints, lazy delta can drop the argument of a
        // constant function without forcing a guarded computation in it.
        let Some(crate::env::ConstKind::Def {
            value,
            hints: crate::env::Hints::Abbrev | crate::env::Hints::Opaque,
        }) = tc.env.get(name).map(|info| &info.kind)
        else {
            return true;
        };
        !matches!(store.node(*value), ExprNode::Lam(_, body) if !store.has_loose_bvars(body))
    }

    /// The lazy equal-head optimization checks universe arguments first,
    /// then term arguments from the outside of the application spine inward.
    fn equal_head_arguments(&mut self, tc: &mut TypeChecker<'_>, a: E, b: E) -> R<u64> {
        let f = tc.env.store.app_fn(a);
        let g = tc.env.store.app_fn(b);
        let head_rank = if f == g {
            0
        } else {
            self.congruence(tc, f, g)?
        };
        self.reverse_arguments(tc, a, b, head_rank)
    }
    fn reverse_arguments(
        &mut self,
        tc: &mut TypeChecker<'_>,
        a: E,
        b: E,
        head_rank: u64,
    ) -> R<u64> {
        match (tc.env.store.node(a), tc.env.store.node(b)) {
            (ExprNode::App(f, x), ExprNode::App(g, y)) => {
                let mut ps = vec![];
                self.optional_eq(tc, x, y, 1, &mut ps)?;
                if f != g {
                    ps.push((0, self.reverse_arguments(tc, f, g, head_rank)?));
                }
                self.push_congruence(tc, [a, b, f, x, g, y], ps)
            }
            (ExprNode::Const(..), ExprNode::Const(..)) => Ok(head_rank),
            _ => Err(KernelError::not_applicable(
                "equal-head application arity differs",
            )),
        }
    }

    /// Compare the heads once, then arguments in application order. Each
    /// binary defeq-app row reuses the preceding prefix as its first premise.
    fn application_congruence(&mut self, tc: &mut TypeChecker<'_>, a: E, b: E) -> R<u64> {
        debug_assert_ne!(a, b, "reflexivity omits the entire equality premise");
        let (mut f, mut g) = (tc.env.store.app_fn(a), tc.env.store.app_fn(b));
        let xs = tc.env.store.app_args(a);
        let ys = tc.env.store.app_args(b);
        if xs.len() != ys.len() {
            return Self::unsupported("application arity differs");
        }
        let mut ps = Vec::new();
        self.optional_eq(tc, f, g, 0, &mut ps)?;
        let mut rank = 0;
        for (x, y) in xs.into_iter().zip(ys) {
            let (fx, gy) = (tc.env.store.app(f, x), tc.env.store.app(g, y));
            if fx != gy {
                // Several projections can ask for the same argument equality.
                // Remember a refusal across rollbacks of speculative rows in
                // this admission. It only rules out the early shortcut. The
                // ordinary check below reduction must still try its arguments.
                self.optional_eq(tc, x, y, 1, &mut ps)
                    .inspect_err(|error| {
                        let eager = tc.eager();
                        if error.is_not_applicable() {
                            if let Some(seen) = &mut tc.refused_arguments {
                                seen.insert((x, y, eager));
                            }
                        }
                    })?;
                rank = self.push_congruence(tc, [fx, gy, f, x, g, y], std::mem::take(&mut ps))?;
                ps.push((0, rank));
            }
            (f, g) = (fx, gy);
        }
        Ok(rank)
    }

    fn congruence(&mut self, tc: &mut TypeChecker<'_>, a: E, b: E) -> R<u64> {
        match (tc.env.store.node(a), tc.env.store.node(b)) {
            (ExprNode::Proj(c, i, x), ExprNode::Proj(d, j, y)) if c == d && i == j => {
                let mut premises = Vec::new();
                self.optional_eq(tc, x, y, 0, &mut premises)?;
                premises.push((1, self.normal(tc, a, 1)?));
                premises.push((2, self.normal(tc, b, 1)?));
                self.push_defeq(
                    tc,
                    "defeq-proj",
                    (a, b),
                    vec![
                        ("a", a as u64),
                        ("b", b as u64),
                        ("x", x as u64),
                        ("y", y as u64),
                        ("c", c as u64),
                        ("i", i as u64),
                    ],
                    &premises,
                    &[(0, x, y)],
                    false,
                )
            }
            (ExprNode::Const(c, us), ExprNode::Const(d, vs)) if c == d => {
                // The kernel unfolds a definition or theorem before it compares universes,
                // unless the constants are identical.
                if us != vs
                    && tc.env.get(c).is_some_and(|info| {
                        matches!(
                            info.kind,
                            crate::env::ConstKind::Def { .. } | crate::env::ConstKind::Thm { .. }
                        )
                    })
                {
                    return Err(KernelError::not_applicable(
                        "universe congruence of an unfolded constant",
                    ));
                }
                let us = tc.env.store.llist(us).to_vec();
                let vs = tc.env.store.llist(vs).to_vec();
                let r = self.level_eq_array(tc, &us, &vs)?;
                let u = self.level_array(&us);
                let v = self.level_array(&vs);
                self.push_defeq(
                    tc,
                    "defeq-const",
                    (a, b),
                    vec![
                        ("a", a as u64),
                        ("b", b as u64),
                        ("c", c as u64),
                        ("us", u),
                        ("vs", v),
                    ],
                    &[(0, r)],
                    &[],
                    false,
                )
            }
            _ => Err(KernelError::not_applicable("no congruence rule")),
        }
    }
    fn eta(&mut self, tc: &mut TypeChecker<'_>, a: E, f: E) -> R<u64> {
        let ExprNode::Lam(at, s) = tc.env.store.node(a) else {
            return Err(KernelError::not_applicable("not an eta branch"));
        };
        if matches!(tc.env.store.node(f), ExprNode::Lam(..)) {
            return Self::unsupported("eta expansion needs a non-lambda side");
        }
        let (f_head, f_args) = self.delta_free_spine(tc, f)?;
        let (ft, fr) = self.infer(tc, f, true)?;
        let (p, red) = self.reduce(tc, ft, true)?;
        let ExprNode::Pi(ap, b) = tc.env.store.node(p) else {
            return Err(KernelError::not_applicable("eta requires a function"));
        };
        let mut ps = vec![(0, fr)];
        self.optional_red(ft, p, red, 1, &mut ps)?;
        self.optional_eq(tc, at, ap, 2, &mut ps)?;
        let (z, d) = self.proof_binder(tc, at, &[a, f])?;
        let args = self.expression_array(&[z]);
        let y = tc.env.store.app(f, z);
        let sp = self.instantiate(tc, s, &[z], 0)?;
        self.optional_eq(tc, sp, y, 3, &mut ps)?;
        ps.push((4, self.normal(tc, f, 2)?));
        let (u, q) = self.infer(tc, sp, false)?;
        let v = self.instantiate(tc, b, &[z], 0)?;
        ps.push((5, q));
        self.compare_types(tc, u, v, 6, &mut ps)?;
        self.push_defeq(
            tc,
            "defeq-eta",
            (a, f),
            vec![
                ("U", u.into()),
                ("V", v.into()),
                ("f_head", f_head as u64),
                ("f_args", f_args),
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
            &[(2, at, ap), (3, sp, y)],
            false,
        )
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn canonical_comparison_propagates_cap_and_scope_errors() {
        let mut env = crate::env::Env::default();
        let one = env.store.levels.one();
        let a = env.store.sort(one);
        let b = env.store.sort(0);
        let u = env.store.levels.param(10);
        let v = env.store.levels.mk(crate::level::LevelNode::Max(u, u));
        let su = env.store.sort(u);
        let sv = env.store.sort(v);
        let mut tc = TypeChecker::new(
            &mut env,
            crate::tc::Options {
                unfold_theorems: false,
            },
        );
        let mut r = Recording::new();
        r.set_row_limit(Some(0));
        let error = r.result_agrees(&mut tc, a, b).unwrap_err();
        assert_eq!(
            crate::certificate::recording_failure(&r, &error).0,
            "resource_limit"
        );
        assert!(r.rules().is_empty());
        r.set_row_limit(None);
        let error = r.result_agrees(&mut tc, su, sv).unwrap_err();
        assert_eq!(error.0, "undeclared universe parameter");
        assert!(!r.row_limit_hit());
        assert!(r.rules().is_empty());
    }

    #[test]
    fn result_check_compares_constant_arguments_and_always_rolls_back() {
        let mut env = crate::env::Env::default();
        let u = env.store.levels.param(10);
        let v = env.store.levels.param(11);
        let positive = env.store.levels.succ(v);
        let im = env
            .store
            .levels
            .mk(crate::level::LevelNode::IMax(u, positive));
        let mm = env
            .store
            .levels
            .mk(crate::level::LevelNode::Max(u, positive));
        let ls = env.store.mk_llist(&[im]);
        let rs = env.store.mk_llist(&[mm]);
        let a = env.store.mk(ExprNode::Const(99, ls));
        let b = env.store.mk(ExprNode::Const(99, rs));
        let one = env.store.levels.succ(0);
        let ty = env.store.sort(one);
        env.add(crate::env::ConstInfo {
            name: 99,
            lparams: vec![10],
            ty,
            kind: crate::env::ConstKind::Axiom,
        });
        let mut tc = TypeChecker::new(&mut env, crate::tc::Options::default());
        let mut r = Recording::new();
        r.scope = vec![10, 11];
        let before = r.clone();
        assert!(r.result_agrees(&mut tc, a, b).unwrap());
        assert_eq!(r, before);
        let ls = tc.env.store.mk_llist(&[0]);
        let c = tc.env.store.mk(ExprNode::Const(99, ls));
        assert!(!r.result_agrees(&mut tc, a, c).unwrap());
        assert_eq!(r, before);
    }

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
            assert!(!r.result_agrees(&mut tc, a, b).unwrap());
            assert!(r.rules().is_empty());
        }
    }
}
