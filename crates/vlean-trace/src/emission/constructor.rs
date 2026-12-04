use super::*;
use crate::env::ConstInfo;

pub(super) struct ConstructorApplication<'a> {
    pub recursor: &'a ConstInfo,
    pub constructor: &'a ConstInfo,
    pub family: N,
    pub head: E,
    pub constructor_head: E,
    pub before_major: &'a [E],
    pub indices: &'a [E],
    pub constructor_args: &'a [E],
    pub parameter_count: usize,
}

impl Recording {
    fn peel_args(
        &mut self,
        tc: &mut TypeChecker<'_>,
        t: E,
        args: &[E],
        checked: bool,
    ) -> R<(E, u64)> {
        let mut rank = self.push(
            tc,
            "peel-start",
            &[("checked", checked.into()), ("t", t.into()), ("args", 0)],
            &[],
            true,
        )?;
        let mut cursor = t;
        let mut prefix = 0;
        for &x in args {
            let ExprNode::Pi(a, b) = tc.env.store.node(cursor) else {
                return Self::unsupported(
                    "expected syntactic Pi in recursor or constructor telescope",
                );
            };
            let mut ps = vec![(0, rank)];
            let mut fields = vec![
                ("t", t.into()),
                ("p", prefix),
                ("x", x.into()),
                ("cursor", cursor.into()),
                ("A", a.into()),
                ("body", b.into()),
            ];
            let name = if checked {
                let (ty, q) = self.infer(tc, x, false)?;
                ps.push((1, q));
                self.compare_types(tc, ty, a, 2, &mut ps)?;
                fields.push(("T", ty.into()));
                "peel-checked"
            } else {
                "peel-step"
            };
            prefix = self.expression_snoc(prefix, x);
            cursor = self.instantiate(tc, b, &[x], 0)?;
            fields.extend([
                ("args", prefix),
                ("args_one", self.expression_array(&[x])),
                ("opened", cursor.into()),
            ]);
            rank = self.push(tc, name, &fields, &ps, true)?;
        }
        Ok((cursor, rank))
    }

    pub(super) fn iota_certificate(
        &mut self,
        tc: &mut TypeChecker<'_>,
        app: ConstructorApplication<'_>,
    ) -> R<u64> {
        let ConstructorApplication {
            recursor: r,
            constructor: k,
            family,
            head,
            constructor_head,
            before_major,
            indices,
            constructor_args,
            parameter_count,
        } = app;
        let ExprNode::Const(_, levels) = tc.env.store.node(head) else {
            unreachable!()
        };
        let ExprNode::Const(_, ctor_levels) = tc.env.store.node(constructor_head) else {
            unreachable!()
        };
        let us = tc.env.store.llist(levels).to_vec();
        let ctor_levels = tc.env.store.llist(ctor_levels).to_vec();
        let rec_instance = self.instantiate_lparams(tc, r.ty, &r.lparams, &us)?;
        let (major_pi, pr) = self.peel_args(tc, rec_instance, before_major, false)?;
        let ExprNode::Pi(domain, _) = tc.env.store.node(major_pi) else {
            return Self::unsupported("recursor lacks major domain");
        };
        let (domain_head, domain_args) = self.record_spine(tc, domain)?;
        let ExprNode::Const(owner, vs) = tc.env.store.node(domain_head) else {
            return Self::unsupported("major domain lacks family head");
        };
        let vs = tc.env.store.llist(vs).to_vec();
        if owner != family || vs.len() != k.lparams.len() {
            return Self::unsupported("major family or universe arity disagrees with constructor");
        }
        let domain_terms = tc.env.store.app_args(domain);
        let Some((params, domain_indices)) = domain_terms.split_at_checked(parameter_count) else {
            return Self::unsupported("major family lacks constructor parameters");
        };
        self.concat_with(Some(tc), params, domain_indices)?;
        let prefix = &constructor_args[..parameter_count];
        let q = self.constant_fact_rank(k)?;
        let mut ps = vec![(0, q), (1, pr)];
        if ctor_levels != vs {
            ps.push((2, self.level_eq_array(tc, &ctor_levels, &vs)?));
        }
        ps.push((3, self.parameter_pairs(tc, prefix, params)?));
        let ctor_instance = self.instantiate_lparams(tc, k.ty, &k.lparams, &vs)?;
        let (residual, p) = self.peel_args(tc, ctor_instance, constructor_args, true)?;
        ps.push((4, p));
        let mut fields = vec![
            ("r", r.name.into()),
            ("us", self.level_array(&us)),
            ("before_major", self.expression_array(before_major)),
            ("k", k.name.into()),
            ("family_slot", family.into()),
            ("ctor_rank", q),
            ("ctor_levels", self.level_array(&ctor_levels)),
            ("ctor_prefix", self.expression_array(prefix)),
            ("ctor_args", self.expression_array(constructor_args)),
            ("indices", self.expression_array(indices)),
            ("rec_instance", rec_instance.into()),
            ("major_pi", major_pi.into()),
            ("domain", domain.into()),
            ("domain_head", domain_head.into()),
            ("vs", self.level_array(&vs)),
            ("domain_args", domain_args),
            ("params", self.expression_array(params)),
            ("domain_indices", self.expression_array(domain_indices)),
            ("ctor_instance", ctor_instance.into()),
            ("residual", residual.into()),
        ];
        let name = if indices.is_empty() {
            "iota-certificate"
        } else {
            let (head, args) = self.record_spine(tc, residual)?;
            let terms = tc.env.store.app_args(residual);
            let Some((params, result_indices)) = terms.split_at_checked(parameter_count) else {
                return Self::unsupported("constructor result lacks parameters");
            };
            self.concat_with(Some(tc), params, result_indices)?;
            ps.push((5, self.parameter_pairs(tc, result_indices, indices)?));
            fields.extend([
                ("residual_head", head.into()),
                ("residual_args", args),
                ("residual_params", self.expression_array(params)),
                ("residual_indices", self.expression_array(result_indices)),
            ]);
            "iota-certificate-indexed"
        };
        self.push(tc, name, &fields, &ps, true)
    }
}
