use super::*;
use crate::env::ConstKind;

struct StructureApplication {
    ind: N,
    ctor: N,
    ind_rank: u64,
    ctor_rank: u64,
    params: Vec<E>,
    fields: Vec<E>,
    args: u64,
    head: E,
}

impl StructureApplication {
    fn row(&self, r: &mut Recording, a: E, b: E, ty: E) -> Vec<(&'static str, u64)> {
        vec![
            ("a", a as u64),
            ("b", b as u64),
            ("A", ty as u64),
            ("c", self.ind as u64),
            ("k", self.ctor as u64),
            ("head", self.head as u64),
            ("params", r.expression_array(&self.params)),
            ("fields", r.expression_array(&self.fields)),
            ("args", self.args),
        ]
    }
}

impl Recording {
    fn structure_application(&mut self, tc: &TypeChecker<'_>, expr: E) -> R<StructureApplication> {
        let head = tc.env.store.app_fn(expr);
        let ExprNode::Const(ctor, _) = tc.env.store.node(head) else {
            return Self::unsupported("structure eta requires a constructor application");
        };
        let Some(constructor) = tc.env.get(ctor) else {
            return Self::unsupported("unknown structure constructor");
        };
        let ConstKind::Ctor {
            induct: ind,
            num_params,
            num_fields,
            cidx: 0,
        } = constructor.kind
        else {
            return Self::unsupported("structure eta requires the first constructor");
        };
        let Some(info) = tc.env.get(ind) else {
            return Self::unsupported("unknown structure type");
        };
        if !matches!(&info.kind, ConstKind::Induct {
            num_indices: 0, is_rec: false, ctors, ..
        } if ctors.as_slice() == [ctor])
        {
            return Self::unsupported(
                "structure eta requires a nonrecursive unindexed type with one constructor",
            );
        }
        let terms = tc.env.store.app_args(expr);
        let np = num_params as usize;
        if terms.len() != np + num_fields as usize {
            return Self::unsupported("structure eta requires a complete constructor application");
        }
        let (params, fields) = terms.split_at(np);
        let (_, args) = self.record_spine(tc, expr)?;
        self.concat_with(Some(tc), params, fields)?;
        Ok(StructureApplication {
            ind,
            ctor,
            ind_rank: self.constant_fact_rank(info)?,
            ctor_rank: self.constant_fact_rank(constructor)?,
            params: params.to_vec(),
            fields: fields.to_vec(),
            args,
            head,
        })
    }

    fn record_eta_fields(
        &mut self,
        tc: &mut TypeChecker<'_>,
        ind: N,
        a: E,
        fields: &[E],
        exact: bool,
    ) -> R<u64> {
        let base = [
            ("c", ind as u64),
            ("a", a as u64),
            ("exact", u64::from(exact)),
        ];
        let mut p = 0;
        let mut rank = self.push(
            tc,
            "eta-fields-nil",
            &[&base[..], &[("fields", 0)]].concat(),
            &[],
            true,
        )?;
        for (i, &value) in fields.iter().enumerate() {
            let proj = tc.env.store.mk(ExprNode::Proj(ind, i as u32, a));
            if exact && proj != value {
                return Self::unsupported("eta expansion does not use the exact projection");
            }
            let xs = self.expression_snoc(p, value);
            let mut row = base.to_vec();
            row.extend([
                ("fields", xs),
                ("p", p),
                ("proj", proj as u64),
                ("value", value as u64),
            ]);
            let mut premises = vec![(0, rank)];
            // `EtaFields` carries no mode: the comparison must hold in eager mode as well.
            if proj != value {
                premises.push((1, self.strict_defeq(tc, proj, value)?));
            }
            rank = self.push(tc, "eta-fields-snoc", &row, &premises, true)?;
            p = xs;
        }
        Ok(rank)
    }

    pub(super) fn parameter_pairs(
        &mut self,
        tc: &mut TypeChecker<'_>,
        xs: &[E],
        ys: &[E],
    ) -> R<u64> {
        if xs.len() != ys.len() {
            return Self::unsupported("parameter list lengths differ");
        }
        let mut rank = self.push(
            tc,
            "parameter-pairs-nil",
            &[("xs", 0), ("ys", 0)],
            &[],
            true,
        )?;
        let (mut xp, mut yp) = (0, 0);
        for (&x, &y) in xs.iter().zip(ys) {
            let mut ps = vec![(0, rank)];
            self.compare_types(tc, x, y, 1, &mut ps)?;
            let xs = self.expression_snoc(xp, x);
            let ys = self.expression_snoc(yp, y);
            rank = self.push(
                tc,
                "parameter-pairs-snoc",
                &[
                    ("xs", xs),
                    ("ys", ys),
                    ("xp", xp),
                    ("yp", yp),
                    ("x", x.into()),
                    ("y", y.into()),
                ],
                &ps,
                true,
            )?;
            (xp, yp) = (xs, ys);
        }
        Ok(rank)
    }

    pub(super) fn structure_equality(&mut self, tc: &mut TypeChecker<'_>, a: E, b: E) -> R<u64> {
        let (a_head, a_args) = self.delta_free_spine(tc, a)?;
        let s = self.structure_application(tc, b)?;
        let (ty_a, qa) = self.infer(tc, a, true)?;
        let (ty_b, qb) = self.infer(tc, b, true)?;
        let mut premises = vec![(0, qa), (1, qb), (3, s.ind_rank), (4, s.ctor_rank)];
        self.optional_eq(tc, ty_a, ty_b, 2, &mut premises)?;
        premises.push((5, self.record_eta_fields(tc, s.ind, a, &s.fields, false)?));
        premises.push((6, self.normal(tc, a, 2)?));
        premises.push((7, self.normal(tc, b, 2)?));
        let (family, red) = self.reduce(tc, ty_a, true)?;
        self.optional_red(ty_a, family, red, 8, &mut premises)?;
        let (family_head, family_params) = self.record_spine(tc, family)?;
        let ExprNode::Const(ind, vs) = tc.env.store.node(family_head) else {
            return Self::unsupported("structure type has no family head");
        };
        let ExprNode::Const(_, us) = tc.env.store.node(s.head) else {
            unreachable!()
        };
        let us = tc.env.store.llist(us).to_vec();
        let vs = tc.env.store.llist(vs).to_vec();
        if ind != s.ind || tc.env.get(ind).is_none_or(|c| c.lparams.len() != vs.len()) {
            return Self::unsupported("structure type family or arity differs");
        }
        if us != vs {
            premises.push((9, self.level_eq_array(tc, &us, &vs)?));
        }
        let params = tc.env.store.app_args(family);
        premises.push((10, self.parameter_pairs(tc, &s.params, &params)?));
        let mut row = s.row(self, a, b, ty_a);
        row.extend([
            ("family", family.into()),
            ("family_head", family_head.into()),
            ("family_params", family_params),
            ("us", self.level_array(&us)),
            ("vs", self.level_array(&vs)),
        ]);
        row.extend([
            ("B", ty_b as u64),
            ("a_head", a_head as u64),
            ("a_args", a_args),
        ]);
        self.push_defeq(
            tc,
            "defeq-struct",
            (a, b),
            row,
            &premises,
            &[(2, ty_a, ty_b)],
            false,
        )
    }

    pub(super) fn record_eta_major(
        &mut self,
        tc: &mut TypeChecker<'_>,
        a: E,
        candidate: E,
    ) -> R<(E, u64)> {
        let (ty, q) = self.infer(tc, a, true)?;
        let (family, red) = self.reduce(tc, ty, true)?;
        let (head, args) = self.record_spine(tc, family)?;
        let ExprNode::Const(ind, levels) = tc.env.store.node(head) else {
            return Self::unsupported("structure major has no inductive type head");
        };
        let us = tc.env.store.llist(levels).to_vec();
        if tc
            .env
            .get(ind)
            .is_none_or(|family| family.lparams.len() != us.len())
        {
            return Self::unsupported("eta major universe arity differs");
        }
        // The native inference cache and the recording may choose different
        // representatives of convertible parameters or levels. Build the
        // constructor from the family that this certificate actually derives.
        let b = tc.expand_eta_struct(family, a)?;
        let s = self.structure_application(tc, b)?;
        let expected_ctor = tc.env.store.app_fn(candidate);
        if !matches!(tc.env.store.node(expected_ctor), ExprNode::Const(ctor, _) if ctor == s.ctor)
            || ind != s.ind
            || args != self.expression_array(&s.params)
        {
            return Self::unsupported("structure major has different parameters or universes")
                .map_err(|e| e.with_refusal(Refusal::StructureEtaMajorMismatch));
        }

        let mut data_fields = vec![("family", family as u64)];
        let mut data_premises = Vec::new();
        if self.record_projection_sort(
            tc,
            family,
            ["S", "sort", "l"],
            0,
            &mut data_fields,
            &mut data_premises,
        )? {
            return Self::unsupported("recursor eta expansion requires a data type");
        }
        let data = self.push(tc, "eta-data", &data_fields, &data_premises, true)?;
        let fields = self.record_eta_fields(tc, s.ind, a, &s.fields, true)?;
        let mut premises = vec![
            (0, q),
            (2, s.ind_rank),
            (3, s.ctor_rank),
            (4, fields),
            (5, data),
        ];
        self.optional_red(ty, family, red, 1, &mut premises)?;
        let mut row = s.row(self, a, b, ty);
        row.extend([
            ("family", family as u64),
            ("family_head", head as u64),
            ("us", self.level_array(&us)),
        ]);
        Ok((
            b,
            self.probe_and_push(tc, "eta-major", &row, &premises, None)?,
        ))
    }
}
