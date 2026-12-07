use super::*;
use crate::env::ConstKind;

impl Recording {
    pub(super) fn record_projection(
        &mut self,
        tc: &mut TypeChecker<'_>,
        e: E,
        infer_only: bool,
    ) -> R<(E, u64)> {
        let ExprNode::Proj(ind, index, target) = tc.env.store.node(e) else {
            unreachable!("projection typing");
        };
        let Some(info) = tc.env.get(ind).cloned() else {
            return Self::unsupported("unknown projection structure");
        };
        let ConstKind::Induct {
            num_params,
            num_indices,
            ref ctors,
            is_rec,
            ..
        } = info.kind
        else {
            return Self::unsupported("projection structure is not inductive");
        };
        if num_indices != 0 {
            return Err(KernelError::operational("indexed projection family".into()));
        }
        let &[ctor] = ctors.as_slice() else {
            return Self::unsupported("projection requires one constructor");
        };
        let Some(k) = tc.env.get(ctor).cloned() else {
            return Self::unsupported("projection constructor is unavailable");
        };
        let ConstKind::Ctor { num_fields, .. } = k.kind else {
            return Self::unsupported("projection constructor has the wrong kind");
        };
        let ind_rank = self.constant_fact_rank(&info)?;
        let ctor_rank = self.constant_fact_rank(&k)?;
        let (ty, ty_rank) = self.infer(tc, target, infer_only)?;
        let (family, red) = self.reduce(tc, ty, true)?;
        let (head, type_args) = self.record_spine(tc, family)?;
        let ExprNode::Const(owner, levels) = tc.env.store.node(head) else {
            return Self::unsupported("projection type has no inductive head");
        };
        let us = tc.env.store.llist(levels).to_vec();
        let np = num_params as usize;
        let args = tc.env.store.app_args(family);
        if owner != ind
            || args.len() != np + num_indices as usize
            || index >= num_fields
            || us.len() != k.lparams.len()
        {
            return Self::unsupported("projection type has a different head or arity");
        }
        let (params, indices) = args.split_at(np);
        self.concat_with(Some(tc), params, indices)?;
        let shifted = self.instantiate_lparams_simplifying(tc, k.ty, &k.lparams, &us)?;

        let mut result_fields = vec![
            ("c", ind as u64),
            ("x", target as u64),
            ("np", np as u64),
            ("t", shifted as u64),
            ("family", family as u64),
        ];
        let mut result_premises = Vec::new();
        let proof = self.record_projection_sort(
            tc,
            family,
            ["S", "sort", "l"],
            0,
            &mut result_fields,
            &mut result_premises,
        )?;
        let cursor_fields = [
            ("c", ind as u64),
            ("x", target as u64),
            ("np", np as u64),
            ("t", shifted as u64),
            ("prop", u64::from(proof)),
        ];
        let fields: Vec<_> = (0..index)
            .map(|i| tc.env.store.mk(ExprNode::Proj(ind, i, target)))
            .collect();
        let mut cursor = shifted;
        let mut prefix = 0;
        let mut cursor_rank = self.push(
            tc,
            "proj-cursor-nil",
            &[
                &cursor_fields[..],
                &[("args", 0), ("cursor", cursor as u64)],
            ]
            .concat(),
            &[],
            true,
        )?;
        for (i, &arg) in params.iter().chain(&fields).enumerate() {
            let ExprNode::Pi(domain, body) = tc.env.store.node(cursor) else {
                return Self::unsupported("projection constructor is missing a binder");
            };
            let one = self.expression_array(&[arg]);
            let out = self.instantiate(tc, body, &[arg], 0)?;
            let args = self.expression_snoc(prefix, arg);
            let mut row = cursor_fields.to_vec();
            row.extend([
                ("p", prefix),
                ("args", args),
                ("init", cursor as u64),
                ("cursor", out as u64),
                ("A", domain as u64),
                ("body", body as u64),
                ("arg", arg as u64),
                ("one", one),
            ]);
            let mut premises = vec![(0, cursor_rank)];
            let form = if i < np {
                "proj-cursor-param"
            } else if proof && tc.env.store.has_loose_bvars(body) {
                if !self.record_projection_sort(
                    tc,
                    domain,
                    ["S", "sort", "l"],
                    1,
                    &mut row,
                    &mut premises,
                )? {
                    return Self::unsupported("dependent projection expects a proof field");
                }
                "proj-cursor-proof"
            } else {
                "proj-cursor-field"
            };
            cursor_rank = self.push(tc, form, &row, &premises, true)?;
            cursor = out;
            prefix = args;
        }
        let ExprNode::Pi(result, _) = tc.env.store.node(cursor) else {
            return Self::unsupported("projection constructor is missing the selected field");
        };
        result_fields.extend([
            ("args", prefix),
            ("cursor", cursor as u64),
            ("T", result as u64),
        ]);
        result_premises.push((2, cursor_rank));
        let form = if proof {
            if !self.record_projection_sort(
                tc,
                result,
                ["S_field", "sort_field", "l_field"],
                3,
                &mut result_fields,
                &mut result_premises,
            )? {
                return Self::unsupported("projection from a proposition has a data result");
            }
            "proj-result-proof"
        } else {
            "proj-result-data"
        };
        let result_rank = self.push(tc, form, &result_fields, &result_premises, true)?;
        self.concat_with(Some(tc), params, &fields)?;
        let params = self.expression_array(params);
        let indices = self.expression_array(indices);
        let fields = self.expression_array(&fields);
        let levels = self.level_array(&us);
        let guard = self.projection_guard(tc, &info, &k, &us, np, index as usize)?;
        let mut premises = vec![
            (6, ind_rank),
            (7, guard),
            (0, ty_rank),
            (2, ind_rank),
            (3, ctor_rank),
            (4, ctor_rank),
            (5, result_rank),
        ];
        self.optional_red(ty, family, red, 1, &mut premises)?;
        let rank = self.push_in_scope(
            if infer_only {
                "infer-proj"
            } else {
                "check-proj"
            },
            &[
                ("e", e as u64),
                ("x", target as u64),
                ("S", ty as u64),
                ("family", family as u64),
                ("head", head as u64),
                ("ctor_ty", k.ty as u64),
                ("shifted", shifted as u64),
                ("T", result as u64),
                ("params", params),
                ("indices", indices),
                ("type_args", type_args),
                ("fields", fields),
                ("args", prefix),
                ("c", ind as u64),
                ("k", ctor as u64),
                ("us", levels),
                ("u", us.len() as u64),
                ("i", index.into()),
                ("nf", num_fields.into()),
                ("rec", u64::from(is_rec)),
            ],
            &premises,
            true,
            0,
            (Some(tc), Some(&k.lparams)),
        )?;
        Ok((result, rank))
    }

    fn projection_guard(
        &mut self,
        tc: &mut TypeChecker<'_>,
        family: &crate::env::ConstInfo,
        ctor: &crate::env::ConstInfo,
        us: &[L],
        np: usize,
        index: usize,
    ) -> R<u64> {
        let mut row = vec![
            ("c", family.name.into()),
            ("k", ctor.name.into()),
            ("us", self.level_array(us)),
            ("np", np as u64),
            ("i", index as u64),
        ];
        let mut depth = 0;
        let mut tail = family.ty;
        while let ExprNode::Pi(_, body) = tc.env.store.node(tail) {
            depth += 1;
            tail = body;
        }
        if let ExprNode::Sort(l) = tc.env.store.node(tail) {
            if !tc.normalizes_to_zero(l) {
                let saved = std::mem::replace(&mut self.scope, family.lparams.clone());
                let telescope = self.binder_tail(tc, family.ty, depth, true);
                self.scope = saved;
                telescope?;
                row.extend([
                    ("depth", depth as u64),
                    ("tail", tail.into()),
                    ("l", l.into()),
                ]);
                return self.push_in_scope(
                    "projection-guard-former",
                    &row,
                    &[],
                    true,
                    0,
                    (Some(tc), Some(&family.lparams)),
                );
            }
        }
        let raw = self.instantiate_lparams(tc, ctor.ty, &ctor.lparams, us)?;
        let mut cursor = raw;
        let mut rank = self.push(
            tc,
            "field-prefix-start",
            &[("raw", raw.into()), ("np", np as u64)],
            &[],
            true,
        )?;
        for d in 0..np + index {
            let ExprNode::Pi(a, b) = tc.env.store.node(cursor) else {
                return Self::unsupported("missing raw projection binder");
            };
            let mut fields = vec![
                ("raw", raw.into()),
                ("np", np as u64),
                ("d", d as u64),
                ("cursor", cursor.into()),
                ("A", a.into()),
                ("body", b.into()),
            ];
            let mut ps = vec![(0, rank)];
            let form = if d < np {
                "field-prefix-param"
            } else if tc.env.store.lbr(b) == 0 {
                "field-prefix-independent"
            } else {
                self.proof_field(tc, a, &mut fields, &mut ps)?;
                "field-prefix-proof"
            };
            let z = self.fresh(tc, a, d as u64)?;
            cursor = self.instantiate(tc, b, &[z], 0)?;
            fields.extend([
                ("z", z.into()),
                ("args", self.expression_array(&[z])),
                ("nil", 0),
                ("opened", cursor.into()),
            ]);
            rank = self.push(tc, form, &fields, &ps, true)?;
        }
        let ExprNode::Pi(a, _) = tc.env.store.node(cursor) else {
            return Self::unsupported("missing raw selected projection field");
        };
        row.extend([
            ("raw", raw.into()),
            ("cursor", cursor.into()),
            ("A", a.into()),
        ]);
        let mut ps = vec![(0, rank)];
        self.proof_field(tc, a, &mut row, &mut ps)?;
        self.push(tc, "projection-guard-fields", &row, &ps, true)
    }

    fn proof_field(
        &mut self,
        tc: &mut TypeChecker<'_>,
        a: E,
        row: &mut Vec<(&'static str, u64)>,
        ps: &mut Vec<(usize, u64)>,
    ) -> R<()> {
        if self.record_projection_sort(tc, a, ["S", "sort", "l"], 1, row, ps)? {
            Ok(())
        } else {
            Err(KernelError::operational("data projection requires a syntactic nonzero result sort in the declared family type".into()))
        }
    }

    pub(super) fn record_projection_sort(
        &mut self,
        tc: &mut TypeChecker<'_>,
        e: E,
        [s, sort, l]: [&'static str; 3],
        premise: usize,
        row: &mut Vec<(&'static str, u64)>,
        premises: &mut Vec<(usize, u64)>,
    ) -> R<bool> {
        let (ty, rank) = self.infer(tc, e, true)?;
        let (sort_e, red) = self.reduce(tc, ty, true)?;
        let ExprNode::Sort(level) = tc.env.store.node(sort_e) else {
            return Self::unsupported("projection domain is not a type");
        };
        premises.push((premise, rank));
        self.optional_red(ty, sort_e, red, premise + 1, premises)?;
        row.extend([(s, ty as u64), (sort, sort_e as u64), (l, level as u64)]);
        Ok(tc.normalizes_to_zero(level))
    }

    pub(super) fn record_projection_reduction(
        &mut self,
        tc: &mut TypeChecker<'_>,
        e: E,
        subject_mode: Reduction,
    ) -> R<(E, u64)> {
        let ExprNode::Proj(ind, i, target) = tc.env.store.node(e) else {
            unreachable!("projection reduction");
        };
        let mut stuck = Refusal::Other;
        let (major, red) = self.reduce_mode(tc, target, subject_mode, &mut stuck)?;
        let string = if matches!(tc.env.store.node(major), ExprNode::StrLit(_)) {
            Some(self.string_major(tc, major, Reduction::Whnf)?)
        } else {
            None
        };
        let major = string.as_ref().map_or(major, |s| s.ctor);
        let head = tc.env.store.app_fn(major);
        let ExprNode::Const(ctor, levels) = tc.env.store.node(head) else {
            return Self::unsupported("projection subject has no constructor head")
                .map_err(|e| e.with_refusal(stuck));
        };
        let Some(k) = tc.env.get(ctor) else {
            return Self::unsupported("projection constructor is unavailable");
        };
        let ConstKind::Ctor {
            induct,
            cidx,
            num_params,
            num_fields,
        } = k.kind
        else {
            return Self::unsupported("projection subject is not a constructor")
                .map_err(|e| e.with_refusal(stuck));
        };
        if induct != ind || i >= num_fields {
            return Self::unsupported(
                "projection constructor has a different parent or field count",
            );
        }
        let family = tc
            .env
            .get(ind)
            .ok_or_else(|| KernelError::not_applicable("missing projection family"))?;
        let ConstKind::Induct {
            num_indices,
            ctors,
            is_rec,
            num_params: family_params,
            ..
        } = &family.kind
        else {
            return Self::unsupported("expected inductive projection family");
        };
        if *num_indices != 0 {
            return Err(KernelError::operational("indexed projection family".into()));
        }
        if cidx != 0
            || ctors.as_slice() != [ctor]
            || *family_params != num_params
            || tc.env.store.llist(levels).len() != family.lparams.len()
            || tc.env.store.app_num_args(major) != (num_params + num_fields) as usize
        {
            return Self::unsupported("projection constructor ordinal or arity differs");
        }
        let rec = *is_rec;
        let family_rank = self.constant_fact_rank(family)?;
        let index = num_params as usize + i as usize;
        let Some(&out) = tc.env.store.app_args(major).get(index) else {
            return Self::unsupported("projection constructor is missing the selected field");
        };
        let mut premises = vec![
            (1, self.constant_fact_rank(k)?),
            (if string.is_some() { 4 } else { 2 }, family_rank),
        ];
        let (_, args) = self.record_spine(tc, major)?;
        self.get_expr(tc, args, index, out)?;
        let mut row = vec![
            ("e", e as u64),
            ("x", target as u64),
            ("major", major as u64),
            ("head", head as u64),
            ("e_prime", out as u64),
            ("args", args),
            ("c", ind as u64),
            ("k", ctor as u64),
            ("i", i.into()),
            ("j", cidx.into()),
            ("rec", rec.into()),
            ("np", num_params.into()),
            ("nf", num_fields.into()),
        ];
        let rule = if let Some(s) = string {
            self.optional_red(target, s.literal, red, 0, &mut premises)?;
            premises.push((2, s.expansion_rank));
            self.optional_red(s.expanded, major, s.reduction, 3, &mut premises)?;
            row.extend([("s", s.literal as u64), ("expanded", s.expanded as u64)]);
            "red-proj-string"
        } else {
            self.optional_red(target, major, red, 0, &mut premises)?;
            "red-proj"
        };
        let rank = self.push(tc, rule, &row, &premises, true)?;
        Ok((out, rank))
    }
}
