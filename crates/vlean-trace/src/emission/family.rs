use super::*;
use crate::{
    env::{ConstInfo, ConstKind, Env},
    level::ZERO,
    tc::Options,
};
use vlean_cert::SlotKind;
mod hypotheses;
use hypotheses::HypothesisContext;

struct Formation {
    inferred: E,
    sort: E,
    premises: Vec<(usize, u64)>,
}

struct FieldContext<'a> {
    member: E,
    indices: &'a [E],
    level: L,
}

impl Recording {
    /// Record a singleton family with one constructor.
    /// Only the type is available while checking the constructor's formation.
    pub(crate) fn admit_inductive_family(
        &mut self,
        env: &mut Env,
        ind: &ConstInfo,
        ctor: &ConstInfo,
        rec: &ConstInfo,
        opts: Options,
    ) -> R<()> {
        self.validate_retained_arena(env)?;
        if [ind, ctor, rec].iter().any(|c| env.get(c.name).is_some()) {
            return Err(KernelError::operational(
                "inductive member name already present".into(),
            ));
        }
        let ConstKind::Induct {
            num_params,
            num_indices,
            num_nested: 0,
            ..
        } = ind.kind
        else {
            return Self::unsupported("expected a non-nested singleton inductive family");
        };
        let ConstKind::Ctor { num_fields, .. } = ctor.kind else {
            return Self::unsupported("expected an inductive constructor");
        };
        let ConstKind::Rec { k, ref rules, .. } = rec.kind else {
            return Self::unsupported("expected an inductive recursor");
        };
        let [rule] = rules.as_slice() else {
            return Self::unsupported("expected one constructor rule");
        };
        let shift = rec
            .lparams
            .len()
            .checked_sub(ind.lparams.len())
            .filter(|&n| n <= 1)
            .ok_or_else(|| {
                KernelError::operational("invalid family recursor universe count".into())
            })?;
        let result = self.atomic(|r| {
            r.set_scope(ind.lparams.clone());
            // The block array describes slot identity only, so it stays the same
            // across the block's universe scope and the shifted recursor scope.
            let member = env.store.cnst(ind.name, &[]);
            let block = r.expression_array(&[member]);
            let mut tc = TypeChecker::new(env, opts);
            if r.occurs(&tc, ind.ty, &[member])? {
                return Self::unsupported("an inductive type mentions itself");
            }
            let Formation {
                inferred: s,
                sort,
                premises,
            } = r.formation(&mut tc, ind.ty, 0)?;
            let stage = r.rules.len();
            let first = r.push_with_floor(
                "adm-family-type",
                &[
                    ("c", ind.name as u64),
                    ("block", block),
                    ("last", 0),
                    ("S", s as u64),
                    ("sort", sort as u64),
                ],
                &premises,
                true,
                r.last_admission_rank,
            )?;
            r.publish_admission(ind, SlotKind::Inductive, None, ind.name as u64, first);
            tc.env.add(ind.clone());

            r.set_scope(ctor.lparams.clone());
            let Formation {
                inferred: s,
                sort,
                mut premises,
            } = r.formation(&mut tc, ctor.ty, 0)?;
            r.set_scope(rec.lparams.clone());
            let elim = if shift == 1 {
                tc.env.store.levels.param(rec.lparams[0])
            } else {
                ZERO
            };
            let universes: Vec<_> = rec.lparams[shift..]
                .iter()
                .map(|&p| tc.env.store.levels.param(p))
                .collect();
            let shifted = r.record_level_params(&universes, shift as u64)?;
            let rec_universes: Vec<_> = rec
                .lparams
                .iter()
                .map(|&p| tc.env.store.levels.param(p))
                .collect();
            let rec_levels = r.record_level_params(&rec_universes, 0)?;
            let rec_const = tc.env.store.cnst(rec.name, &rec_universes);
            let ty = r.instantiate_lparams(&mut tc, ind.ty, &ind.lparams, &universes)?;
            let ctor_ty = r.instantiate_lparams(&mut tc, ctor.ty, &ctor.lparams, &universes)?;
            let ind_const = tc.env.store.cnst(ind.name, &universes);
            let ctor_const = tc.env.store.cnst(ctor.name, &universes);

            let mut serial = 0;
            let (params, index_ty) = r.open_raw(&mut tc, ty, num_params, &mut serial, &[])?;
            let after_params = serial;
            serial += 2; // Leave distinct levels for the motive and minor.
            let (indices, result_sort) =
                r.open_raw(&mut tc, index_ty, num_indices, &mut serial, &[])?;
            let ExprNode::Sort(l) = tc.env.store.node(result_sort) else {
                return Self::unsupported(
                    "expected a syntactic sort at the end of the family type",
                );
            };
            let (fields, result) =
                r.open_raw(&mut tc, ctor_ty, num_fields, &mut serial, &params)?;
            let result_args = tc.env.store.app_args(result);
            if result_args.len() != params.len() + indices.len()
                || !result_args.starts_with(&params)
            {
                return Self::unsupported(
                    "constructor result does not apply the shared parameters",
                );
            }
            let result_indices = &result_args[params.len()..];
            r.inductive_application(&tc, result, &[member], &universes, &params, indices.len())?;

            let field_context = FieldContext {
                member,
                indices: result_indices,
                level: l,
            };
            let (erasable, field_rank) = r.family_fields(&mut tc, &fields, &field_context)?;
            premises.push((2, field_rank));

            let mut ix_binders = params.clone();
            ix_binders.extend(&indices);
            let mut field_binders = params.clone();
            field_binders.extend(&fields);
            let full_indices = r.concat(&params, &indices)?;
            let full_fields = r.concat(&params, &fields)?;
            let full_result_indices = r.concat(&params, result_indices)?;
            let rebuilt = r.apps(&mut tc, ind_const, &result_args)?;
            if rebuilt != result
                || r.close_telescope(&mut tc, result_sort, &ix_binders, true)? != ty
                || r.close_telescope(&mut tc, result, &field_binders, true)? != ctor_ty
            {
                return Self::unsupported("family types do not match the shared telescopes");
            }

            let major_type = r.apps(&mut tc, ind_const, &ix_binders)?;
            let major = r.fresh(&mut tc, major_type, serial)?;
            let motive_sort = tc.env.store.sort(elim);
            let motive_tail = tc.env.store.pi(major_type, motive_sort);
            let motive_ty = r.close_telescope(&mut tc, motive_tail, &indices, true)?;
            let motive = r.fresh(&mut tc, motive_ty, after_params)?;
            let constructor = r.apps(&mut tc, ctor_const, &field_binders)?;
            let at_result = r.apps(&mut tc, motive, result_indices)?;
            let minor_result = tc.env.store.app(at_result, constructor);
            let min_depth = fields
                .last()
                .map_or(after_params + 2, |x| r.free_variables[x].level + 1);
            let hyp_ctx = HypothesisContext {
                member,
                params: &params,
                universes: &universes,
                ind_const,
                motive,
                nidx: indices.len(),
                min_depth,
            };
            let hypotheses = r.build_hypotheses(&mut tc, &hyp_ctx, &fields, &mut serial)?;
            let hyps: Vec<_> = hypotheses.iter().flatten().map(|hyp| hyp.local).collect();
            let minor_binders_id = r.concat(&fields, &hyps)?;
            let mut minor_binders = fields.clone();
            minor_binders.extend(&hyps);
            let minor_ty = r.close_telescope(&mut tc, minor_result, &minor_binders, true)?;
            let minor = r.fresh(&mut tc, minor_ty, after_params + 1)?;
            let at_major = r.apps(&mut tc, motive, &indices)?;
            let conclusion = tc.env.store.app(at_major, major);
            let mut major_binders = indices.clone();
            major_binders.push(major);
            let major_args = r.concat(&indices, &[major])?;
            let rec_body = r.close_telescope(&mut tc, conclusion, &major_binders, true)?;
            let mut prefix = params.clone();
            prefix.push(motive);
            let prefix_with_motive = r.expression_array(&prefix);
            prefix.push(minor);
            let prefix_id = r.expression_array(&prefix);
            let rec_ty = r.close_telescope(&mut tc, rec_body, &prefix, true)?;
            let rec_applied = r.apps(&mut tc, rec_const, &prefix)?;
            let calls =
                r.record_hypotheses(&mut tc, &hyp_ctx, &fields, &hypotheses, rec_applied)?;
            let rhs_binders = r.concat(&prefix, &fields)?;
            prefix.extend(&fields);
            let rhs_body = r.apps(&mut tc, minor, &fields)?;
            let rhs_tail = r.apps(&mut tc, rhs_body, &calls)?;
            let rhs = r.close_telescope(&mut tc, rhs_tail, &prefix, false)?;
            if rec_ty != rec.ty || rhs != rule.rhs {
                return Self::unsupported("constructed family recursor differs from the export");
            }
            for (locals, minimum) in [
                (ix_binders.as_slice(), 0),
                (field_binders.as_slice(), 0),
                (indices.as_slice(), after_params + 2),
                (fields.as_slice(), after_params + 2),
                (hyps.as_slice(), min_depth),
            ] {
                r.ordered_locals(locals, minimum)?;
            }

            let params = r.expression_array(&params);
            let indices = r.expression_array(&indices);
            let fields = r.expression_array(&fields);
            let result_indices = r.expression_array(result_indices);
            let major_array = r.expression_array(&[major]);
            let hyps_id = r.expression_array(&hyps);
            let calls_id = r.expression_array(&calls);
            let last = r.push_with_floor(
                "adm-family",
                &[
                    ("c", ind.name as u64),
                    ("k", ctor.name as u64),
                    ("r", rec.name as u64),
                    ("block", block),
                    ("first", first),
                    ("params", params),
                    ("indices", indices),
                    ("full_indices", full_indices),
                    ("fields", fields),
                    ("full_fields", full_fields),
                    ("result_indices", result_indices),
                    ("full_result_indices", full_result_indices),
                    ("shifted", shifted),
                    ("rec_levels", rec_levels),
                    ("rec_const", rec_const as u64),
                    ("rec_applied", rec_applied as u64),
                    ("hyps", hyps_id),
                    ("calls", calls_id),
                    ("minor_binders", minor_binders_id),
                    ("major_args", major_args),
                    ("major_array", major_array),
                    ("prefix_with_motive", prefix_with_motive),
                    ("prefix", prefix_id),
                    ("rhs_binders", rhs_binders),
                    ("S", s as u64),
                    ("sort", sort as u64),
                    ("t_shifted", ty as u64),
                    ("k_shifted", ctor_ty as u64),
                    ("result_sort", result_sort as u64),
                    ("l", l as u64),
                    ("result", result as u64),
                    ("ind_const", ind_const as u64),
                    ("ctor_const", ctor_const as u64),
                    ("constructor", constructor as u64),
                    ("major_type", major_type as u64),
                    ("major", major as u64),
                    ("motive_sort", motive_sort as u64),
                    ("motive_tail", motive_tail as u64),
                    ("motive_ty", motive_ty as u64),
                    ("motive", motive as u64),
                    ("at_major", at_major as u64),
                    ("conclusion", conclusion as u64),
                    ("at_result", at_result as u64),
                    ("minor_result", minor_result as u64),
                    ("minor_ty", minor_ty as u64),
                    ("minor", minor as u64),
                    ("rhs_body", rhs_body as u64),
                    ("rhs_tail", rhs_tail as u64),
                    ("rhs", rhs as u64),
                    ("rec_body", rec_body as u64),
                    ("has_k", u64::from(k)),
                    ("erasable", u64::from(erasable)),
                    ("large", shift as u64),
                ],
                &premises,
                true,
                first,
            )?;
            r.rules
                .last_mut()
                .expect("final admission event")
                .source_scope = Some(ctor.lparams.clone());
            r.rules[stage]
                .instance
                .fields
                .insert("last".into(), Field::Integer(last));
            r.structural(
                "admission-span",
                &[("owner", block), ("first", first), ("last", last)],
            )?;

            tc.env.consts.remove(&ind.name);
            crate::inductive::add_inductive(
                tc.env,
                opts,
                vec![ind.clone()],
                vec![ctor.clone()],
                vec![rec.clone()],
            )?;
            for (c, kind) in [
                (ind, SlotKind::Inductive),
                (ctor, SlotKind::Constructor),
                (rec, SlotKind::Recursor),
            ] {
                r.publish_admission(c, kind, None, c.name as u64, last);
            }
            Ok(())
        });
        if result.is_err() {
            env.consts.remove(&ind.name);
        }
        self.arena_retention = Some(env.store.retention_stamp());
        result
    }

    fn open_raw(
        &mut self,
        tc: &mut TypeChecker<'_>,
        mut ty: E,
        fresh_count: u32,
        depth: &mut u64,
        shared: &[E],
    ) -> R<(Vec<E>, E)> {
        let mut locals = Vec::with_capacity(fresh_count as usize);
        for index in 0..shared.len() + fresh_count as usize {
            let ExprNode::Pi(domain, body) = tc.env.store.node(ty) else {
                return Self::unsupported("expected a syntactic Pi in the family telescope");
            };
            let x = if let Some(&x) = shared.get(index) {
                if self.free_variables[&x].ty != domain {
                    return Self::unsupported("constructor and family parameter domains differ");
                }
                x
            } else {
                let x = self.fresh(tc, domain, *depth)?;
                *depth += 1;
                locals.push(x);
                x
            };
            ty = tc.env.store.instantiate1(body, x);
        }
        Ok((locals, ty))
    }

    fn ordered_locals(&mut self, xs: &[E], d: u64) -> R<()> {
        self.structural("locals-after-nil", &[("xs", 0), ("d", d)])?;
        let mut p = 0;
        for &x in xs {
            let xs = self.expression_snoc(p, x);
            self.structural(
                "locals-after-snoc",
                &[("xs", xs), ("p", p), ("x", x as u64), ("d", d)],
            )?;
            p = xs;
        }
        Ok(())
    }

    fn formation(&mut self, tc: &mut TypeChecker<'_>, ty: E, offset: usize) -> R<Formation> {
        let (s, check) = self.infer(tc, ty, false)?;
        let (sort, red) = self.reduce(tc, s, true)?;
        if !matches!(tc.env.store.node(sort), ExprNode::Sort(_)) {
            return Self::unsupported("expected a sort for declaration formation");
        }
        let mut premises = vec![(offset, check)];
        self.optional_red(s, sort, red, offset + 1, &mut premises)?;
        Ok(Formation {
            inferred: s,
            sort,
            premises,
        })
    }

    fn array_contains(&mut self, x: E, entries: &[E]) -> R<bool> {
        let mut p = 0;
        let mut found = false;
        self.structural("contains-nil", &[("xs", p), ("x", x as u64)])?;
        for &tail in entries {
            let xs = self.expression_snoc(p, tail);
            let bit = found || x == tail;
            self.structural(
                "contains-snoc",
                &[
                    ("xs", xs),
                    ("p", p),
                    ("x", x as u64),
                    ("tail", tail as u64),
                    ("inner", u64::from(found)),
                    ("bit", u64::from(bit)),
                ],
            )?;
            found = bit;
            p = xs;
        }
        Ok(found)
    }

    fn family_fields(
        &mut self,
        tc: &mut TypeChecker<'_>,
        fields: &[E],
        ctx: &FieldContext<'_>,
    ) -> R<(bool, u64)> {
        let block = self.expression_array(&[ctx.member]);
        let indices = self.expression_array(ctx.indices);
        let prop = self.sign(tc, ctx.level, false)?;
        let form = if prop {
            "family-fields-prop"
        } else {
            "family-fields-snoc"
        };
        let mut p = 0;
        let mut erasable = true;
        let mut rank = self.push(
            "family-fields-nil",
            &[
                ("block", block),
                ("result_indices", indices),
                ("l", ctx.level as u64),
                ("fields", p),
            ],
            &[],
            true,
        )?;
        for &x in fields {
            let domain = self.free_variables[&x].ty;
            let Formation {
                inferred: s,
                sort,
                mut premises,
            } = self.formation(tc, domain, 1)?;
            let ExprNode::Sort(field_level) = tc.env.store.node(sort) else {
                unreachable!()
            };
            let visible = self.array_contains(x, ctx.indices)?;
            let next_erasable = erasable && (visible || tc.normalizes_to_zero(field_level));
            premises.push((0, rank));
            if !prop {
                premises.push((3, self.level_leq(tc, field_level, 0, ctx.level, 0)?));
            }
            let next = self.expression_snoc(p, x);
            rank = self.push(
                form,
                &[
                    ("block", block),
                    ("result_indices", indices),
                    ("l", ctx.level as u64),
                    ("fields", next),
                    ("p", p),
                    ("x", x as u64),
                    ("A", domain as u64),
                    ("S", s as u64),
                    ("sort", sort as u64),
                    ("field_level", field_level as u64),
                    ("visible", u64::from(visible)),
                    ("prefix_erasable", u64::from(erasable)),
                    ("erasable", u64::from(next_erasable)),
                ],
                &premises,
                true,
            )?;
            p = next;
            erasable = next_erasable;
        }
        Ok((erasable, rank))
    }
}
