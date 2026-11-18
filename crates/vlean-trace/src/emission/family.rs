use super::*;
use crate::{
    env::{ConstInfo, ConstKind, Env},
    level::ZERO,
    tc::Options,
};
use vlean_cert::SlotKind;

mod hypotheses;
use hypotheses::{Hypothesis, HypothesisContext};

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

struct FamilyContext<'a> {
    ind: &'a ConstInfo,
    rec: &'a ConstInfo,
    block: u64,
    member: E,
    params: &'a [E],
    universe_instance: &'a [L],
    shifted: u64,
    level: L,
    nidx: usize,
    ind_const: E,
    motive: E,
    min_depth: u64,
}

struct PreparedConstructor {
    fields: Vec<E>,
    hypotheses: Vec<Option<Hypothesis>>,
    min_depth: u64,
    minor: E,
    entry: E,
    row: Vec<(&'static str, u64)>,
    premises: Vec<(usize, u64)>,
}

impl Recording {
    /// Record a non-nested singleton family and an ordered list of constructors.
    /// Only the type is available while checking the constructors' formation.
    pub(crate) fn admit_inductive_family(
        &mut self,
        env: &mut Env,
        ind: &ConstInfo,
        ctors: &[ConstInfo],
        rec: &ConstInfo,
        opts: Options,
    ) -> R<()> {
        self.validate_retained_arena(env)?;
        if [ind, rec]
            .into_iter()
            .chain(ctors)
            .any(|c| env.get(c.name).is_some())
        {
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
        let ConstKind::Rec { k, ref rules, .. } = rec.kind else {
            return Self::unsupported("expected an inductive recursor");
        };
        if rules.len() != ctors.len() {
            return Self::unsupported("constructor and recursor rule counts differ");
        }
        let mut ordered_ctors: Vec<_> = ctors.iter().collect();
        ordered_ctors.sort_by_key(|ctor| match ctor.kind {
            ConstKind::Ctor { cidx, .. } => cidx,
            _ => u32::MAX,
        });
        if ordered_ctors
            .iter()
            .zip(rules)
            .any(|(ctor, rule)| ctor.name != rule.ctor)
        {
            return Self::unsupported("recursor rules do not follow constructor order");
        }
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
            // The block array is a scope-independent list of slot identities.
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

            r.set_scope(rec.lparams.clone());
            let elim = if shift == 1 {
                tc.env.store.levels.param(rec.lparams[0])
            } else {
                ZERO
            };
            let rec_universes: Vec<_> = rec
                .lparams
                .iter()
                .map(|&p| tc.env.store.levels.param(p))
                .collect();
            let universes = &rec_universes[shift..];
            let shifted = r.record_level_params(universes, shift as u64)?;
            let rec_levels = r.record_level_params(&rec_universes, 0)?;
            let rec_const = tc.env.store.cnst(rec.name, &rec_universes);
            let ty = r.instantiate_lparams(&mut tc, ind.ty, &ind.lparams, universes)?;
            let ind_const = tc.env.store.cnst(ind.name, universes);

            let mut serial = 0;
            let (params, index_ty) = r.open_raw(&mut tc, ty, num_params, &mut serial, &[])?;
            let motive_depth = serial;
            let min_depth = serial + 1 + ctors.len() as u64;
            serial = min_depth;
            let (indices, result_sort) =
                r.open_raw(&mut tc, index_ty, num_indices, &mut serial, &[])?;
            let ExprNode::Sort(l) = tc.env.store.node(result_sort) else {
                return Self::unsupported(
                    "expected a syntactic sort at the end of the family type",
                );
            };
            let mut ix_binders = params.clone();
            ix_binders.extend(&indices);
            let full_indices = r.concat(&params, &indices)?;
            if r.close_telescope(&mut tc, result_sort, &ix_binders, true)? != ty {
                return Self::unsupported("inductive type does not match its telescope");
            }

            let major_type = r.apps(&mut tc, ind_const, &ix_binders)?;
            let major = r.fresh(&mut tc, major_type, serial)?;
            serial += 1;
            let motive_sort = tc.env.store.sort(elim);
            let motive_tail = tc.env.store.pi(major_type, motive_sort);
            let motive_ty = r.close_telescope(&mut tc, motive_tail, &indices, true)?;
            let motive = r.fresh(&mut tc, motive_ty, motive_depth)?;
            let family = FamilyContext {
                ind,
                rec,
                block,
                member,
                params: &params,
                universe_instance: universes,
                shifted,
                level: l,
                nidx: indices.len(),
                ind_const,
                motive,
                min_depth,
            };

            let mut prepared = Vec::with_capacity(ctors.len());
            let mut minors = Vec::with_capacity(ctors.len());
            let mut constructor_entries = Vec::with_capacity(ctors.len());
            for (j, ctor) in ordered_ctors.iter().enumerate() {
                let constructor = r.prepare_family_constructor(
                    &mut tc,
                    &family,
                    ctor,
                    j,
                    motive_depth + 1 + j as u64,
                    &mut serial,
                )?;
                minors.push(constructor.minor);
                constructor_entries.push(constructor.entry);
                prepared.push(constructor);
            }

            let at_major = r.apps(&mut tc, motive, &indices)?;
            let conclusion = tc.env.store.app(at_major, major);
            let mut major_binders = indices.clone();
            major_binders.push(major);
            let major_args = r.concat(&indices, &[major])?;
            let rec_body = r.close_telescope(&mut tc, conclusion, &major_binders, true)?;
            let mut prefix = params.clone();
            prefix.push(motive);
            let prefix_with_motive = r.expression_array(&prefix);
            let prefix_id = r.concat(&prefix, &minors)?;
            prefix.extend(&minors);
            let rec_ty = r.close_telescope(&mut tc, rec_body, &prefix, true)?;
            let rec_applied = r.apps(&mut tc, rec_const, &prefix)?;
            if rec_ty != rec.ty {
                return Self::unsupported(
                    "constructed family recursor type differs from the export",
                );
            }
            for (locals, minimum) in [
                (ix_binders.as_slice(), 0),
                (indices.as_slice(), min_depth),
                (minors.as_slice(), motive_depth + 1),
            ] {
                r.ordered_locals(locals, minimum)?;
            }
            let params_id = r.expression_array(&params);
            let indices_id = r.expression_array(&indices);
            let major_array = r.expression_array(&[major]);

            let mut rhses = Vec::with_capacity(ctors.len());
            let mut rank_floor = first;
            for (constructor, rule) in prepared.iter_mut().zip(rules) {
                let rhs = r.finish_family_constructor(
                    &mut tc,
                    &family,
                    constructor,
                    &prefix,
                    rec_applied,
                )?;
                if rhs != rule.rhs {
                    return Self::unsupported(
                        "constructed computation rule differs from the export",
                    );
                }
                rhses.push(rhs);
                for &(_, q) in &constructor.premises {
                    rank_floor = rank_floor.max(q);
                }
            }
            let ctors_id = r.expression_array(&constructor_entries);
            let minors_id = r.expression_array(&minors);
            let rhses_id = r.expression_array(&rhses);
            for (j, ((constructor, ctor), rhs)) in prepared
                .iter_mut()
                .zip(&ordered_ctors)
                .zip(rhses)
                .enumerate()
            {
                r.get_expr(ctors_id, j, constructor.entry)?;
                r.get_expr(minors_id, j, constructor.minor)?;
                r.get_expr(rhses_id, j, rhs)?;
                constructor.row.extend([
                    ("ctors", ctors_id),
                    ("minors", minors_id),
                    ("rhses", rhses_id),
                    ("prefix", prefix_id),
                    ("rec_applied", rec_applied as u64),
                ]);
                r.push_with_floor(
                    "family-ctor",
                    &constructor.row,
                    &constructor.premises,
                    true,
                    rank_floor,
                )?;
                r.rules
                    .last_mut()
                    .expect("constructor admission event")
                    .source_scope = Some(ctor.lparams.clone());
            }
            let last = r.push_with_floor(
                "adm-family",
                &[
                    ("c", ind.name as u64),
                    ("r", rec.name as u64),
                    ("block", block),
                    ("first", first),
                    ("ctors", ctors_id),
                    ("minors", minors_id),
                    ("rhses", rhses_id),
                    ("params", params_id),
                    ("indices", indices_id),
                    ("full_indices", full_indices),
                    ("shifted", shifted),
                    ("rec_levels", rec_levels),
                    ("rec_const", rec_const as u64),
                    ("rec_applied", rec_applied as u64),
                    ("major_args", major_args),
                    ("major_array", major_array),
                    ("prefix_with_motive", prefix_with_motive),
                    ("prefix", prefix_id),
                    ("t_shifted", ty as u64),
                    ("result_sort", result_sort as u64),
                    ("l", l as u64),
                    ("ind_const", ind_const as u64),
                    ("major_type", major_type as u64),
                    ("major", major as u64),
                    ("motive_sort", motive_sort as u64),
                    ("motive_tail", motive_tail as u64),
                    ("motive_ty", motive_ty as u64),
                    ("motive", motive as u64),
                    ("at_major", at_major as u64),
                    ("conclusion", conclusion as u64),
                    ("rec_body", rec_body as u64),
                    ("has_k", u64::from(k)),
                    ("large", shift as u64),
                ],
                &[],
                true,
                rank_floor,
            )?;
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
                ctors.to_vec(),
                vec![rec.clone()],
            )?;
            for (c, kind) in [(ind, SlotKind::Inductive), (rec, SlotKind::Recursor)]
                .into_iter()
                .chain(ctors.iter().map(|ctor| (ctor, SlotKind::Constructor)))
            {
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

    fn prepare_family_constructor(
        &mut self,
        tc: &mut TypeChecker<'_>,
        ctx: &FamilyContext<'_>,
        ctor: &ConstInfo,
        j: usize,
        depth: u64,
        serial: &mut u64,
    ) -> R<PreparedConstructor> {
        let ConstKind::Ctor { num_fields, .. } = ctor.kind else {
            return Self::unsupported("expected an inductive constructor");
        };
        self.set_scope(ctor.lparams.clone());
        let Formation {
            inferred: s,
            sort,
            mut premises,
        } = self.formation(tc, ctor.ty, 0)?;
        self.set_scope(ctx.rec.lparams.clone());

        let ctor_ty =
            self.instantiate_lparams(tc, ctor.ty, &ctor.lparams, ctx.universe_instance)?;
        let ctor_const = tc.env.store.cnst(ctor.name, ctx.universe_instance);
        let (fields, result) = self.open_raw(tc, ctor_ty, num_fields, serial, ctx.params)?;
        self.inductive_application(
            tc,
            result,
            &[ctx.member],
            ctx.universe_instance,
            ctx.params,
            ctx.nidx,
        )?;
        let result_args = tc.env.store.app_args(result);
        let result_indices = &result_args[ctx.params.len()..];
        let field_context = FieldContext {
            member: ctx.member,
            indices: result_indices,
            level: ctx.level,
        };
        let (erasable, field_rank) = self.family_fields(tc, &fields, &field_context)?;
        premises.push((2, field_rank));
        let mut field_binders = ctx.params.to_vec();
        field_binders.extend(&fields);
        let full_fields = self.concat(ctx.params, &fields)?;
        let full_result_indices = self.concat(ctx.params, result_indices)?;
        if self.apps(tc, ctx.ind_const, &result_args)? != result
            || self.close_telescope(tc, result, &field_binders, true)? != ctor_ty
        {
            return Self::unsupported("constructor does not match the shared telescope");
        }
        self.ordered_locals(&field_binders, 0)?;
        self.ordered_locals(&fields, ctx.min_depth)?;

        let constructor = self.apps(tc, ctor_const, &field_binders)?;
        let at_result = self.apps(tc, ctx.motive, result_indices)?;
        let minor_result = tc.env.store.app(at_result, constructor);
        let min_depth = fields
            .last()
            .map_or(ctx.min_depth, |x| self.free_variables[x].level + 1);
        let hyp_ctx = ctx.hypotheses(min_depth);
        let hypotheses = self.build_hypotheses(tc, &hyp_ctx, &fields, serial)?;
        let hyps: Vec<_> = hypotheses.iter().flatten().map(|hyp| hyp.local).collect();
        self.ordered_locals(&hyps, min_depth)?;
        let minor_binders_id = self.concat(&fields, &hyps)?;
        let mut minor_binders = fields.clone();
        minor_binders.extend(&hyps);
        let minor_ty = self.close_telescope(tc, minor_result, &minor_binders, true)?;
        let minor = self.fresh(tc, minor_ty, depth)?;
        let entry = tc.env.store.cnst(ctor.name, &[]);
        let row = vec![
            ("c", ctx.ind.name as u64),
            ("k", ctor.name as u64),
            ("r", ctx.rec.name as u64),
            ("block", ctx.block),
            ("j", j as u64),
            ("nidx", ctx.nidx as u64),
            ("params", self.expression_array(ctx.params)),
            ("fields", self.expression_array(&fields)),
            ("full_fields", full_fields),
            ("result_indices", self.expression_array(result_indices)),
            ("full_result_indices", full_result_indices),
            ("shifted", ctx.shifted),
            ("hyps", self.expression_array(&hyps)),
            ("minor_binders", minor_binders_id),
            ("S", s as u64),
            ("sort", sort as u64),
            ("k_shifted", ctor_ty as u64),
            ("l", ctx.level as u64),
            ("result", result as u64),
            ("ind_const", ctx.ind_const as u64),
            ("ctor_const", ctor_const as u64),
            ("ctor_entry", entry as u64),
            ("constructor", constructor as u64),
            ("motive", ctx.motive as u64),
            ("at_result", at_result as u64),
            ("minor_result", minor_result as u64),
            ("minor_ty", minor_ty as u64),
            ("minor", minor as u64),
            ("erasable", u64::from(erasable)),
        ];
        Ok(PreparedConstructor {
            fields,
            hypotheses,
            min_depth,
            minor,
            entry,
            row,
            premises,
        })
    }

    fn finish_family_constructor(
        &mut self,
        tc: &mut TypeChecker<'_>,
        ctx: &FamilyContext<'_>,
        ctor: &mut PreparedConstructor,
        prefix: &[E],
        rec_applied: E,
    ) -> R<E> {
        let calls = self.record_hypotheses(
            tc,
            &ctx.hypotheses(ctor.min_depth),
            &ctor.fields,
            &ctor.hypotheses,
            rec_applied,
        )?;
        let rhs_binders = self.concat(prefix, &ctor.fields)?;
        let mut binders = prefix.to_vec();
        binders.extend(&ctor.fields);
        let rhs_body = self.apps(tc, ctor.minor, &ctor.fields)?;
        let rhs_tail = self.apps(tc, rhs_body, &calls)?;
        let rhs = self.close_telescope(tc, rhs_tail, &binders, false)?;
        ctor.row.extend([
            ("calls", self.expression_array(&calls)),
            ("rhs_binders", rhs_binders),
            ("rhs_body", rhs_body as u64),
            ("rhs_tail", rhs_tail as u64),
            ("rhs", rhs as u64),
        ]);
        Ok(rhs)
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

impl FamilyContext<'_> {
    fn hypotheses(&self, min_depth: u64) -> HypothesisContext<'_> {
        HypothesisContext {
            member: self.member,
            params: self.params,
            universes: self.universe_instance,
            ind_const: self.ind_const,
            motive: self.motive,
            nidx: self.nidx,
            min_depth,
        }
    }
}
