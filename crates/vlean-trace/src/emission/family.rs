use super::inductive::OpenTelescope;
use super::recursor::Computation;
use super::*;
use crate::{
    env::{ConstInfo, ConstKind, Env},
    level::ZERO,
    tc::Options,
};
use vlean_cert::SlotKind;
use vlean_import::NameNode;

mod hypotheses;
mod separation;
use hypotheses::{HypothesisContext, HypothesisRow, Recursion, Target};

type RowFields = Vec<(&'static str, u64)>;

struct Formation {
    inferred: E,
    sort: E,
    premises: Vec<(usize, u64)>,
}

struct FieldContext<'a> {
    block: u64,
    indices: &'a [E],
    level: L,
}

struct FamilyContext<'a> {
    ind: &'a ConstInfo,
    rec: &'a ConstInfo,
    i: usize,
    members: &'a [E],
    targets: &'a [Target],
    block: u64,
    params: &'a [E],
    universe_instance: &'a [L],
    shifted: u64,
    level: L,
    min_depth: u64,
}

struct PreparedConstructor {
    fields: Vec<E>,
    indices: Vec<E>,
    major: E,
    domains: Vec<E>,
    hypotheses: Vec<Recursion>,
    min_depth: u64,
    minor: E,
    entry: E,
    row: RowFields,
    premises: Vec<(usize, u64)>,
}

struct Admission {
    rule: &'static str,
    row: RowFields,
    premises: Vec<(usize, u64)>,
    source_scope: Option<Vec<N>>,
}

struct Source<'a> {
    i: usize,
    ind: &'a ConstInfo,
    rec: &'a ConstInfo,
    ctors: Vec<&'a ConstInfo>,
    nidx: u32,
}

struct FamilyOpening<'a> {
    members: &'a [E],
    full: &'a [L],
    shifted: &'a [L],
    elimination_sort: E,
}

struct Recursor {
    target: Target,
    rec_const: E,
    indices: Vec<E>,
    major: E,
    row: RowFields,
    premises: Vec<(usize, u64)>,
}

impl Recording {
    /// Admit an ordered, non-nested block. Only the type slots are available
    /// while checking constructor formation.
    pub(crate) fn admit_inductive_family(
        &mut self,
        env: &mut Env,
        types: &[ConstInfo],
        ctors: &[ConstInfo],
        recs: &[ConstInfo],
        opts: Options,
        private: bool,
    ) -> R<()> {
        self.validate_retained_arena(env)?;
        if types
            .iter()
            .chain(ctors)
            .chain(recs)
            .any(|c| env.get(c.name).is_some())
        {
            return Err(KernelError::operational(
                "inductive member name already present".into(),
            ));
        }
        let sources = Source::read(env, types, ctors, recs)?;
        let [first, ..] = sources.as_slice() else {
            return Self::unsupported("expected a nonempty inductive block");
        };
        let ConstKind::Induct { num_params, .. } = first.ind.kind else {
            unreachable!("checked inductive member");
        };
        let shift = first
            .rec
            .lparams
            .len()
            .checked_sub(first.ind.lparams.len())
            .filter(|&n| n <= 1)
            .ok_or_else(|| {
                KernelError::operational("invalid family recursor universe count".into())
            })?;
        if sources
            .iter()
            .any(|source| source.rec.lparams != first.rec.lparams)
        {
            return Self::unsupported("mutual recursors disagree on universe parameters");
        }

        let result = self.atomic(|r| {
            let members: Vec<_> = sources
                .iter()
                .map(|s| env.store.cnst(s.ind.name, &[]))
                .collect();
            let block = r.expression_array(&members);
            let mut tc = TypeChecker::new(env, opts);
            let (first_rank, stages) =
                r.stage_inductive_types(&mut tc, types, &members, block, 0)?;

            let scope = &first.rec.lparams;
            r.set_scope(scope.clone());
            let rec_universes: Vec<_> = scope
                .iter()
                .map(|&p| tc.env.store.levels.param(p))
                .collect();
            let elim = if shift == 1 { rec_universes[0] } else { ZERO };
            let universes = &rec_universes[shift..];
            let shifted = r.record_level_params(&tc, universes, shift as u64)?;
            let rec_levels = r.record_level_params(&tc, &rec_universes, 0)?;
            let rec_entries: Vec<_> = sources
                .iter()
                .map(|s| tc.env.store.cnst(s.rec.name, &[]))
                .collect();
            let rec_entries_id = r.expression_array(&rec_entries);
            let ty = r.instantiate_lparams(&mut tc, first.ind.ty, &first.ind.lparams, universes)?;
            let mut serial = 0;
            let (params, _) =
                r.telescope_locals(&mut tc, ty, num_params, &mut serial, &[], false)?;
            let (params_depth, motives_depth) = (serial, serial + sources.len() as u64);
            let min_depth = motives_depth + ctors.len() as u64;
            serial = min_depth;
            let scope = FamilyOpening {
                members: &members,
                full: &rec_universes,
                shifted: universes,
                elimination_sort: tc.env.store.sort(elim),
            };
            let mut recursors = Vec::with_capacity(sources.len());
            let mut result_level = None;
            let mut rank_floor = first_rank;
            for (i, source) in sources.iter().enumerate() {
                let (mut recursor, level) = r.open_family_member(
                    &mut tc,
                    source,
                    &params,
                    &scope,
                    params_depth + i as u64,
                    &mut serial,
                )?;
                let common = *result_level.get_or_insert(level);
                // `check_inductive_types`: the same universe up to `is_equivalent`.
                let normal = if level != common
                    && crate::lenient::skip(crate::lenient::Check::ForgeLevelLeq)
                {
                    r.attempt(|r| r.level_eq(&mut tc, level, common))
                        .unwrap_or(level)
                } else {
                    r.level_eq(&mut tc, level, common)?
                };
                recursor.row.push(("n", normal as u64));
                for &(_, rank) in &recursor.premises {
                    rank_floor = rank_floor.max(rank);
                }
                r.ordered_locals(&tc, &recursor.indices, min_depth)?;
                recursors.push(recursor);
                r.get_expr(&tc, rec_entries_id, i, rec_entries[i])?;
            }
            let level = result_level.expect("nonempty block");
            let motives: Vec<_> = recursors.iter().map(|r| r.target.motive).collect();
            let targets: Vec<_> = recursors.iter().map(|r| r.target).collect();
            let motives_id = r.expression_array(&motives);
            let params_id = r.expression_array(&params);
            r.ordered_locals(&tc, &motives, params_depth)?;

            let mut all_prepared = Vec::with_capacity(sources.len());
            let mut minors = Vec::with_capacity(ctors.len());
            let mut contexts = Vec::with_capacity(sources.len());
            for (i, source) in sources.iter().enumerate() {
                let context = FamilyContext {
                    ind: source.ind,
                    rec: source.rec,
                    i,
                    members: &members,
                    targets: &targets,
                    block,
                    params: &params,
                    universe_instance: universes,
                    shifted,
                    level,
                    min_depth,
                };
                let mut constructors = Vec::with_capacity(source.ctors.len());
                for (j, ctor) in source.ctors.iter().enumerate() {
                    let constructor = r.prepare_family_constructor(
                        &mut tc,
                        &context,
                        ctor,
                        j,
                        motives_depth + minors.len() as u64,
                        &mut serial,
                    )?;
                    minors.push(constructor.minor);
                    for &(_, q) in &constructor.premises {
                        rank_floor = rank_floor.max(q);
                    }
                    constructors.push(constructor);
                }
                contexts.push(context);
                all_prepared.push(constructors);
            }

            let prefix_with_motives = r.concat_with(Some(&tc), &params, &motives)?;
            let mut prefix = params.clone();
            prefix.extend(&motives);
            let prefix_id = r.concat_with(Some(&tc), &prefix, &minors)?;
            prefix.extend(&minors);
            let minors_id = r.expression_array(&minors);
            r.ordered_locals(&tc, &minors, motives_depth)?;
            let rec_apps = recursors
                .iter()
                .map(|rc| r.apps(&mut tc, rc.rec_const, &prefix))
                .collect::<R<Vec<_>>>()?;
            let common = [
                ("ax", first.ind.name as u64),
                ("block", block),
                ("rec_entries", rec_entries_id),
                ("params", params_id),
                ("motives", motives_id),
                ("minors", minors_id),
                ("prefix", prefix_id),
                ("shifted", shifted),
                ("l", level as u64),
                ("large", shift as u64),
            ];
            let hypothesis_key = [
                ("block", block),
                ("rec_entries", rec_entries_id),
                ("params", params_id),
                ("shifted", shifted),
                ("prefix", prefix_id),
                ("motives", motives_id),
            ];
            let mut offset = 0;
            let mut admissions = Vec::with_capacity(ctors.len() + sources.len());
            let mut computations = Vec::with_capacity(ctors.len());
            for (i, (((source, context), mut shape), constructors)) in sources
                .iter()
                .zip(&contexts)
                .zip(recursors)
                .zip(&mut all_prepared)
                .enumerate()
            {
                let ConstKind::Rec { k, ref rules, .. } = source.rec.kind else {
                    unreachable!("checked recursor");
                };
                r.get_expr(&tc, motives_id, i, shape.target.motive)?;
                let rec_body = r.close_family_rec(&mut tc, &mut shape, &prefix, source.rec.ty)?;
                let entries: Vec<_> = constructors.iter().map(|ctor| ctor.entry).collect();
                let mut rhses = Vec::with_capacity(entries.len());
                for (j, (ctor, rule)) in constructors.iter_mut().zip(rules).enumerate() {
                    let rhs = r.finish_family_constructor(
                        &mut tc,
                        context,
                        ctor,
                        &prefix,
                        &rec_apps,
                        &hypothesis_key,
                    )?;
                    for &(_, rank) in &ctor.premises {
                        rank_floor = rank_floor.max(rank);
                    }
                    let rhs = if rhs != rule.rhs
                        && source.ctors[j].name == rule.ctor
                        && crate::lenient::skip(crate::lenient::Check::ForgeRuleRhs)
                    {
                        rule.rhs
                    } else {
                        rhs
                    };
                    if rhs != rule.rhs || source.ctors[j].name != rule.ctor {
                        return Self::unsupported(
                            "constructed computation rule differs from the export",
                        );
                    }
                    let mut binders = prefix.clone();
                    binders.extend(&ctor.fields);
                    computations.push((
                        shape.rec_const,
                        ctor.indices.clone(),
                        ctor.major,
                        binders,
                        rhs,
                    ));
                    rhses.push(rhs);
                }
                let ctors_id = r.expression_array(&entries);
                let rhses_id = r.expression_array(&rhses);
                let member_fields = [
                    ("offset", offset as u64),
                    ("ctors", ctors_id),
                    ("rhses", rhses_id),
                    ("rec_applied", rec_apps[i] as u64),
                ];
                for (j, (ctor, rhs)) in constructors.iter_mut().zip(rhses).enumerate() {
                    r.get_expr(&tc, ctors_id, j, ctor.entry)?;
                    r.get_expr(&tc, minors_id, offset + j, ctor.minor)?;
                    r.get_expr(&tc, rhses_id, j, rhs)?;
                    // The constructor already carries its local block terms.
                    ctor.row.extend(
                        common.iter().filter(|(key, _)| {
                            !matches!(*key, "block" | "params" | "shifted" | "l")
                        }),
                    );
                    ctor.row.extend(member_fields);
                    ctor.row.push(("rec_const", shape.rec_const as u64));
                    admissions.push(Admission {
                        rule: "family-ctor",
                        row: std::mem::take(&mut ctor.row),
                        premises: std::mem::take(&mut ctor.premises),
                        source_scope: Some(source.ctors[j].lparams.clone()),
                    });
                }
                shape.row.extend(common);
                shape.row.extend(member_fields);
                shape.row.extend([
                    ("c", source.ind.name as u64),
                    ("r", source.rec.name as u64),
                    ("i", i as u64),
                    ("ind_entry", members[i] as u64),
                    ("rec_entry", rec_entries[i] as u64),
                    ("first", first_rank),
                    ("rec_levels", rec_levels),
                    ("rec_body", rec_body as u64),
                    ("has_k", u64::from(k)),
                ]);
                admissions.push(Admission {
                    rule: "adm-family",
                    row: shape.row,
                    premises: shape.premises,
                    source_scope: None,
                });
                offset += entries.len();
            }
            let ready = rank_floor;
            let member_stages = r.stage_members(
                &mut tc,
                block,
                ready,
                &[(ctors, SlotKind::Constructor), (recs, SlotKind::Recursor)],
                private,
            )?;
            rank_floor = r.last_admission_rank;
            for row in &mut admissions {
                row.row.push(("ready", ready));
            }
            for (row, source) in admissions
                .iter_mut()
                .filter(|row| row.rule == "adm-family")
                .zip(&sources)
            {
                // Each check has a fixed environment. Do not retain providers
                // across staging, or across computations with different locals.
                let (sort, rank) =
                    r.with_judgments(|r| r.check_recursor_type(&mut tc, source.rec.ty))?;
                row.row.push(("rec_S", sort as u64));
                row.premises.push((2, rank));
                rank_floor = rank_floor.max(rank);
            }
            let mut checks = Vec::with_capacity(computations.len());
            for (head, indices, major, binders, rhs) in &computations {
                let computation = r.forgeable(|r| {
                    r.with_judgments(|r| {
                        r.recursor_computation(
                            &mut tc,
                            Computation {
                                head: *head,
                                prefix: &prefix,
                                indices,
                                major: *major,
                                binders,
                                rhs: *rhs,
                            },
                        )
                    })
                })?;
                if let Some(proof) = computation {
                    for &(_, rank) in &proof.premises {
                        rank_floor = rank_floor.max(rank);
                    }
                    checks.push(proof);
                }
            }
            for proof in checks {
                r.push_with_floor(
                    "recursor-rule",
                    &proof.row,
                    &proof.premises,
                    true,
                    rank_floor,
                )?;
            }
            for row in admissions {
                r.push_in_scope(
                    row.rule,
                    &row.row,
                    &row.premises,
                    true,
                    rank_floor,
                    (None, row.source_scope.as_deref()),
                )?;
            }
            let mut end = common.to_vec();
            end.extend([
                ("prefix_with_motives", prefix_with_motives),
                ("first", first_rank),
                ("ready", ready),
            ]);
            let last = r.push_with_floor("adm-family-block", &end, &[], true, rank_floor)?;
            r.seal_stages(
                &tc,
                block,
                first_rank,
                last,
                stages.into_iter().chain(member_stages),
            )?;

            for member in types.iter().chain(ctors).chain(recs) {
                tc.env.consts.remove(&member.name);
            }
            crate::inductive::add_inductive(
                tc.env,
                opts,
                types.to_vec(),
                ctors.to_vec(),
                recs.to_vec(),
            )?;
            for (members, kind) in [
                (types, SlotKind::Inductive),
                (ctors, SlotKind::Constructor),
                (recs, SlotKind::Recursor),
            ] {
                for member in members {
                    r.publish_admission(
                        member,
                        kind.clone(),
                        None,
                        member.name as u64,
                        last,
                        private,
                    );
                }
            }
            Ok(())
        });
        if result.is_err() {
            for member in types.iter().chain(ctors).chain(recs) {
                env.consts.remove(&member.name);
            }
        }
        self.arena_retention = Some(env.store.retention_stamp());
        result
    }

    pub(super) fn stage_inductive_types(
        &mut self,
        tc: &mut TypeChecker<'_>,
        types: &[ConstInfo],
        members: &[E],
        block: u64,
        rank_floor: u64,
    ) -> R<(u64, Vec<usize>)> {
        let mut formed = Vec::with_capacity(members.len());
        let mut floor = self.last_admission_rank.max(rank_floor);
        for ty in types {
            self.set_scope(ty.lparams.clone());
            if self.occurs(tc, ty.ty, members)?
                && !crate::lenient::skip(crate::lenient::Check::ForgeTypeOccurrence)
            {
                return Self::unsupported("an inductive type mentions its block");
            }
            let formation = self.formation(tc, ty.ty, 0)?;
            for &(_, rank) in &formation.premises {
                floor = floor.max(rank);
            }
            formed.push(formation);
        }
        let mut stage = Vec::with_capacity(members.len());
        let mut first = 0;
        for (i, ((ty, proof), &entry)) in types.iter().zip(formed).zip(members).enumerate() {
            self.set_scope(ty.lparams.clone());
            self.get_expr(tc, block, i, entry)?;
            stage.push(self.rules.len());
            first = self.push_with_floor(
                "adm-family-type",
                &[
                    ("c", ty.name as u64),
                    ("block", block),
                    ("i", i as u64),
                    ("entry", entry as u64),
                    ("last", 0),
                    ("S", proof.inferred as u64),
                    ("sort", proof.sort as u64),
                ],
                &proof.premises,
                true,
                floor,
            )?;
            self.publish_admission(ty, SlotKind::Inductive, None, ty.name as u64, first, false);
            tc.env.add(ty.clone());
        }
        Ok((first, stage))
    }

    fn open_family_member(
        &mut self,
        tc: &mut TypeChecker<'_>,
        source: &Source<'_>,
        params: &[E],
        universes: &FamilyOpening<'_>,
        depth: u64,
        serial: &mut u64,
    ) -> R<(Recursor, L)> {
        let ty =
            self.instantiate_lparams(tc, source.ind.ty, &source.ind.lparams, universes.shifted)?;
        let ind_const = tc.env.store.cnst(source.ind.name, universes.shifted);
        let (indices, _) = self.telescope_locals(tc, ty, source.nidx, serial, params, false)?;
        let mut binders = params.to_vec();
        binders.extend(&indices);
        let shared = if source.i == 0 { &[][..] } else { params };
        let telescope = self.open_telescope(
            tc,
            ty,
            &binders.iter().copied().map(Some).collect::<Vec<_>>(),
            OpenTelescope {
                block: universes.members,
                shared,
                raw: false,
                index_start: Some(params.len()),
            },
        )?;
        let terminal = telescope.result;
        let (result_sort, red) = self.reduce(tc, terminal, true)?;
        let level = match tc.env.store.node(result_sort) {
            ExprNode::Sort(level) => level,
            _ if crate::lenient::skip(crate::lenient::Check::ForgeSort) => ZERO,
            _ => return Self::unsupported("expected the family telescope to end in a sort"),
        };
        let mut premises = vec![(0, telescope.rank)];
        self.optional_red(terminal, result_sort, red, 1, &mut premises)?;
        self.ordered_locals(tc, &binders, 0)?;
        let full_indices = self.concat_with(Some(tc), params, &indices)?;
        let major_type = self.apps(tc, ind_const, &binders)?;
        let major = self.fresh(tc, major_type, *serial)?;
        *serial += 1;
        let motive_tail = tc.env.store.pi(major_type, universes.elimination_sort);
        let motive_ty = self.close_telescope(tc, motive_tail, &indices, true)?;
        let motive = self.fresh(tc, motive_ty, depth)?;
        let rec_const = tc.env.store.cnst(source.rec.name, universes.full);
        let row = vec![
            ("t_shifted", ty as u64),
            ("full_indices", full_indices),
            ("domains", self.expression_array(&telescope.domains)),
            ("indices", self.expression_array(&indices)),
            ("result_sort", result_sort as u64),
            ("result_level", level as u64),
            ("terminal", terminal as u64),
            ("shared_params", self.expression_array(shared)),
            ("major_type", major_type as u64),
            ("major", major as u64),
            ("ind_const", ind_const as u64),
            ("motive", motive as u64),
            ("motive_ty", motive_ty as u64),
            ("motive_sort", universes.elimination_sort as u64),
            ("motive_tail", motive_tail as u64),
            ("rec_const", rec_const as u64),
        ];
        let target = Target {
            name: source.ind.name,
            nidx: indices.len(),
            motive,
            ind_const,
        };
        Ok((
            Recursor {
                target,
                rec_const,
                indices,
                major,
                row,
                premises,
            },
            level,
        ))
    }

    fn close_family_rec(
        &mut self,
        tc: &mut TypeChecker<'_>,
        rec: &mut Recursor,
        prefix: &[E],
        expected: E,
    ) -> R<E> {
        let at_major = self.apps(tc, rec.target.motive, &rec.indices)?;
        let conclusion = tc.env.store.app(at_major, rec.major);
        let mut binders = rec.indices.clone();
        binders.push(rec.major);
        let major_args = self.concat_with(Some(tc), &rec.indices, &[rec.major])?;
        let body = self.close_telescope(tc, conclusion, &binders, true)?;
        if self.close_telescope(tc, body, prefix, true)? != expected {
            return Self::unsupported("constructed family recursor type differs from the export");
        }
        rec.row.extend([
            ("at_major", at_major as u64),
            ("conclusion", conclusion as u64),
            ("major_args", major_args),
            ("major_array", self.expression_array(&[rec.major])),
        ]);
        Ok(body)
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
        let (fields, result) =
            self.telescope_locals(tc, ctor_ty, num_fields, serial, ctx.params, true)?;
        let target = ctx.targets[ctx.i];
        let actual = self.inductive_application(
            tc,
            result,
            ctx.members,
            ctx.universe_instance,
            ctx.params,
            target.nidx,
        )?;
        if actual != ctx.i {
            return Self::unsupported("constructor returns a different inductive");
        }
        let result_args = tc.env.store.app_args(result);
        let result_indices = &result_args[ctx.params.len()..];
        let field_context = FieldContext {
            block: ctx.block,
            indices: result_indices,
            level: ctx.level,
        };
        let mut field_binders = ctx.params.to_vec();
        field_binders.extend(&fields);
        let full_fields = self.concat_with(Some(tc), ctx.params, &fields)?;
        let full_result_indices = self.concat_with(Some(tc), ctx.params, result_indices)?;
        let telescope = self.open_telescope(
            tc,
            ctor_ty,
            &field_binders.iter().copied().map(Some).collect::<Vec<_>>(),
            OpenTelescope {
                block: ctx.members,
                shared: ctx.params,
                raw: true,
                index_start: None,
            },
        )?;
        premises.push((3, telescope.rank));
        let mut domains = telescope.domains;
        let domain_suffix = domains.split_off(ctx.params.len());
        let full_domains = self.concat_with(Some(tc), &domains, &domain_suffix)?;
        let params_domains = self.expression_array(&domains);
        let (erasable, field_rank) =
            self.family_fields(tc, &fields, &domain_suffix, &field_context)?;
        premises.push((2, field_rank));
        if self.apps(tc, target.ind_const, &result_args)? != result || telescope.result != result {
            return Self::unsupported("constructor does not match the shared telescope");
        }
        self.ordered_locals(tc, &field_binders, 0)?;
        self.ordered_locals(tc, &fields, ctx.min_depth)?;

        let constructor = self.apps(tc, ctor_const, &field_binders)?;
        let at_result = self.apps(tc, target.motive, result_indices)?;
        let minor_result = tc.env.store.app(at_result, constructor);
        let min_depth = fields
            .last()
            .map_or(ctx.min_depth, |x| self.free_variables[x].level + 1);
        let hyp_ctx = HypothesisContext {
            members: ctx.members,
            params: ctx.params,
            universes: ctx.universe_instance,
            targets: ctx.targets,
            min_depth,
        };
        let hypotheses = self.build_hypotheses(tc, &hyp_ctx, &fields, &domain_suffix, serial)?;
        let hyps: Vec<_> = hypotheses.iter().filter_map(Recursion::local).collect();
        self.ordered_locals(tc, &hyps, min_depth)?;
        let minor_binders_id = self.concat_with(Some(tc), &fields, &hyps)?;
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
            ("i", ctx.i as u64),
            ("j", j as u64),
            ("nidx", target.nidx as u64),
            ("params", self.expression_array(ctx.params)),
            ("fields", self.expression_array(&fields)),
            ("full_fields", full_fields),
            ("param_domains", params_domains),
            ("domains", self.expression_array(&domain_suffix)),
            ("full_domains", full_domains),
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
            ("ind_const", target.ind_const as u64),
            ("ctor_const", ctor_const as u64),
            ("ctor_entry", entry as u64),
            ("constructor", constructor as u64),
            ("motive", target.motive as u64),
            ("at_result", at_result as u64),
            ("minor_result", minor_result as u64),
            ("minor_ty", minor_ty as u64),
            ("minor", minor as u64),
            ("erasable", u64::from(erasable)),
        ];
        Ok(PreparedConstructor {
            fields,
            indices: result_indices.to_vec(),
            major: constructor,
            domains: domain_suffix,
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
        rec_apps: &[E],
        hypothesis_key: &[(&'static str, u64)],
    ) -> R<E> {
        let hypothesis = HypothesisRow {
            key: hypothesis_key,
            targets: ctx.targets,
            rec_apps,
            min_depth: ctor.min_depth,
        };
        let (calls, recursive_fields, is_rec, rank) = self.record_hypotheses(
            tc,
            &hypothesis,
            &ctor.fields,
            &ctor.domains,
            &ctor.hypotheses,
        )?;
        let result_indices = self.expression_array(&ctor.indices);
        self.record_locals_absent(tc, recursive_fields, result_indices)?;
        ctor.premises.push((4, rank));
        let rhs_binders = self.concat_with(Some(tc), prefix, &ctor.fields)?;
        let mut binders = prefix.to_vec();
        binders.extend(&ctor.fields);
        let rhs_body = self.apps(tc, ctor.minor, &ctor.fields)?;
        let rhs_tail = self.apps(tc, rhs_body, &calls)?;
        let rhs = self.close_telescope(tc, rhs_tail, &binders, false)?;
        ctor.row.extend([
            ("is_rec", u64::from(is_rec)),
            ("calls", self.expression_array(&calls)),
            ("recursive_fields", recursive_fields),
            ("rhs_binders", rhs_binders),
            ("rhs_body", rhs_body as u64),
            ("rhs_tail", rhs_tail as u64),
            ("rhs", rhs as u64),
        ]);
        Ok(rhs)
    }

    fn telescope_locals(
        &mut self,
        tc: &mut TypeChecker<'_>,
        mut ty: E,
        fresh_count: u32,
        depth: &mut u64,
        shared: &[E],
        raw: bool,
    ) -> R<(Vec<E>, E)> {
        let mut locals = Vec::with_capacity(fresh_count as usize);
        for index in 0..shared.len() + fresh_count as usize {
            if !raw {
                ty = self.reduce(tc, ty, true)?.0;
            }
            let ExprNode::Pi(domain, body) = tc.env.store.node(ty) else {
                return Self::unsupported("expected a Pi in the family telescope");
            };
            let x = if let Some(&x) = shared.get(index) {
                x
            } else {
                let domain = self.strip_annotations(tc, domain)?;
                let x = self.fresh(tc, domain, *depth)?;
                *depth += 1;
                locals.push(x);
                x
            };
            ty = tc.env.store.instantiate1(body, x);
        }
        Ok((locals, ty))
    }

    pub(super) fn ordered_locals(&mut self, tc: &TypeChecker<'_>, xs: &[E], d: u64) -> R<()> {
        self.provide_structural(tc, "locals-after-nil", &[("xs", 0), ("d", d)])?;
        let mut p = 0;
        for &x in xs {
            let xs = self.expression_snoc(p, x);
            self.provide_structural(
                tc,
                "locals-after-snoc",
                &[("xs", xs), ("p", p), ("x", x as u64), ("d", d)],
            )?;
            p = xs;
        }
        Ok(())
    }

    fn formation(&mut self, tc: &mut TypeChecker<'_>, ty: E, offset: usize) -> R<Formation> {
        let ((s, check), (sort, red)) = self.with_judgments(|r| {
            let inferred = r.infer(tc, ty, false)?;
            Ok((inferred, r.reduce(tc, inferred.0, true)?))
        })?;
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

    fn array_contains(&mut self, tc: &TypeChecker<'_>, x: E, entries: &[E]) -> R<bool> {
        let mut p = 0;
        let mut found = false;
        self.provide_structural(tc, "contains-nil", &[("xs", p), ("x", x as u64)])?;
        for &tail in entries {
            let xs = self.expression_snoc(p, tail);
            let bit = found || x == tail;
            self.provide_structural(
                tc,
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
        domains: &[E],
        ctx: &FieldContext<'_>,
    ) -> R<(bool, u64)> {
        let block = ctx.block;
        let indices = self.expression_array(ctx.indices);
        let prop = self.sign(tc, ctx.level, false)?;
        let form = if prop {
            "family-fields-prop"
        } else {
            "family-fields-snoc"
        };
        let mut p = 0;
        let mut previous_domains = 0;
        let mut erasable = true;
        let mut rank = self.push(
            tc,
            "family-fields-nil",
            &[
                ("block", block),
                ("result_indices", indices),
                ("l", ctx.level as u64),
                ("fields", p),
                ("domains", previous_domains),
            ],
            &[],
            true,
        )?;
        for (&x, &domain) in fields.iter().zip(domains) {
            let Formation {
                inferred: s,
                sort,
                mut premises,
            } = self.formation(tc, domain, 1)?;
            let ExprNode::Sort(field_level) = tc.env.store.node(sort) else {
                unreachable!()
            };
            let visible = self.array_contains(tc, x, ctx.indices)?;
            let next_erasable = erasable && (visible || tc.normalizes_to_zero(field_level));
            premises.push((0, rank));
            if !prop {
                premises.push((3, self.level_leq(tc, field_level, ctx.level)?));
            }
            let next = self.expression_snoc(p, x);
            let domains = self.expression_snoc(previous_domains, domain);
            rank = self.push(
                tc,
                form,
                &[
                    ("block", block),
                    ("result_indices", indices),
                    ("l", ctx.level as u64),
                    ("fields", next),
                    ("domains", domains),
                    ("previous_domains", previous_domains),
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
            previous_domains = domains;
            erasable = next_erasable;
        }
        Ok((erasable, rank))
    }
}

impl<'a> Source<'a> {
    fn read(
        env: &Env,
        types: &'a [ConstInfo],
        ctors: &'a [ConstInfo],
        recs: &'a [ConstInfo],
    ) -> R<Vec<Self>> {
        let constructors: HashMap<_, _> = ctors.iter().map(|c| (c.name, c)).collect();
        let recursors: HashMap<_, _> = recs
            .iter()
            .filter_map(|r| match &env.names[r.name as usize] {
                NameNode::Str(parent, suffix) if suffix == "rec" => Some((*parent, r)),
                _ => None,
            })
            .collect();
        let mut total = 0;
        let mut sources = Vec::with_capacity(types.len());
        for (i, ind) in types.iter().enumerate() {
            let ConstKind::Induct {
                num_nested: 0,
                num_indices,
                ctors,
                ..
            } = &ind.kind
            else {
                return Recording::unsupported("expected a non-nested inductive block");
            };
            let rec = *recursors
                .get(&ind.name)
                .ok_or_else(|| KernelError::operational("missing recursor in export".into()))?;
            let ConstKind::Rec { rules, .. } = &rec.kind else {
                return Recording::unsupported("expected an inductive recursor");
            };
            if rules.len() != ctors.len() {
                return Recording::unsupported("constructor and recursor rule counts differ");
            }
            let ctors = ctors
                .iter()
                .map(|name| {
                    constructors.get(name).copied().ok_or_else(|| {
                        KernelError::operational("missing constructor in export".into())
                    })
                })
                .collect::<R<Vec<_>>>()?;
            total += ctors.len();
            sources.push(Self {
                i,
                ind,
                rec,
                ctors,
                nidx: *num_indices,
            });
        }
        if total != ctors.len() || sources.len() != recs.len() {
            return Recording::unsupported("unexpected member in inductive export");
        }
        Ok(sources)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn formation_keeps_judgments_local_to_the_staged_environment() {
        let mut env = Env::default();
        let prop = env.store.sort(ZERO);
        let invalid = env.store.bvar(0);
        let mut tc = TypeChecker::new(
            &mut env,
            Options {
                unfold_theorems: false,
            },
        );
        let mut r = Recording::new();
        r.with_judgments(|r| {
            let outer = Query::Type(prop, false);
            // Simulate an outer phase with different providers. Formation
            // must infer the sort afresh and restore the outer phase on exit.
            r.remember(outer, invalid, 123);
            let formed = r.formation(&mut tc, prop, 0)?;
            assert_ne!(formed.inferred, invalid);
            assert_eq!(r.lookup(outer), Some((invalid, 123)));
            assert!(r.formation(&mut tc, invalid, 0).is_err());
            assert_eq!(r.lookup(outer), Some((invalid, 123)));
            Ok(())
        })
        .unwrap();
    }
}
