use super::recursor::{Computation, ComputationProof, Row};
use super::*;
use crate::{
    env::{ConstInfo, ConstKind, Env},
    tc::Options,
};
use vlean_cert::SlotKind;

impl Recording {
    pub(super) fn record_level_params(
        &mut self,
        tc: &TypeChecker<'_>,
        levels: &[L],
        start: u64,
    ) -> R<u64> {
        let array = self.level_array(levels);
        let mut us = array;
        while let Some((p, u)) = self.level_arrays[us as usize] {
            self.provide_structural(
                tc,
                "lparams-snoc",
                &[("us", us), ("start", start), ("p", p), ("u", u as u64)],
            )?;
            us = p;
        }
        self.provide_structural(tc, "lparams-nil", &[("us", us), ("start", start)])?;
        Ok(array)
    }

    pub(crate) fn admit_direct_inductive(
        &mut self,
        env: &mut Env,
        ind: &ConstInfo,
        ctors: &[ConstInfo],
        rec: &ConstInfo,
        opts: Options,
    ) -> R<()> {
        self.validate_retained_arena(env)?;
        let ConstKind::Induct {
            num_params: 0,
            num_indices: 0,
            num_nested: 0,
            ctors: names,
            ..
        } = &ind.kind
        else {
            return Self::unsupported(
                "direct inductive admission requires zero parameters and indices",
            );
        };
        let ExprNode::Sort(sort) = env.store.node(ind.ty) else {
            return Self::unsupported("direct inductive type must be a sort");
        };
        let ConstKind::Rec { rules, .. } = &rec.kind else {
            return Self::unsupported("missing direct inductive recursor");
        };
        if ctors.len() != names.len() || rules.len() != ctors.len() || ctors.is_empty() {
            return Self::unsupported("direct inductive member counts or universe scopes");
        }
        let members = || [ind, rec].into_iter().chain(ctors);
        if members().any(|c| env.get(c.name).is_some()) {
            return Self::unsupported("direct inductive member name already present");
        }
        let result = self.atomic(|r| {
            r.set_scope(ind.lparams.clone());
            let original: Vec<_> = ind
                .lparams
                .iter()
                .map(|&p| env.store.levels.param(p))
                .collect();

            let self_ty = env.store.cnst(ind.name, &original);
            let mut fields = HashMap::new();
            for ctor in ctors {
                if ctor.ty == self_ty {
                    continue;
                }
                let ExprNode::Pi(domain, result) = env.store.node(ctor.ty) else {
                    return Self::unsupported("expected a nullary or unary constructor");
                };
                if result != self_ty {
                    return Self::unsupported(
                        "constructor must return the inductive at its declared universes",
                    );
                }
                if domain != self_ty {
                    fields.insert(ctor.name, domain);
                }
            }
            let mut tc = TypeChecker::new(env, opts);
            let levels = r.record_level_params(&tc, &original, 0)?;
            let prop = if r.sign(&tc, sort, true)? {
                false
            } else if r.sign(&tc, sort, false)? {
                true
            } else {
                return Self::unsupported(
                    "direct inductive requires a positive or zero result universe",
                );
            };
            let mut rank_floor = r.last_admission_rank;
            for ctor in ctors {
                if let Some(&domain) = fields.get(&ctor.name) {
                    if prop {
                        return Self::unsupported("external fields in proposition-valued blocks");
                    }
                    let rank =
                        r.record_field(&mut tc, ind.name, ctor.name, self_ty, domain, sort)?;
                    rank_floor = rank_floor.max(rank);
                }
            }
            let shift = usize::from(!prop || ctors.len() == 1);
            if rec.lparams.len() != ind.lparams.len() + shift {
                return Self::unsupported("direct recursor elimination universe");
            }
            r.set_scope(rec.lparams.clone());
            let rec_levels: Vec<_> = rec
                .lparams
                .iter()
                .map(|&p| tc.env.store.levels.param(p))
                .collect();
            let rec_const = tc.env.store.cnst(rec.name, &rec_levels);
            r.record_level_params(&tc, &rec_levels, 0)?;
            r.record_level_params(&tc, &rec_levels[shift..], shift as u64)?;
            let constants: Vec<_> = names
                .iter()
                .map(|&n| env.store.cnst(n, &rec_levels[shift..]))
                .collect();
            let bodies: Vec<_> = rules.iter().map(|rule| rule.rhs).collect();
            let ctors_id = r.expression_array(&constants);
            let rules_id = r.expression_array(&bodies);
            let mut tc = TypeChecker::new(env, opts);
            for ctor in ctors {
                if let Some(&domain) = fields.get(&ctor.name) {
                    r.instantiate_lparams(&mut tc, domain, &ind.lparams, &rec_levels[shift..])?;
                }
            }
            for (j, (&entry, rule)) in constants.iter().zip(rules).enumerate() {
                r.get_expr(&tc, ctors_id, j, entry)?;
                let tail = r.record_lam_prefix(&tc, rec.ty, rule.rhs, ctors.len() as u64 + 1)?;
                if rule.nfields == 1 && !fields.contains_key(&rule.ctor) {
                    let ExprNode::Lam(_, body) = tc.env.store.node(tail) else {
                        return Self::unsupported("recursive constructor rule field binder");
                    };
                    let ExprNode::App(_, call) = tc.env.store.node(body) else {
                        return Self::unsupported("recursive constructor rule application");
                    };
                    r.record_bvar_app(&tc, call, rec_const, ctors.len() as u64 + 2)?;
                }
            }
            let first = rank_floor
                .checked_add(1)
                .ok_or_else(|| KernelError::operational("emission rank overflow".into()))?;
            let stages = r.stage_members(
                &mut tc,
                ctors_id,
                first,
                &[
                    (std::slice::from_ref(ind), SlotKind::Inductive),
                    (std::slice::from_ref(rec), SlotKind::Recursor),
                    (ctors, SlotKind::Constructor),
                ],
                false,
            )?;
            let (sort, rec_check) = r.check_recursor_type(&mut tc, rec.ty)?;
            rank_floor = r.last_admission_rank.max(rec_check);
            let mut checks = Vec::with_capacity(rules.len());
            for (&entry, rule) in constants.iter().zip(rules) {
                let computation = r.forgeable(|r| {
                    r.direct_computation(
                        &mut tc,
                        rec_const,
                        entry,
                        rule.rhs,
                        ctors.len(),
                        rule.nfields as usize,
                    )
                })?;
                if let Some((direct, proof)) = computation {
                    for &(_, rank) in &proof.premises {
                        rank_floor = rank_floor.max(rank);
                    }
                    checks.push((direct, proof));
                }
            }
            for (direct, proof) in checks {
                r.push_with_floor(
                    "recursor-rule",
                    &proof.row,
                    &proof.premises,
                    true,
                    rank_floor,
                )?;
                r.push_with_floor("recursor-direct-rule", &direct, &[], true, rank_floor)?;
            }
            let rank = r.push_in_scope(
                if prop {
                    "adm-direct-prop"
                } else {
                    "adm-direct"
                },
                &[
                    ("c", ind.name as u64),
                    ("r", rec.name as u64),
                    ("ctors", ctors_id),
                    ("rules", rules_id),
                    ("levels", levels),
                    ("rec", rec_const as u64),
                    ("first", first),
                    ("rec_S", sort as u64),
                ],
                &[(0, rec_check)],
                true,
                rank_floor,
                (None, Some(&ind.lparams)),
            )?;
            r.seal_stages(&tc, ctors_id, first, rank, stages)?;
            for member in members() {
                env.consts.remove(&member.name);
            }
            // Native admission is last so a witness failure never leaves members installed.
            crate::inductive::add_inductive(
                env,
                opts,
                vec![ind.clone()],
                ctors.to_vec(),
                vec![rec.clone()],
            )?;
            r.publish_admission(ind, SlotKind::Inductive, None, ind.name as u64, rank, false);
            for ctor in ctors {
                r.publish_admission(
                    ctor,
                    SlotKind::Constructor,
                    None,
                    ctor.name as u64,
                    rank,
                    false,
                );
            }
            r.publish_admission(rec, SlotKind::Recursor, None, rec.name as u64, rank, false);
            Ok(())
        });
        if result.is_err() {
            for member in members() {
                env.consts.remove(&member.name);
            }
        }
        self.arena_retention = Some(env.store.retention_stamp());
        result
    }

    fn direct_computation(
        &mut self,
        tc: &mut TypeChecker<'_>,
        head: E,
        entry: E,
        rhs: E,
        count: usize,
        nfields: usize,
    ) -> R<(Row, ComputationProof)> {
        let mut rhs_open = rhs;
        let mut binders = Vec::with_capacity(count + 1 + nfields);
        for depth in 0..count + 1 + nfields {
            let ExprNode::Lam(domain, body) = tc.env.store.node(rhs_open) else {
                return Self::unsupported("missing direct recursor rule binder");
            };
            let local = self.fresh(tc, domain, depth as u64)?;
            binders.push(local);
            rhs_open = self.instantiate(tc, body, &[local], 0)?;
        }
        self.ordered_locals(tc, &binders, 0)?;
        if self.close_telescope(tc, rhs_open, &binders, false)? != rhs {
            return Self::unsupported("opening changed the direct recursor rule");
        }
        let (prefix, fields) = binders.split_at(count + 1);
        let all = self.concat_with(Some(tc), prefix, fields)?;
        let major = self.apps(tc, entry, fields)?;
        let proof = self.recursor_computation(
            tc,
            Computation {
                head,
                prefix,
                indices: &[],
                major,
                binders: &binders,
                rhs,
            },
        )?;
        let direct = vec![
            ("rec", head as u64),
            ("entry", entry as u64),
            ("rhs", rhs as u64),
            ("rhs_open", rhs_open as u64),
            ("prefix", self.expression_array(prefix)),
            ("fields", self.expression_array(fields)),
            ("indices", 0),
            ("binders", all),
            ("major", major as u64),
            ("count", count as u64),
            ("nfields", nfields as u64),
        ];
        Ok((direct, proof))
    }

    fn record_field(
        &mut self,
        tc: &mut TypeChecker<'_>,
        inductive: N,
        ctor: N,
        self_ty: E,
        field: E,
        universe: L,
    ) -> R<u64> {
        if tc.env.store.has_loose_bvars(field)
            || tc.env.store.has_fvar(field)
            || self.occurs(tc, field, &[self_ty])?
        {
            return Self::unsupported(
                "nonrecursive constructor field must be closed and block-free",
            );
        }
        if self.strip_annotations(tc, field)? != field {
            return Self::unsupported("annotated constructor field requires a family telescope");
        }
        let block = self.expression_array(&[self_ty]);
        let (inferred, check) = self.infer(tc, field, false)?;
        let (sort, red) = self.reduce(tc, inferred, true)?;
        let ExprNode::Sort(level) = tc.env.store.node(sort) else {
            return Self::unsupported("constructor field is not a type");
        };
        let mut premises = vec![(0, check)];
        self.optional_red(inferred, sort, red, 1, &mut premises)?;
        premises.push((2, self.level_leq(tc, level, universe)?));
        self.push(
            tc,
            "ctor-field",
            &[
                ("c", inductive as u64),
                ("k", ctor as u64),
                ("A", field as u64),
                ("self", self_ty as u64),
                ("block", block),
                ("S", inferred as u64),
                ("sort_a", sort as u64),
                ("l_a", level as u64),
                ("l_i", universe as u64),
            ],
            &premises,
            true,
        )
    }

    fn record_lam_prefix(&mut self, tc: &TypeChecker<'_>, mut t: E, mut e: E, n: u64) -> R<E> {
        let mut frames = Vec::new();
        for n in (1..=n).rev() {
            let (ExprNode::Pi(td, tb), ExprNode::Lam(ed, eb)) =
                (tc.env.store.node(t), tc.env.store.node(e))
            else {
                return Self::unsupported("recursor rule lambda prefix");
            };
            if td != ed {
                return Self::unsupported("recursor rule binder domain");
            }
            frames.push((t, e, tb, eb, n));
            t = tb;
            e = eb;
        }
        self.provide_structural(tc, "lam-prefix-nil", &[("t", t as u64), ("e", e as u64)])?;
        for (t, lam, tb, eb, n) in frames.into_iter().rev() {
            self.provide_structural(
                tc,
                "lam-prefix-step",
                &[
                    ("t", t as u64),
                    ("e", lam as u64),
                    ("t_body", tb as u64),
                    ("e_body", eb as u64),
                    ("n", n),
                    ("tail", e as u64),
                ],
            )?;
        }
        Ok(e)
    }

    fn record_bvar_app(&mut self, tc: &TypeChecker<'_>, mut e: E, head: E, n: u64) -> R<()> {
        for i in 0..n {
            let ExprNode::App(f, a) = tc.env.store.node(e) else {
                return Self::unsupported("recursor recursive call spine");
            };
            if !matches!(tc.env.store.node(a), ExprNode::BVar(j) if u64::from(j) == i) {
                return Self::unsupported("recursor recursive call argument");
            }
            self.provide_structural(
                tc,
                "bvar-app-snoc",
                &[
                    ("e", e as u64),
                    ("f", f as u64),
                    ("head", head as u64),
                    ("index", i),
                    ("n", n - i),
                ],
            )?;
            e = f;
        }
        if e != head {
            return Self::unsupported("recursor recursive call head");
        }
        self.provide_structural(tc, "bvar-app-nil", &[("head", head as u64), ("index", n)])
    }
}

pub(super) struct OpenedTelescope {
    pub locals: Vec<E>,
    pub domains: Vec<E>,
    pub result: E,
    pub rank: u64,
}

pub(super) struct OpenTelescope<'a> {
    pub block: &'a [E],
    pub shared: &'a [E],
    pub raw: bool,
    pub index_start: Option<usize>,
}

impl Recording {
    /// Open a Pi prefix outside any block. A leading run of Some entries reuses
    /// registered locals as shared parameters. None entries introduce a fresh
    /// local of the binder domain.
    pub fn open_pi_telescope(
        &mut self,
        tc: &mut TypeChecker<'_>,
        ty: E,
        binders: &[Option<E>],
    ) -> R<(Vec<E>, E, u64)> {
        let shared: Vec<E> = binders.iter().map_while(|&binder| binder).collect();
        let mode = OpenTelescope {
            block: &[],
            shared: &shared,
            raw: false,
            index_start: None,
        };
        let opened = self.open_telescope(tc, ty, binders, mode)?;
        Ok((opened.locals, opened.result, opened.rank))
    }

    pub(super) fn open_telescope(
        &mut self,
        tc: &mut TypeChecker<'_>,
        ty: E,
        binders: &[Option<E>],
        mode: OpenTelescope<'_>,
    ) -> R<OpenedTelescope> {
        self.atomic(|r| {
            Self::operation_scope(tc, &[ty], &[], Some(&r.scope))?;
            if tc.env.store.lbr(ty) != 0 {
                return Self::unsupported("telescope input has loose bound variables");
            }
            let mut locals = Vec::with_capacity(binders.len());
            let mut domains = Vec::new();
            let mut domain_array = 0;
            let mut prefix = 0;
            let mut bound = r.fvb(tc, ty)?;
            let mut cursor = ty;
            let raw = mode.raw;
            let index_start = mode.index_start.map_or(0, |i| i as u64 + 1);
            let block = r.expression_array(mode.block);
            let params = r.expression_array(mode.shared);
            let base = [
                ("t", ty as u64),
                ("xs", 0),
                ("block", block),
                ("domains", 0),
                ("params", params),
                ("raw", u64::from(raw)),
                ("index_start", index_start),
            ];
            let mut rank = r.push(tc, "open-tele-nil", &base, &[], true)?;
            for (index, &binder) in binders.iter().enumerate() {
                let (pi, red) = if raw {
                    (cursor, None)
                } else {
                    r.reduce(tc, cursor, true)?
                };
                let ExprNode::Pi(domain, body) = tc.env.store.node(pi) else {
                    return Self::unsupported("telescope cursor must reduce to a Pi");
                };
                let minimum = bound.max(r.fvb(tc, pi)?);
                let mut premises = vec![(0, rank)];
                r.optional_red(cursor, pi, red, 1, &mut premises)?;
                let stripped = r.strip_annotations(tc, domain)?;
                let (local, depth, carried) = if let Some(local) = binder {
                    let info = *r.free_variables.get(&local).ok_or_else(|| {
                        KernelError::operational("unregistered telescope local".into())
                    })?;
                    if info.level < minimum {
                        return Self::unsupported("telescope local is not fresh");
                    }
                    r.fvb(tc, local)?;
                    r.optional_eq(tc, domain, info.ty, 2, &mut premises)?;
                    (local, info.level, info.ty)
                } else {
                    r.optional_eq(tc, domain, stripped, 2, &mut premises)?;
                    (r.fresh(tc, stripped, minimum)?, minimum, stripped)
                };
                let args = r.expression_array(&[local]);
                let result = r.instantiate(tc, body, &[local], 0)?;
                let xs = r.expression_snoc(prefix, local);
                let index_domain = mode.index_start.is_some_and(|start| index >= start);
                let (x_type, x_sort) =
                    r.telescope_domain_sort(tc, carried, domain != carried, 3, &mut premises)?;
                let (a_type, a_sort) =
                    r.telescope_domain_sort(tc, domain, index_domain, 5, &mut premises)?;
                let mut fields = vec![
                    ("t", ty as u64),
                    ("p", prefix),
                    ("xs", xs),
                    ("cursor", cursor as u64),
                    ("pi", pi as u64),
                    ("A", domain as u64),
                    ("X", carried as u64),
                    ("body", body as u64),
                    ("x", local as u64),
                    ("d", depth),
                    ("nil", 0),
                    ("args", args),
                    ("result", result as u64),
                    ("index_start", index_start),
                    ("index_domain", u64::from(index_domain)),
                    ("X_type", x_type as u64),
                    ("X_sort", x_sort as u64),
                    ("A_type", a_type as u64),
                    ("A_sort", a_sort as u64),
                ];
                {
                    let shared = if let Some(&x) = mode.shared.get(index) {
                        if x != local {
                            return Self::unsupported(
                                "telescope does not use the shared parameter",
                            );
                        }
                        r.get_expr(tc, params, index, local)?;
                        if r.occurs(tc, domain, mode.block)? {
                            return Self::unsupported("shared parameter domain mentions the block");
                        }
                        true
                    } else {
                        if carried != stripped {
                            return Self::unsupported(
                                "fresh telescope local has a different domain",
                            );
                        }
                        false
                    };
                    let previous_domains = domain_array;
                    domain_array = r.expression_snoc(domain_array, domain);
                    domains.push(domain);
                    fields.extend([
                        ("block", block),
                        ("domains", domain_array),
                        ("previous_domains", previous_domains),
                        ("stripped", stripped as u64),
                        ("params", params),
                        ("raw", u64::from(raw)),
                        ("shared", u64::from(shared)),
                    ]);
                }
                rank = r.push(tc, "open-tele-snoc", &fields, &premises, true)?;
                locals.push(local);
                prefix = xs;
                cursor = result;
                bound = depth + 1;
            }
            Ok(OpenedTelescope {
                locals,
                domains,
                result: cursor,
                rank,
            })
        })
    }

    fn telescope_domain_sort(
        &mut self,
        tc: &mut TypeChecker<'_>,
        term: E,
        active: bool,
        offset: usize,
        premises: &mut Vec<(usize, u64)>,
    ) -> R<(E, E)> {
        if !active {
            return Ok((term, term));
        }
        let (ty, check) = self.infer(tc, term, false)?;
        let (sort, red) = self.reduce(tc, ty, true)?;
        if !matches!(tc.env.store.node(sort), ExprNode::Sort(_)) {
            return Self::unsupported("telescope domain does not infer a sort");
        }
        premises.push((offset, check));
        self.optional_red(ty, sort, red, offset + 1, premises)?;
        Ok((ty, sort))
    }
}

impl Recording {
    /// Check the syntactic conclusion of an opened inductive telescope. Returns
    /// the target member's position. The caller supplies the group's shared
    /// parameters, universe instance and the target's index count.
    pub fn inductive_application(
        &mut self,
        tc: &TypeChecker<'_>,
        e: E,
        members: &[E],
        universes: &[L],
        params: &[E],
        indices: usize,
    ) -> R<usize> {
        self.atomic(|r| {
            Self::operation_scope(tc, &[e], universes, Some(&r.scope))?;
            r.fvb(tc, e)?;
            let store = &tc.env.store;
            let head = store.app_fn(e);
            let ExprNode::Const(name, levels) = store.node(head) else {
                return Self::unsupported("inductive application requires a constant head");
            };
            let i = member_position(tc, members, name)?;
            let args = store.app_args(e);
            if (store.llist(levels) != universes
                || !args.starts_with(params)
                || args.len().checked_sub(params.len()) != Some(indices))
                && !crate::lenient::skip(crate::lenient::Check::ForgeApplication)
            {
                return Self::unsupported(
                    "inductive parameters, universes or index count do not match",
                );
            }
            let block = r.expression_array(members);
            let parameter_array = r.expression_array(params);
            r.get_expr(tc, block, i, members[i])?;
            let (spine_head, whole) = r.record_spine(tc, e)?;
            debug_assert_eq!(spine_head, head);
            r.provide_structural(
                tc,
                "ind-args-base",
                &[("params", parameter_array), ("block", block)],
            )?;
            let mut prefix = parameter_array;
            for &index in args.get(params.len()..).unwrap_or_default() {
                if r.occurs(tc, index, members)?
                    && !crate::lenient::skip(crate::lenient::Check::ForgeIndexOccurrence)
                {
                    return Self::unsupported("block occurrence in an inductive index");
                }
                let xs = r.expression_snoc(prefix, index);
                r.provide_structural(
                    tc,
                    "ind-args-snoc",
                    &[
                        ("args", xs),
                        ("p", prefix),
                        ("x", index as u64),
                        ("params", parameter_array),
                        ("block", block),
                    ],
                )?;
                prefix = xs;
            }
            debug_assert!(
                prefix == whole || crate::lenient::skip(crate::lenient::Check::ForgeApplication)
            );
            let levels = r.level_array(universes);
            r.provide_structural(
                tc,
                "ind-app",
                &[
                    ("e", e as u64),
                    ("head", head as u64),
                    ("args", whole),
                    ("params", parameter_array),
                    ("block", block),
                    ("c", name as u64),
                    ("i", i as u64),
                    ("member", members[i] as u64),
                    ("levels", levels),
                    ("nidx", indices as u64),
                ],
            )?;
            Ok(i)
        })
    }

    pub(super) fn record_spine(&mut self, tc: &TypeChecker<'_>, mut e: E) -> R<(E, u64)> {
        let mut frames = Vec::new();
        while let ExprNode::App(func, arg) = tc.env.store.node(e) {
            frames.push((e, func, arg));
            e = func;
        }
        self.structural_once(Some(tc), "spine-head", &[("e", e as u64), ("as", 0)])?;
        let mut prefix = 0;
        for (application, func, arg) in frames.into_iter().rev() {
            let args = self.expression_snoc(prefix, arg);
            self.structural_once(
                Some(tc),
                "spine-app",
                &[
                    ("e", application as u64),
                    ("f", func as u64),
                    ("a", arg as u64),
                    ("h", e as u64),
                    ("as", prefix),
                    ("as_prime", args),
                ],
            )?;
            prefix = args;
        }
        Ok((e, prefix))
    }
}

fn member_position(tc: &TypeChecker<'_>, members: &[E], name: N) -> R<usize> {
    members
        .iter()
        .position(|&member| matches!(tc.env.store.node(member), ExprNode::Const(n, _) if n == name))
        .ok_or_else(|| KernelError::not_applicable("application head is outside the block"))
}
