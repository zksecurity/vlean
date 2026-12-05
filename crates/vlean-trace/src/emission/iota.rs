use super::*;
use crate::env::ConstKind;

impl Recording {
    pub(super) fn record_iota(
        &mut self,
        tc: &mut TypeChecker<'_>,
        e: E,
        major_mode: Reduction,
    ) -> R<(E, u64)> {
        let head = tc.env.store.app_fn(e);
        let ExprNode::Const(rec, levels) = tc.env.store.node(head) else {
            return Self::unsupported("no recursor head");
        };
        let Some(info) = tc.env.get(rec).cloned() else {
            return Self::unsupported("unknown recursor");
        };
        if let ConstKind::Quot(kind) = info.kind {
            return self.record_quotient(tc, e, &info, kind);
        }
        let ConstKind::Rec {
            num_params,
            num_motives,
            num_minors,
            num_indices,
            ref rules,
            k,
            all: _,
        } = info.kind
        else {
            return Self::unsupported("head is not a recursor");
        };
        self.require_public_slot(rec)?;
        let prefix_count = num_params as usize + num_motives as usize + num_minors as usize;
        let major_pos = prefix_count + num_indices as usize;
        let args = tc.env.store.app_args(e);
        let Some(&major) = args.get(major_pos) else {
            return Self::unsupported("recursor is missing its major premise");
        };
        let candidate = if k {
            tc.to_cnstr_when_k(&info, num_params, major)?
        } else {
            major
        };
        let replace = candidate != major;
        let mut stuck = Refusal::Other;
        let (eta_target, red) = if replace {
            // red-iota-k splits the recorded family arguments at num_params.
            // Native inference can use convertible parameters with different
            // expression ids. Use the parameters of the certified family.
            let (ty, _) = self.infer(tc, major, true)?;
            let (family, _) = self.reduce(tc, ty, true)?;
            let ctor = tc
                .mk_nullary_cnstr(family, num_params)
                .ok_or_else(|| KernelError::not_applicable("K major type has no constructor"))?;
            (ctor, None)
        } else {
            self.reduce_mode(tc, major, major_mode, &mut stuck)?
        };
        let (eta_target, red) = if matches!(tc.env.store.node(eta_target), ExprNode::NatLit(_)) {
            let (ctor, step) = self.expand_nat_literal(tc, eta_target)?;
            (ctor, self.compose(tc, major, eta_target, ctor, red, step)?)
        } else {
            (eta_target, red)
        };
        let string = if matches!(tc.env.store.node(eta_target), ExprNode::StrLit(_)) {
            Some(self.string_major(tc, eta_target, major_mode)?)
        } else {
            None
        };
        let reduced = if let Some(s) = &string {
            s.ctor
        } else if replace {
            eta_target
        } else {
            tc.recursor_eta_major(&info, eta_target)?
        };
        let (reduced, eta_rank) = if string.is_none() && reduced != eta_target {
            let (expanded, rank) = self.record_eta_major(tc, eta_target, reduced)?;
            (expanded, Some(rank))
        } else {
            (reduced, None)
        };
        let ctor_head = tc.env.store.app_fn(reduced);
        let ExprNode::Const(ctor, _) = tc.env.store.node(ctor_head) else {
            return Self::unsupported("major premise has no constructor head")
                .map_err(|e| e.with_refusal(stuck));
        };
        self.require_public_slot(ctor)?;
        let Some((index, rule)) = rules.iter().enumerate().find(|(_, r)| r.ctor == ctor) else {
            return Self::unsupported("major premise has no computation rule")
                .map_err(|e| e.with_refusal(stuck));
        };
        self.require_private_free(tc, rule.rhs)?;
        let major_args = tc.env.store.app_args(reduced);
        let Some(field_start) = major_args.len().checked_sub(rule.nfields as usize) else {
            return Self::unsupported("constructor is missing fields");
        };
        let levels = tc.env.store.llist(levels).to_vec();
        let rhs = self.instantiate_lparams_simplifying(tc, rule.rhs, &info.lparams, &levels)?;
        let prefix = &args[..prefix_count];
        let indices = &args[prefix_count..major_pos];
        let tail = &args[major_pos + 1..];
        let (ctor_prefix, fields) = major_args.split_at(field_start);
        let (_, args_id) = self.record_spine(tc, e)?;
        let (_, ctor_args_id) = self.record_spine(tc, reduced)?;
        let before = self.concat_with(Some(tc), prefix, indices)?;
        let through = self.expression_snoc(before, major);
        self.concat_with(Some(tc), &args[..major_pos + 1], tail)?;
        self.concat_with(Some(tc), ctor_prefix, fields)?;
        let prefix_app = self.apps(tc, rhs, prefix)?;
        let field_app = self.apps(tc, prefix_app, fields)?;
        let out = self.apps(tc, field_app, tail)?;
        let fact_rank = self.constant_fact_rank(&info)?;
        let mut premises = vec![(0, fact_rank)];

        let levels = self.level_array(&levels);
        let prefix = self.expression_array(prefix);
        let indices = self.expression_array(indices);
        let tail = self.expression_array(tail);
        let ctor_prefix = self.expression_array(ctor_prefix);
        let fields = self.expression_array(fields);
        let mut row = vec![
            ("e", e as u64),
            ("e_prime", out as u64),
            ("head", head as u64),
            ("major", major as u64),
            ("major_reduced", reduced as u64),
            ("ctor_head", ctor_head as u64),
            ("rhs", rule.rhs as u64),
            ("rhs_shifted", rhs as u64),
            ("prefix_app", prefix_app as u64),
            ("field_app", field_app as u64),
            ("args", args_id),
            ("prefix", prefix),
            ("indices", indices),
            ("before_major", before),
            ("through_major", through),
            ("tail", tail),
            ("ctor_args", ctor_args_id),
            ("ctor_prefix", ctor_prefix),
            ("fields", fields),
            ("r", rec as u64),
            ("k", ctor as u64),
            ("us", levels),
            ("j", index as u64),
        ];
        let name = if k {
            premises.push((1, fact_rank));
            self.record_iota_k(
                tc,
                major,
                reduced,
                num_params as usize,
                &mut premises,
                &mut row,
            )?;
            "red-iota-k"
        } else if let Some(s) = string {
            self.optional_red(major, s.literal, red, 1, &mut premises)?;
            premises.push((2, s.expansion_rank));
            self.optional_red(s.expanded, s.ctor, s.reduction, 3, &mut premises)?;
            row.extend([("s", s.literal as u64), ("expanded", s.expanded as u64)]);
            "red-iota-string"
        } else if let Some(rank) = eta_rank {
            self.optional_red(major, eta_target, red, 1, &mut premises)?;
            premises.push((2, rank));
            // Structure eta expands the major's `whnf`, which is not a constructor application.
            let (stuck, neutral) = self.stuck(tc, eta_target)?;
            if neutral != 1 {
                return Self::unsupported("structure eta on a constructor application");
            }
            premises.push((3, stuck));
            row.push(("eta_target", eta_target as u64));
            "red-iota-eta"
        } else {
            self.optional_red(major, reduced, red, 1, &mut premises)?;
            // The kernel evaluates a successor major unless it expands a literal.
            if Some(ctor) == tc.env.prims.nat_succ
                && !matches!(tc.env.store.node(major), ExprNode::NatLit(_))
            {
                let (safe, rank) = self.nat_safe(tc, reduced)?;
                premises.push((2, rank));
                row.push(("major_safe", safe as u64));
                "red-iota-succ"
            } else {
                "red-iota"
            }
        };
        let first = match name {
            "red-iota" => 2,
            "red-iota-succ" => 3,
            "red-iota-k" => 5,
            _ => 4,
        };
        let constructor = tc.env.get(ctor).unwrap().clone();
        let ConstKind::Ctor {
            induct,
            cidx,
            num_params: ctor_params,
            num_fields,
        } = constructor.kind
        else {
            return Self::unsupported("expected iota constructor metadata");
        };
        if field_start != ctor_params as usize || rule.nfields != num_fields {
            return Self::unsupported("iota constructor arities differ");
        }
        premises.extend([
            (first, self.constant_fact_rank(&constructor)?),
            (first + 1, fact_rank),
        ]);
        let saved = std::mem::replace(&mut self.scope, info.lparams.clone());
        let tail = self.binder_tail(tc, info.ty, major_pos + 1, true);
        self.scope = saved;
        row.push(("rec_tail", tail?.into()));
        if k {
            let (ty, _) = self.infer(tc, major, true)?;
            if !self.record_projection_sort(
                tc,
                ty,
                ["major_sort_ty", "major_sort", "major_level"],
                first + 2,
                &mut row,
                &mut premises,
            )? {
                return Self::unsupported("K major type must inhabit Prop");
            }
        } else {
            row.extend([("family_slot", induct.into()), ("ordinal", cidx.into())]);
            let family = tc
                .env
                .get(induct)
                .cloned()
                .ok_or_else(|| KernelError::not_applicable("missing iota family"))?;
            #[cfg(feature = "certificate-test-support")]
            let prefer_certificate = self.prefer_literal_iota_certificates
                && matches!(name, "red-iota-succ" | "red-iota-string");
            #[cfg(not(feature = "certificate-test-support"))]
            let prefer_certificate = false;
            let former = if prefer_certificate {
                None
            } else {
                let saved = std::mem::replace(&mut self.scope, family.lparams.clone());
                let former = self.alternative(|r| r.positive_former(tc, &family));
                self.scope = saved;
                former?
            };
            row.push(("certificate", u64::from(former.is_none())));
            let rank = match former {
                Some(q) => q,
                None => self.iota_certificate(
                    tc,
                    super::constructor::ConstructorApplication {
                        recursor: &info,
                        constructor: &constructor,
                        family: induct,
                        head,
                        constructor_head: ctor_head,
                        before_major: &args[..major_pos],
                        indices: &args[prefix_count..major_pos],
                        constructor_args: &major_args,
                        parameter_count: field_start,
                    },
                )?,
            };
            premises.push((first + 2, rank));
        }
        let rank = self.push_in_scope(
            name,
            &row,
            &premises,
            true,
            0,
            (Some(tc), Some(&info.lparams)),
        )?;
        Ok((out, rank))
    }

    fn positive_former(&mut self, tc: &TypeChecker<'_>, family: &crate::env::ConstInfo) -> R<u64> {
        let mut tail = family.ty;
        let mut depth = 0;
        while let ExprNode::Pi(_, body) = tc.env.store.node(tail) {
            depth += 1;
            tail = body;
        }
        let ExprNode::Sort(l) = tc.env.store.node(tail) else {
            return Self::unsupported("family type has no syntactic result sort");
        };
        if !self.sign(tc, l, true)? {
            return Self::unsupported("family result universe is not positive at every assignment");
        }
        self.binder_tail(tc, family.ty, depth, true)?;
        self.push(
            tc,
            "former-positive",
            &[
                ("c", family.name.into()),
                ("depth", depth as u64),
                ("tail", tail.into()),
                ("l", l.into()),
            ],
            &[(0, self.constant_fact_rank(family)?)],
            true,
        )
    }

    fn record_quotient(
        &mut self,
        tc: &mut TypeChecker<'_>,
        e: E,
        info: &crate::env::ConstInfo,
        kind: crate::env::QuotKind,
    ) -> R<(E, u64)> {
        use crate::env::QuotKind;
        let (name, position) = match kind {
            QuotKind::Lift => ("red-quot-lift", 5),
            QuotKind::Ind => ("red-quot-ind", 4),
            _ => return Self::unsupported("quotient head is not an eliminator"),
        };
        let args = tc.env.store.app_args(e);
        let Some(&major) = args.get(position) else {
            return Self::unsupported("quotient eliminator missing its major");
        };
        // A stuck quotient application has no rule. Check its kernel
        // weak-head form before spending the row budget on a derivation.
        let native = tc.whnf(major)?;
        let head = tc.env.store.app_fn(native);
        if !matches!(tc.env.store.node(head),ExprNode::Const(k,_) if Some(k)==tc.env.prims.quot_mk)
            || tc.env.store.app_num_args(native) != 3
        {
            return Self::unsupported("quotient major does not expose Quot.mk");
        }
        let (mk, red) = self.reduce(tc, major, true)?;
        let ctor = tc.env.store.app_fn(mk);
        let ExprNode::Const(k, mk_levels) = tc.env.store.node(ctor) else {
            return Self::unsupported("quotient major is not a constructor");
        };
        let elements = tc.env.store.app_args(mk);
        if Some(k) != tc.env.prims.quot_mk || elements.len() != 3 {
            return Self::unsupported("quotient major must be a saturated Quot.mk");
        }
        let kr = self.constant_fact_rank(
            tc.env
                .get(k)
                .ok_or_else(|| KernelError::operational("Quot.mk missing".into()))?,
        )?;
        let mut ps = vec![(0, self.constant_fact_rank(info)?), (1, kr)];
        self.optional_red(major, mk, red, 2, &mut ps)?;
        let (head, all) = self.record_spine(tc, e)?;
        let (_, ctor_args) = self.record_spine(tc, mk)?;
        let prefix = self.expression_array(&args[..position]);
        for i in 0..2 {
            self.get_expr(tc, prefix, i, args[i])?;
            self.get_expr(tc, ctor_args, i, elements[i])?;
            // `Red` facts carry no mode: the comparison must hold in eager mode as well.
            if args[i] != elements[i] {
                ps.push((3 + i, self.strict_defeq(tc, args[i], elements[i])?));
            }
        }
        let ExprNode::Const(_, us) = tc.env.store.node(head) else {
            unreachable!()
        };
        let Some(&u) = tc.env.store.llist(us).first() else {
            return Self::unsupported("quotient eliminator lacks carrier universe");
        };
        let levels = tc.env.store.llist(mk_levels).to_vec();
        let first = self.level_array(&[u]);
        let vs = self.level_array(&levels);
        if first != vs {
            ps.push((5, self.level_eq_array(tc, &[u], &levels)?));
        }
        let through = self.expression_snoc(prefix, major);
        let rest = &args[position + 1..];
        self.concat_with(Some(tc), &args[..=position], rest)?;
        let tail = self.expression_array(rest);
        let f = args[3];
        let x = elements[2];
        self.get_expr(tc, prefix, 3, f)?;
        self.get_expr(tc, ctor_args, 2, x)?;
        let fx = tc.env.store.app(f, x);
        let out = self.apps(tc, fx, rest)?;
        let mut row = vec![
            ("c", info.name as u64),
            ("k", k as u64),
            ("e", e as u64),
            ("e_prime", out as u64),
            ("head", head as u64),
            ("ctor_head", ctor as u64),
            ("major", major as u64),
            ("mk", mk as u64),
            ("first", first),
            ("vs", vs),
            ("alpha", args[0] as u64),
            ("ctor_alpha", elements[0] as u64),
            ("relation", args[1] as u64),
            ("ctor_relation", elements[1] as u64),
            ("function", f as u64),
            ("x", x as u64),
            ("fx", fx as u64),
            ("args", all),
            ("prefix", prefix),
            ("through", through),
            ("tail", tail),
            ("ctor_args", ctor_args),
        ];
        if kind == QuotKind::Lift {
            let positive = self.sign(tc, u, true)?;
            let ty = if positive {
                args[0]
            } else {
                let (ty, rank) = self.infer(tc, x, false)?;
                ps.push((6, rank));
                self.compare_types(tc, ty, args[0], 7, &mut ps)?;
                ty
            };
            row.extend([("check_rep", u64::from(!positive)), ("rep_type", ty.into())]);
        }
        let rank = self.push(tc, name, &row, &ps, true)?;
        Ok((out, rank))
    }

    fn record_iota_k(
        &mut self,
        tc: &mut TypeChecker<'_>,
        major: E,
        replacement: E,
        params: usize,
        premises: &mut Vec<(usize, u64)>,
        row: &mut Vec<(&'static str, u64)>,
    ) -> R<()> {
        let (ty, infer) = self.infer(tc, major, true)?;
        let (family, red) = self.reduce(tc, ty, true)?;
        let (head, args) = self.record_spine(tc, family)?;
        let ExprNode::Const(slot, _) = tc.env.store.node(head) else {
            return Self::unsupported("K major type has no inductive head");
        };
        let all = tc.env.store.app_args(family);
        let Some((parameters, indices)) = all.split_at_checked(params) else {
            return Self::unsupported("K major type is missing parameters");
        };
        self.concat_with(Some(tc), parameters, indices)?;
        let indices = self.expression_array(indices);
        premises.push((2, infer));
        self.optional_red(ty, family, red, 3, premises)?;
        if major != replacement {
            premises.push((4, self.strict_defeq(tc, major, replacement)?));
        }
        row.extend([
            ("major_type", ty as u64),
            ("family", family as u64),
            ("family_head", head as u64),
            ("family_slot", slot as u64),
            ("family_args", args),
            ("family_indices", indices),
        ]);
        Ok(())
    }
}
