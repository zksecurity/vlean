use super::*;
use crate::env::ConstKind;

impl Recording {
    pub(super) fn record_iota(&mut self, tc: &mut TypeChecker<'_>, e: E) -> R<(E, u64)> {
        let head = tc.env.store.app_fn(e);
        let ExprNode::Const(rec, levels) = tc.env.store.node(head) else {
            return Self::unsupported("no recursor head");
        };
        let Some(info) = tc.env.get(rec).cloned() else {
            return Self::unsupported("unknown recursor");
        };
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
            return Self::unsupported("head is not a recursor").map_err(|e| {
                e.with_refusal(
                    if matches!(
                        info.kind,
                        ConstKind::Quot(crate::env::QuotKind::Lift | crate::env::QuotKind::Ind)
                    ) {
                        Refusal::QuotientReduction
                    } else {
                        Refusal::Other
                    },
                )
            });
        };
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
            (candidate, None)
        } else {
            self.reduce_explained(tc, major, true, &mut stuck)?
        };
        let (eta_target, red) = if matches!(tc.env.store.node(eta_target), ExprNode::NatLit(_)) {
            let (ctor, step) = self.expand_nat_literal(tc, eta_target)?;
            (ctor, self.compose(major, eta_target, ctor, red, step)?)
        } else {
            (eta_target, red)
        };
        let reduced = if replace {
            eta_target
        } else {
            tc.recursor_eta_major(&info, eta_target)?
        };
        let ctor_head = tc.env.store.app_fn(reduced);
        let ExprNode::Const(ctor, _) = tc.env.store.node(ctor_head) else {
            return Self::unsupported("major premise has no constructor head").map_err(|e| {
                e.with_refusal(
                    if matches!(tc.env.store.node(reduced), ExprNode::StrLit(_)) {
                        Refusal::StringLiteralMajor
                    } else {
                        stuck
                    },
                )
            });
        };
        let Some((index, rule)) = rules.iter().enumerate().find(|(_, r)| r.ctor == ctor) else {
            return Self::unsupported("major premise has no computation rule")
                .map_err(|e| e.with_refusal(stuck));
        };
        let major_args = tc.env.store.app_args(reduced);
        let Some(field_start) = major_args.len().checked_sub(rule.nfields as usize) else {
            return Self::unsupported("constructor is missing fields");
        };
        let levels = tc.env.store.llist(levels).to_vec();
        let rhs = self.instantiate_lparams(tc, rule.rhs, &info.lparams, &levels)?;
        let prefix = &args[..prefix_count];
        let indices = &args[prefix_count..major_pos];
        let tail = &args[major_pos + 1..];
        let (ctor_prefix, fields) = major_args.split_at(field_start);
        let (_, args_id) = self.record_spine(tc, e)?;
        let (_, ctor_args_id) = self.record_spine(tc, reduced)?;
        let before = self.concat(prefix, indices)?;
        let through = self.expression_snoc(before, major);
        self.concat(&args[..major_pos + 1], tail)?;
        self.concat(ctor_prefix, fields)?;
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
        let name = if replace {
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
        } else if reduced != eta_target {
            self.optional_red(major, eta_target, red, 1, &mut premises)?;
            premises.push((2, self.record_eta_major(tc, eta_target, reduced)?));
            row.push(("eta_target", eta_target as u64));
            "red-iota-eta"
        } else {
            self.optional_red(major, reduced, red, 1, &mut premises)?;
            "red-iota"
        };
        let rank = self.push(name, &row, &premises, true)?;
        self.rules.last_mut().expect("iota reduction").source_scope = Some(info.lparams);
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
        self.concat(parameters, indices)?;
        let indices = self.expression_array(indices);
        premises.push((2, infer));
        self.optional_red(ty, family, red, 3, premises)?;
        self.optional_eq(tc, major, replacement, 4, premises)?;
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
