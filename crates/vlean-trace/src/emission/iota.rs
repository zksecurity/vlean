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
            ..
        } = info.kind
        else {
            return Self::unsupported("head is not a recursor");
        };
        let prefix_count = num_params as usize + num_motives as usize + num_minors as usize;
        let major_pos = prefix_count + num_indices as usize;
        let args = tc.env.store.app_args(e);
        let Some(&major) = args.get(major_pos) else {
            return Self::unsupported("recursor is missing its major premise");
        };
        let (reduced, red) = self.reduce(tc, major, true)?;
        let ctor_head = tc.env.store.app_fn(reduced);
        let ExprNode::Const(ctor, _) = tc.env.store.node(ctor_head) else {
            return Self::unsupported("major premise has no constructor head");
        };
        let Some((index, rule)) = rules.iter().enumerate().find(|(_, r)| r.ctor == ctor) else {
            return Self::unsupported("major premise has no computation rule");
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
        let mut premises = vec![(0, self.constant_fact_rank(&info)?)];
        self.optional_red(major, reduced, red, 1, &mut premises)?;

        let levels = self.level_array(&levels);
        let prefix = self.expression_array(prefix);
        let indices = self.expression_array(indices);
        let tail = self.expression_array(tail);
        let ctor_prefix = self.expression_array(ctor_prefix);
        let fields = self.expression_array(fields);
        let rank = self.push(
            "red-iota",
            &[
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
            ],
            &premises,
            true,
        )?;
        self.rules.last_mut().expect("iota reduction").source_scope = Some(info.lparams);
        Ok((out, rank))
    }
}
