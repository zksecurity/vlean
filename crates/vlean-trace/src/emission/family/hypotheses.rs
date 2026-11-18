use super::*;

#[derive(Clone, Copy)]
pub(super) struct Target {
    pub name: N,
    pub ind_const: E,
    pub motive: E,
    pub nidx: usize,
}

pub(super) struct HypothesisContext<'a> {
    pub members: &'a [E],
    pub params: &'a [E],
    pub universes: &'a [L],
    pub targets: &'a [Target],
    pub min_depth: u64,
}

pub(super) struct HypothesisRow<'a> {
    pub key: &'a [(&'static str, u64)],
    pub targets: &'a [Target],
    pub rec_apps: &'a [E],
    pub min_depth: u64,
}

pub(super) struct Hypothesis {
    pub local: E,
    domain: E,
    target: usize,
    terminal: E,
    args: Vec<E>,
    indices: Vec<E>,
    full_indices: u64,
    erase_sort: E,
    erased: E,
    argument: E,
    motive_at_ix: E,
    body: E,
    ty: E,
}

impl Recording {
    pub(super) fn build_hypotheses(
        &mut self,
        tc: &mut TypeChecker<'_>,
        ctx: &HypothesisContext<'_>,
        fields: &[E],
        serial: &mut u64,
    ) -> R<Vec<Option<Hypothesis>>> {
        let mut hypotheses = Vec::with_capacity(fields.len());
        let erase_sort = tc.env.store.sort(ZERO);
        for &x in fields {
            let domain = self.free_variables[&x].ty;
            if !self.occurs(tc, domain, ctx.members)? {
                hypotheses.push(None);
                continue;
            }
            let mut terminal = domain;
            let mut args = Vec::new();
            while let ExprNode::Pi(ty, body) = tc.env.store.node(terminal) {
                let x = self.fresh(tc, ty, *serial)?;
                *serial += 1;
                args.push(x);
                terminal = tc.env.store.instantiate1(body, x);
            }
            let head = tc.env.store.app_fn(terminal);
            let ExprNode::Const(name, _) = tc.env.store.node(head) else {
                return Self::unsupported("recursive field must return an inductive type");
            };
            let Some(target) = ctx.targets.iter().position(|t| t.name == name) else {
                return Self::unsupported("recursive field targets a different block");
            };
            let target_type = ctx.targets[target];
            self.inductive_application(
                tc,
                terminal,
                ctx.members,
                ctx.universes,
                ctx.params,
                target_type.nidx,
            )?;
            self.ordered_locals(&args, ctx.min_depth)?;
            let erased = self.close_telescope(tc, erase_sort, &args, true)?;
            if self.occurs(tc, erased, ctx.members)? {
                return Self::unsupported("recursive field has a nonpositive argument domain");
            }
            if self.close_telescope(tc, terminal, &args, true)? != domain {
                return Self::unsupported("recursive field telescope does not match its domain");
            }
            let full_args = tc.env.store.app_args(terminal);
            let indices = full_args[ctx.params.len()..].to_vec();
            let full_indices = self.concat(ctx.params, &indices)?;
            if self.apps(tc, target_type.ind_const, &full_args)? != terminal {
                return Self::unsupported("recursive field has a different result family");
            }
            let argument = self.apps(tc, x, &args)?;
            let motive_at_ix = self.apps(tc, target_type.motive, &indices)?;
            let body = tc.env.store.app(motive_at_ix, argument);
            let ty = self.close_telescope(tc, body, &args, true)?;
            let local = self.fresh(tc, ty, *serial)?;
            *serial += 1;
            hypotheses.push(Some(Hypothesis {
                local,
                domain,
                target,
                terminal,
                args,
                indices,
                full_indices,
                erase_sort,
                erased,
                argument,
                motive_at_ix,
                body,
                ty,
            }));
        }
        Ok(hypotheses)
    }

    pub(super) fn record_hypotheses(
        &mut self,
        tc: &mut TypeChecker<'_>,
        ctx: &HypothesisRow<'_>,
        fields: &[E],
        hypotheses: &[Option<Hypothesis>],
    ) -> R<Vec<E>> {
        let mut context = ctx.key.to_vec();
        context.push(("min_depth", ctx.min_depth));
        let (mut field_array, mut hyps, mut call_array) = (0, 0, 0);
        let mut calls = Vec::new();
        let mut row = context.to_vec();
        row.extend([
            ("fields", field_array),
            ("hyps", hyps),
            ("calls", call_array),
        ]);
        self.structural("family-hyps-nil", &row)?;
        for (&x, hypothesis) in fields.iter().zip(hypotheses) {
            let previous_fields = field_array;
            field_array = self.expression_snoc(previous_fields, x);
            let mut row = context.to_vec();
            row.extend([
                ("x", x as u64),
                ("previous_fields", previous_fields),
                ("fields", field_array),
            ]);
            let form = if let Some(h) = hypothesis {
                let previous_hyps = hyps;
                let previous_calls = call_array;
                let rec_applied = ctx.rec_apps[h.target];
                let target = ctx.targets[h.target];
                let rec_at_ix = self.apps(tc, rec_applied, &h.indices)?;
                let call_body = tc.env.store.app(rec_at_ix, h.argument);
                let call = self.close_telescope(tc, call_body, &h.args, false)?;
                let args = self.expression_array(&h.args);
                let indices = self.expression_array(&h.indices);
                hyps = self.expression_snoc(hyps, h.local);
                call_array = self.expression_snoc(call_array, call);
                calls.push(call);
                row.extend([
                    ("target", h.target as u64),
                    ("ind_const", target.ind_const as u64),
                    ("motive", target.motive as u64),
                    ("rec_applied", rec_applied as u64),
                    ("nidx", target.nidx as u64),
                    ("previous_hyps", previous_hyps),
                    ("previous_calls", previous_calls),
                    ("h", h.local as u64),
                    ("hyp_ty", h.ty as u64),
                    ("recur_call", call as u64),
                    ("domain", h.domain as u64),
                    ("terminal", h.terminal as u64),
                    ("args", args),
                    ("erase_sort", h.erase_sort as u64),
                    ("erased", h.erased as u64),
                    ("recursive_indices", indices),
                    ("full_recursive_indices", h.full_indices),
                    ("argument", h.argument as u64),
                    ("motive_at_ix", h.motive_at_ix as u64),
                    ("hyp_body", h.body as u64),
                    ("rec_at_ix", rec_at_ix as u64),
                    ("call_body", call_body as u64),
                ]);
                "family-hyps-rec"
            } else {
                "family-hyps-plain"
            };
            row.extend([("hyps", hyps), ("calls", call_array)]);
            self.structural(form, &row)?;
        }
        Ok(calls)
    }
}
