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

pub(super) enum Recursion {
    Plain,
    Erased(FieldView),
    Recursive(FieldView, Hypothesis),
}

impl Recursion {
    pub(super) fn local(&self) -> Option<E> {
        if let Self::Recursive(_, hypothesis) = self {
            Some(hypothesis.local)
        } else {
            None
        }
    }
}

pub(super) struct FieldView {
    fields: RowFields,
    premises: Vec<(usize, u64)>,
    args: Vec<E>,
    argument_domains: u64,
    terminal: E,
}

pub(super) struct Hypothesis {
    local: E,
    target: usize,
    indices: Vec<E>,
    full_indices: u64,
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
        domains: &[E],
        serial: &mut u64,
    ) -> R<Vec<Recursion>> {
        let mut hypotheses = Vec::with_capacity(fields.len());
        for (&x, &domain) in fields.iter().zip(domains) {
            let forge_plain = crate::lenient::skip(crate::lenient::Check::ForgePlainField);
            #[cfg(feature = "certificate-test-support")]
            let forge_plain = forge_plain
                && !(crate::certificate::test_support_forge_separation()
                    && matches!(tc.env.store.node(tc.env.store.app_fn(domain)), ExprNode::Const(name, _) if ctx.targets.iter().any(|t| t.name == name)));
            if !self.occurs(tc, domain, ctx.members)? || forge_plain {
                hypotheses.push(Recursion::Plain);
                continue;
            }
            self.uniform_occurrences(tc, domain, ctx.members, ctx.universes, ctx.params)?;
            let view = self.recursive_field_view(tc, domain, ctx, serial)?;
            let terminal = view.terminal;
            if !self.occurs(tc, terminal, ctx.members)? {
                hypotheses.push(Recursion::Erased(view));
                continue;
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
            let full_args = tc.env.store.app_args(terminal);
            let indices = full_args[ctx.params.len()..].to_vec();
            let full_indices = self.concat_with(Some(tc), ctx.params, &indices)?;
            if self.apps(tc, target_type.ind_const, &full_args)? != terminal {
                return Self::unsupported("recursive field has a different result family");
            }
            let argument = self.apps(tc, x, &view.args)?;
            let motive_at_ix = self.apps(tc, target_type.motive, &indices)?;
            let body = tc.env.store.app(motive_at_ix, argument);
            let ty = self.close_telescope(tc, body, &view.args, true)?;
            let local = self.fresh(tc, ty, *serial)?;
            *serial += 1;
            hypotheses.push(Recursion::Recursive(
                view,
                Hypothesis {
                    local,
                    target,
                    indices,
                    full_indices,
                    argument,
                    motive_at_ix,
                    body,
                    ty,
                },
            ));
        }
        Ok(hypotheses)
    }

    fn recursive_field_view(
        &mut self,
        tc: &mut TypeChecker<'_>,
        domain: E,
        ctx: &HypothesisContext<'_>,
        serial: &mut u64,
    ) -> R<FieldView> {
        let mut cursor = domain;
        let mut args = Vec::new();
        let (terminal, red) = loop {
            let (pi, red) = self.reduce(tc, cursor, true)?;
            let ExprNode::Pi(ty, body) = tc.env.store.node(pi) else {
                break (pi, red);
            };
            let stripped = self.strip_annotations(tc, ty)?;
            let x = self.fresh(tc, stripped, *serial)?;
            *serial += 1;
            args.push(x);
            cursor = tc.env.store.instantiate1(body, x);
        };
        let binders: Vec<_> = args.iter().copied().map(Some).collect();
        let telescope = self.open_telescope(
            tc,
            domain,
            &binders,
            OpenTelescope {
                block: ctx.members,
                shared: &[],
                raw: false,
                index_start: None,
            },
        )?;
        if telescope.result != cursor {
            return Self::unsupported("recursive field telescope does not match its domain");
        }
        let mut premises = vec![(1, telescope.rank)];
        self.optional_red(cursor, terminal, red, 2, &mut premises)?;
        self.ordered_locals(tc, &args, ctx.min_depth)?;
        if self.array_occurs(tc, &telescope.domains, ctx.members)?
            && !crate::lenient::skip(crate::lenient::Check::ForgeArgumentDomains)
        {
            return Self::unsupported("recursive field has a nonpositive argument domain");
        }
        let argument_domains = self.expression_array(&telescope.domains);
        let fields = vec![
            ("args", self.expression_array(&args)),
            ("argument_domains", argument_domains),
            ("cursor", cursor as u64),
            ("terminal", terminal as u64),
            ("nil", 0),
        ];
        Ok(FieldView {
            fields,
            premises,
            args,
            argument_domains,
            terminal,
        })
    }

    pub(in crate::emission) fn uniform_occurrences(
        &mut self,
        tc: &TypeChecker<'_>,
        e: E,
        members: &[E],
        universes: &[L],
        arguments: &[E],
    ) -> R<()> {
        let block = self.expression_array(members);
        let params = self.expression_array(arguments);
        let levels = self.level_array(universes);
        let key = self.key("uniform", &[], vec![e as u64, block, params, levels]);
        if self.memo.contains_key(&key) {
            return Ok(());
        }
        let mut row = vec![
            ("e", e as u64),
            ("block", block),
            ("params", params),
            ("levels", levels),
        ];
        let store = &tc.env.store;
        let head = store.app_fn(e);
        let form = if !self.occurs(tc, e, members)? {
            "uniform-plain"
        } else if matches!(store.node(head), ExprNode::Const(name, _) if members.iter().any(|&entry| matches!(store.node(entry), ExprNode::Const(target, _) if target == name)))
            && store.app_num_args(e) == arguments.len()
        {
            let i = self.inductive_application(tc, e, members, universes, arguments, 0)?;
            row.push(("i", i as u64));
            "uniform-target"
        } else if let ExprNode::Proj(_, _, x) = store.node(e) {
            self.uniform_occurrences(tc, x, members, universes, arguments)?;
            row.push(("x", x as u64));
            "uniform-proj"
        } else {
            let (form, a, b, v) = match store.node(e) {
                ExprNode::App(a, b) => ("uniform-app", a, b, None),
                ExprNode::Lam(a, b) => ("uniform-lam", a, b, None),
                ExprNode::Pi(a, b) => ("uniform-pi", a, b, None),
                ExprNode::Let(a, v, b) => ("uniform-let", a, b, Some(v)),
                _ => return Self::unsupported("nonuniform occurrence of the inductive block"),
            };
            self.uniform_occurrences(tc, a, members, universes, arguments)?;
            self.uniform_occurrences(tc, b, members, universes, arguments)?;
            row.extend([("a", a as u64), ("b", b as u64)]);
            if let Some(v) = v {
                self.uniform_occurrences(tc, v, members, universes, arguments)?;
                row.push(("v", v as u64));
            }
            form
        };
        self.provide_structural(tc, form, &row)?;
        self.memo_insert(key, 0);
        Ok(())
    }

    pub(super) fn record_hypotheses(
        &mut self,
        tc: &mut TypeChecker<'_>,
        ctx: &HypothesisRow<'_>,
        fields: &[E],
        domains: &[E],
        hypotheses: &[Recursion],
    ) -> R<(Vec<E>, u64, bool, u64)> {
        let mut context = ctx.key.to_vec();
        context.push(("min_depth", ctx.min_depth));
        let (mut field_array, mut hyps, mut call_array) = (0, 0, 0);
        let mut calls = Vec::new();
        let mut domain_array = 0;
        let mut recursive_fields = 0;
        let mut row = context.to_vec();
        row.extend([
            ("fields", field_array),
            ("domains", domain_array),
            ("hyps", hyps),
            ("calls", call_array),
            ("recursive_fields", recursive_fields),
        ]);
        let mut rank = self.push(tc, "family-hyps-nil", &row, &[], true)?;
        let mut recursive = false;
        for ((&x, &domain), hypothesis) in fields.iter().zip(domains).zip(hypotheses) {
            let previous_domains = domain_array;
            domain_array = self.expression_snoc(domain_array, domain);
            let previous_fields = field_array;
            field_array = self.expression_snoc(previous_fields, x);
            let mut row = context.to_vec();
            row.extend([
                ("x", x as u64),
                ("previous_fields", previous_fields),
                ("fields", field_array),
                ("prior_rec", u64::from(recursive)),
                ("domain", domain as u64),
                ("domains", domain_array),
                ("previous_domains", previous_domains),
            ]);
            let mut premises = vec![(0, rank)];
            let subject = match hypothesis {
                Recursion::Plain => domain,
                Recursion::Erased(view) | Recursion::Recursive(view, _) => {
                    self.record_locals_absent(tc, recursive_fields, view.argument_domains)?;
                    view.terminal
                }
            };
            let subject = self.expression_snoc(0, subject);
            self.record_locals_absent(tc, recursive_fields, subject)?;
            row.push(("subject", subject));
            let form = match hypothesis {
                Recursion::Plain => {
                    row.push(("nil", 0));
                    "family-hyps-plain"
                }
                Recursion::Erased(view) => {
                    row.extend(&view.fields);
                    premises.extend(&view.premises);
                    recursive = true;
                    "family-hyps-erased"
                }
                Recursion::Recursive(view, h) => {
                    row.extend(&view.fields);
                    premises.extend(&view.premises);
                    recursive = true;
                    let previous_hyps = hyps;
                    let previous_calls = call_array;
                    let previous_recursive_fields = recursive_fields;
                    recursive_fields = self.expression_snoc(recursive_fields, x);
                    let rec_applied = ctx.rec_apps[h.target];
                    let target = ctx.targets[h.target];
                    let rec_at_ix = self.apps(tc, rec_applied, &h.indices)?;
                    let call_body = tc.env.store.app(rec_at_ix, h.argument);
                    let call = self.close_telescope(tc, call_body, &view.args, false)?;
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
                        ("previous_recursive_fields", previous_recursive_fields),
                        ("h", h.local as u64),
                        ("hyp_ty", h.ty as u64),
                        ("recur_call", call as u64),
                        ("recursive_indices", indices),
                        ("full_recursive_indices", h.full_indices),
                        ("argument", h.argument as u64),
                        ("motive_at_ix", h.motive_at_ix as u64),
                        ("hyp_body", h.body as u64),
                        ("rec_at_ix", rec_at_ix as u64),
                        ("call_body", call_body as u64),
                    ]);
                    "family-hyps-rec"
                }
            };
            row.extend([
                ("hyps", hyps),
                ("calls", call_array),
                ("recursive_fields", recursive_fields),
            ]);
            rank = self.push(tc, form, &row, &premises, true)?;
        }
        Ok((calls, recursive_fields, recursive, rank))
    }
}
