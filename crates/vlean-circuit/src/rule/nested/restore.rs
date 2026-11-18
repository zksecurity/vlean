use super::*;

impl Rule<'_> {
    pub(super) fn nested_restore_context(&self) -> [E; 8] {
        [
            "aliases",
            "targets",
            "aux_types",
            "templates",
            "aux_ctors",
            "ctor_sources",
            "ctor_recipes",
            "shifted",
        ]
        .map(|key| self.n(key))
    }

    pub(in crate::rule) fn nested_restore(&mut self, form: &str) {
        let context = self.nested_restore_context();
        let [aliases, targets, aux_types, templates, aux_ctors, ctor_sources, ctor_recipes, shifted] =
            context.clone();
        let [e, out, params] = ["e", "out", "params"].map(|key| self.n(key));
        let restores = |input, output| {
            context
                .clone()
                .into_iter()
                .chain([params.clone(), input, output])
        };
        match form {
            "rec" | "rule" => {
                let [body, restored, np] = ["body", "restored", "np"].map(|key| self.n(key));
                let close = if form == "rec" {
                    Bus::ClosePi
                } else {
                    Bus::CloseLam
                };
                let [_, _, _, count, _, _] = self.ea(params.clone());
                self.eq(count, np.clone());
                self.need(Bus::LocalsAfter, [params.clone(), c(0)]);
                self.need(close, [body.clone(), params.clone(), e.clone()]);
                self.need(close, [restored.clone(), params.clone(), out.clone()]);
                self.premise(0, Bus::NestedRestore, restores(body, restored));
                self.conclusion(Bus::NestedRestored, context.into_iter().chain([np, e, out]));
                return;
            }
            "plain" => {
                for names in [aliases, aux_types, aux_ctors] {
                    self.need(Bus::Occurs, [e.clone(), names, c(0)]);
                }
                self.eq(e.clone(), out.clone());
            }
            "alias" => {
                let [i, from, to, old, new] =
                    ["i", "from", "to", "old", "new"].map(|key| self.n(key));
                self.need(Bus::Get, [aliases, i.clone(), from.clone()]);
                self.need(Bus::Get, [targets, i, to.clone()]);
                self.ex(from, CONST, std::slice::from_ref(&old));
                self.ex(to, CONST, std::slice::from_ref(&new));
                let [_, us, _] = self.ex(e.clone(), CONST, &[old]).fields;
                self.ex(out.clone(), CONST, &[new, us]);
            }
            "type" | "ctor" => {
                let [i, head, aux, entry, recipe, instantiated, tail, app] = [
                    "i",
                    "head",
                    "aux",
                    "entry",
                    "recipe",
                    "instantiated",
                    "tail",
                    "app",
                ]
                .map(|key| self.n(key));
                let [all, leading, rest] = ["all", "leading", "rest"].map(|key| self.n(key));
                let ctor = form == "ctor";
                self.need(
                    Bus::Get,
                    [
                        if ctor { aux_ctors } else { aux_types },
                        i.clone(),
                        entry.clone(),
                    ],
                );
                self.ex(entry, CONST, std::slice::from_ref(&aux));
                self.ex(head.clone(), CONST, &[aux]);
                self.need(Bus::Spine, [e.clone(), head, all.clone()]);
                self.need(Bus::Concat, [leading.clone(), rest.clone(), all]);
                let [_, _, _, nparams, _, _] = self.ea(params.clone());
                let [_, _, _, nleading, _, _] = self.ea(leading);
                self.eq(nleading, nparams.clone());
                self.need(
                    Bus::Get,
                    [
                        if ctor { ctor_recipes } else { templates },
                        i.clone(),
                        recipe.clone(),
                    ],
                );
                self.need(Bus::LInst, [recipe, shifted, instantiated.clone()]);
                self.need(Bus::LamTail, [instantiated, nparams, tail.clone()]);
                let reversed = self.n("reversed");
                self.need(Bus::ArrayReverse, [params.clone(), reversed.clone()]);
                self.inst(tail, reversed, app.clone());
                let applied = if ctor {
                    let [external, source, container, ctor_head, args, applied] = [
                        "external",
                        "source",
                        "container",
                        "ctor_head",
                        "args",
                        "applied",
                    ]
                    .map(|key| self.n(key));
                    self.need(Bus::Get, [ctor_sources, i, source.clone()]);
                    self.ex(source, CONST, std::slice::from_ref(&external));
                    let [_, us, _] = self.ex(container.clone(), CONST, &[]).fields;
                    self.need(Bus::Spine, [app, container, args.clone()]);
                    self.ex(ctor_head.clone(), CONST, &[external, us]);
                    self.need(Bus::Apps, [ctor_head, args, applied.clone()]);
                    applied
                } else {
                    app
                };
                self.need(Bus::Apps, [applied, rest, out.clone()]);
            }
            _ => {
                let tag = match form {
                    "app" => APP,
                    "lam" => LAM,
                    "pi" => PI,
                    "let" => LET,
                    "proj" => PROJ,
                    _ => unreachable!(),
                };
                if tag == APP {
                    let [head, all, id] = ["head", "all", "head_slot"].map(|key| self.n(key));
                    self.need(Bus::Spine, [e.clone(), head.clone(), all]);
                    let node = expression(&mut self.s, &self.g, head);
                    let is_const = self.s.is_zero(&self.g, node.kind - c(CONST));
                    let active = self.s.and(self.g.clone(), is_const);
                    self.s
                        .eq(active.clone(), node.fields[0].clone(), id.clone());
                    for names in [aux_types, aux_ctors] {
                        self.s
                            .lookup(Bus::IndMember, [id.clone(), names, c(0)], active.clone());
                    }
                }
                let arity = match tag {
                    PROJ => 1,
                    LET => 3,
                    _ => 2,
                };
                let mut input = Vec::new();
                let mut output = Vec::new();
                if tag == PROJ {
                    input.extend([self.n("owner"), self.n("i")]);
                    output.clone_from(&input);
                }
                for (j, [src, dest]) in [["x", "x_new"], ["y", "y_new"], ["z", "z_new"]]
                    .into_iter()
                    .take(arity)
                    .enumerate()
                {
                    let (x, y) = (self.n(src), self.n(dest));
                    self.premise(j, Bus::NestedRestore, restores(x.clone(), y.clone()));
                    input.push(x);
                    output.push(y);
                }
                self.ex(e.clone(), tag, &input);
                self.ex(out.clone(), tag, &output);
            }
        }
        self.conclusion(Bus::NestedRestore, restores(e, out));
    }
}
