use super::*;

impl Rule<'_> {
    pub(in crate::rule) fn nested_expand(&mut self, form: &str) {
        let context = ["block", "shadows", "templates", "params", "levels"].map(|key| self.n(key));
        let [block, shadows, templates, params, levels] = context.clone();
        let [e, out, before, after] = ["e", "out", "before", "after"].map(|key| self.n(key));
        let [_, _, _, count, _, _] = self.ea(templates.clone());
        self.le(before.clone(), after.clone());
        self.le(after.clone(), count);
        match form {
            "leaf" => {
                self.eq(before.clone(), after.clone());
                self.eq(e.clone(), out.clone());
                let kind = expression(&mut self.s, &self.g, e.clone()).kind;
                let choices = [BVAR, FVAR, SORT, NAT, STR]
                    .map(|tag| self.s.is_zero(&self.g, kind.clone() - c(tag)));
                self.eq(choices.into_iter().fold(c(0), |sum, bit| sum + bit), c(1));
            }
            "const" | "shadow" => {
                let id = self.n("c");
                let [_, us, _] = self.ex(e.clone(), CONST, std::slice::from_ref(&id)).fields;
                self.eq(before.clone(), after.clone());
                let shadow = form == "shadow";
                self.need(
                    Bus::IndMember,
                    [id.clone(), block.clone(), c(u32::from(shadow))],
                );
                if shadow {
                    let [i, entry, replacement, target] =
                        ["i", "entry", "replacement", "target"].map(|key| self.n(key));
                    self.need(Bus::Get, [block, i.clone(), entry.clone()]);
                    self.need(Bus::Get, [shadows, i, replacement.clone()]);
                    self.ex(entry, CONST, &[id]);
                    self.ex(replacement, CONST, std::slice::from_ref(&target));
                    self.ex(out.clone(), CONST, &[target, us]);
                } else {
                    self.eq(e.clone(), out.clone());
                }
            }
            "reuse" | "new" => {
                let [i, matched, id, us, args, indices, head, app, abstracted, probe] = [
                    "i",
                    "matched",
                    "c",
                    "us",
                    "args",
                    "indices",
                    "head",
                    "app",
                    "abstracted",
                    "probe",
                ]
                .map(|key| self.n(key));
                let [entry, target, target_head, applied, recipe] =
                    ["entry", "target", "target_head", "applied", "recipe"].map(|key| self.n(key));
                self.premise(
                    0,
                    Bus::NestedSite,
                    [
                        e.clone(),
                        block.clone(),
                        id.clone(),
                        us.clone(),
                        args.clone(),
                        indices.clone(),
                    ],
                );
                let [_, _, _, nparams, _, _] = self.ea(params.clone());
                let digest = self.s.digest("D");
                if form == "new" {
                    let [position, count, u, np] =
                        ["position", "count", "u", "np"].map(|key| self.n(key));
                    let root = self.s.digest("root");
                    self.need(
                        Bus::BlockType,
                        root.clone().into_iter().chain([
                            u.clone(),
                            np.clone(),
                            count.clone(),
                            position.clone(),
                            id.clone(),
                        ]),
                    );
                    self.eq(i.clone(), before.clone() + position);
                    self.eq(after.clone(), before.clone() + count.clone());
                    self.need(
                        Bus::TemplateAbsent,
                        [templates.clone(), nparams.clone(), before.clone()]
                            .into_iter()
                            .chain(digest.clone()),
                    );
                    self.premise(
                        1,
                        Bus::NestedTypeGroup,
                        [
                            block.clone(),
                            shadows.clone(),
                            templates.clone(),
                            params.clone(),
                            args.clone(),
                            us.clone(),
                            before.clone(),
                            u,
                            np,
                            count.clone(),
                        ]
                        .into_iter()
                        .chain(root)
                        .chain([count]),
                    );
                } else {
                    self.eq(before.clone(), after.clone());
                    self.lt(i.clone(), before.clone());
                }
                self.ex(head.clone(), CONST, &[id, us]);
                self.need(Bus::Apps, [head, args, app.clone()]);
                self.need(Bus::CloseLam, [app, params.clone(), probe.clone()]);
                self.need(Bus::LamTail, [probe, nparams.clone(), abstracted.clone()]);
                self.need(Bus::Get, [templates, i.clone(), recipe.clone()]);
                self.need(Bus::LamTail, [recipe, nparams, matched.clone()]);
                self.eq(abstracted.clone(), matched.clone());
                for expr in [abstracted, matched] {
                    self.need(Bus::ExprHash, std::iter::once(expr).chain(digest.clone()));
                }
                let [_, _, _, originals, _, _] = self.ea(block);
                self.need(Bus::Get, [shadows, originals + i, entry.clone()]);
                self.ex(entry, CONST, std::slice::from_ref(&target));
                self.ex(target_head.clone(), CONST, &[target, levels]);
                self.need(Bus::Apps, [target_head, params, applied.clone()]);
                self.need(Bus::Apps, [applied, indices, out.clone()]);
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
                let start = usize::from(tag == APP);
                if tag == APP {
                    self.premise(0, Bus::NestedMiss, [e.clone(), block]);
                }
                let arity = match tag {
                    PROJ => 1,
                    LET => 3,
                    _ => 2,
                };
                let mut old_fields = Vec::new();
                let mut new_fields = Vec::new();
                if tag == PROJ {
                    old_fields.extend([self.n("owner"), self.n("i")]);
                    new_fields.clone_from(&old_fields);
                }
                let mut from = before.clone();
                for (index, names) in [
                    ["x", "x_new", "middle"],
                    ["y", "y_new", "next"],
                    ["z", "z_new", ""],
                ]
                .into_iter()
                .take(arity)
                .enumerate()
                {
                    let (old, new) = (self.n(names[0]), self.n(names[1]));
                    let to = if index + 1 == arity {
                        after.clone()
                    } else {
                        self.n(names[2])
                    };
                    self.premise(
                        start + index,
                        Bus::NestedExpand,
                        context.clone().into_iter().chain([
                            old.clone(),
                            new.clone(),
                            from,
                            to.clone(),
                        ]),
                    );
                    old_fields.push(old);
                    new_fields.push(new);
                    from = to;
                }
                self.ex(e.clone(), tag, &old_fields);
                self.ex(out.clone(), tag, &new_fields);
            }
        }
        self.conclusion(
            Bus::NestedExpand,
            context.into_iter().chain([e, out, before, after]),
        );
    }
}
