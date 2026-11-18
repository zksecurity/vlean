use super::*;

impl Rule<'_> {
    pub(in crate::rule) fn template_absent(&mut self, step: bool) {
        let [templates, nparams] = ["templates", "nparams"].map(|key| self.n(key));
        let target = self.s.digest("D");
        let end = if step {
            let [i, entry, tail] = ["i", "entry", "tail"].map(|key| self.n(key));
            self.need(
                Bus::TemplateAbsent,
                [templates.clone(), nparams.clone(), i.clone()]
                    .into_iter()
                    .chain(target.clone()),
            );
            self.need(Bus::Get, [templates.clone(), i.clone(), entry.clone()]);
            self.need(Bus::LamTail, [entry, nparams.clone(), tail.clone()]);
            let digest = self.s.digest("entry-digest");
            self.need(Bus::ExprHash, std::iter::once(tail).chain(digest.clone()));
            let equal = self.s.digest_equal(&self.g, &digest, &target);
            self.eq(equal, c(0));
            i + c(1)
        } else {
            c(0)
        };
        self.give(
            Bus::TemplateAbsent,
            [templates, nparams, end].into_iter().chain(target),
        );
    }

    pub(in crate::rule) fn nested_type_group(&mut self, step: bool) {
        let context = [
            "block",
            "shadows",
            "templates",
            "params",
            "args",
            "us",
            "start",
            "u",
            "np",
            "count",
        ]
        .map(|key| self.n(key));
        let root = self.s.digest("root");
        let end = if step {
            let [block, shadows, templates, params, args, us, start, u, np, count] =
                context.clone();
            let [i, source, out, target, entry, head, app, recipe] = [
                "i", "source", "out", "target", "entry", "head", "app", "recipe",
            ]
            .map(|key| self.n(key));
            self.premise(
                0,
                Bus::NestedTypeGroup,
                context
                    .clone()
                    .into_iter()
                    .chain(root.clone())
                    .chain([i.clone()]),
            );
            self.need(
                Bus::BlockType,
                root.clone()
                    .into_iter()
                    .chain([u, np, count, i.clone(), source.clone()]),
            );
            self.premise(
                1,
                Bus::NestedCopy,
                [
                    source.clone(),
                    source.clone(),
                    us.clone(),
                    args.clone(),
                    params.clone(),
                    out.clone(),
                ],
            );
            let [_, _, _, originals, _, _] = self.ea(block);
            let position = start + i.clone();
            self.need(
                Bus::Get,
                [shadows, originals + position.clone(), entry.clone()],
            );
            self.ex(entry, CONST, std::slice::from_ref(&target));
            let private = slot(&mut self.s, &self.g, target);
            self.eq(private.kind, c(IND));
            self.eq(private.ty, out);
            self.need(Bus::Get, [templates, position, recipe.clone()]);
            self.ex(head.clone(), CONST, &[source, us]);
            self.need(Bus::Apps, [head, args, app.clone()]);
            self.need(Bus::CloseLam, [app, params, recipe]);
            i + c(1)
        } else {
            c(0)
        };
        self.conclusion(
            Bus::NestedTypeGroup,
            context.into_iter().chain(root).chain([end]),
        );
    }
}
