use super::*;

impl Replay<'_, '_> {
    pub(in crate::ranked) fn nested_expand(
        &self,
        form: &str,
        hashes: &mut Digests<'_>,
    ) -> Result<Fact> {
        let n = |key: &str| self.n(key);
        let context = ["block", "shadows", "templates", "params", "levels"].map(n);
        let [block, shadows, templates, params, levels] = context;
        let [e, out, before, after] = ["e", "out", "before", "after"].map(n);
        require(
            before <= after && after <= self.stores.expression_arrays.get(templates)?.len,
            "invalid nested discovery cursor",
        )?;
        let expr = |id| self.stores.expressions.get(id).map(|e| &e.node);
        match form {
            "leaf" => require(
                before == after
                    && e == out
                    && matches!(
                        *expr(e)?,
                        ExprNode::Bvar { .. }
                            | ExprNode::Fvar { .. }
                            | ExprNode::Sort { .. }
                            | ExprNode::Nat { .. }
                            | ExprNode::Str { .. }
                    ),
                "nested expansion leaf must preserve the expression and cursor",
            )?,
            "const" | "shadow" => {
                let id = n("c");
                let ExprNode::Const { slot, levels } = *expr(e)? else {
                    return Err(Error("expected a constant in nested expansion".into()));
                };
                require(before == after && slot == id, "wrong constant or cursor")?;
                let shadow = form == "shadow";
                self.structural
                    .premise(StructuralFact::Member(id, block, u64::from(shadow)))?;
                if shadow {
                    let [i, entry, replacement, target] =
                        ["i", "entry", "replacement", "target"].map(n);
                    self.structural
                        .premise(StructuralFact::Get(block, i, entry))?;
                    self.structural
                        .premise(StructuralFact::Get(shadows, i, replacement))?;
                    require(
                        matches!(*expr(entry)?, ExprNode::Const { slot, .. } if slot == id)
                            && matches!(*expr(replacement)?, ExprNode::Const { slot, .. } if slot == target),
                        "wrong shadow mapping for nested expansion",
                    )?;
                    self.expr(
                        "out",
                        ExprNode::Const {
                            slot: target,
                            levels,
                        },
                    )?;
                } else {
                    require(e == out, "nested expansion changed an external constant")?;
                }
            }
            "reuse" | "new" => {
                use StructuralFact::{Apps, CloseLam, Get, LamTail};
                let [i, matched, c, us, args, indices, head, app, abstracted, probe] = [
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
                .map(n);
                require(
                    self.stores.expressions.get(abstracted)?.fvb == 0
                        && self.stores.expressions.get(matched)?.fvb == 0,
                    "free variable in a nested template digest",
                )?;
                require(
                    abstracted == matched,
                    "nested template must match by expression identity",
                )?;
                let [entry, target, target_head, applied, recipe] =
                    ["entry", "target", "target_head", "applied", "recipe"].map(n);
                self.premise(0, Fact::NestedSite([e, block, c, us, args, indices]))?;
                let nparams = self.stores.expression_arrays.get(params)?.len;
                let digest = crate::digest_field(&self.row.fields, "D")?;
                if form == "new" {
                    let [position, count, u, np] = ["position", "count", "u", "np"].map(n);
                    let root = hash::to_u32s(&crate::digest_field(&self.row.fields, "root")?);
                    self.structural
                        .premise(StructuralFact::BlockType(root, [u, np, count, position, c]))?;
                    require(
                        i == before + position && after == before + count,
                        "nested discovery skipped or reordered a source sibling",
                    )?;
                    self.structural.premise(StructuralFact::TemplateAbsent(
                        templates,
                        nparams,
                        before,
                        hash::to_u32s(&digest),
                    ))?;
                    self.premise(
                        1,
                        Fact::NestedTypeGroup(
                            [
                                block, shadows, templates, params, args, us, before, u, np, count,
                            ],
                            root,
                            count,
                        ),
                    )?;
                } else {
                    require(
                        before == after && i < before,
                        "template isn't in the discovered prefix",
                    )?;
                }
                self.expr(
                    "head",
                    ExprNode::Const {
                        slot: c,
                        levels: us,
                    },
                )?;
                self.expr(
                    "target_head",
                    ExprNode::Const {
                        slot: target,
                        levels,
                    },
                )?;
                require(
                    matches!(*expr(entry)?, ExprNode::Const { slot, .. } if slot == target),
                    "invalid auxiliary type slot",
                )?;
                let originals = self.stores.expression_arrays.get(block)?.len;
                for premise in [
                    Apps(head, args, app),
                    CloseLam(app, params, probe),
                    LamTail(probe, nparams, abstracted),
                    Get(templates, i, recipe),
                    LamTail(recipe, nparams, matched),
                    Get(shadows, originals + i, entry),
                    Apps(target_head, params, applied),
                    Apps(applied, indices, out),
                ] {
                    self.structural.premise(premise)?;
                }
                require(
                    hashes.expr(self.stores, abstracted)? == digest
                        && hashes.expr(self.stores, matched)? == digest,
                    "reused template differs from the application at this site",
                )?;
            }
            _ => {
                let constructors = |[x, y, z]: [Id; 3]| match form {
                    "app" => ExprNode::App {
                        function: x,
                        argument: y,
                    },
                    "lam" => ExprNode::Lam { domain: x, body: y },
                    "pi" => ExprNode::Pi { domain: x, body: y },
                    "let" => ExprNode::Let {
                        ty: x,
                        value: y,
                        body: z,
                    },
                    "proj" => ExprNode::Proj {
                        structure: n("owner"),
                        index: n("i"),
                        target: x,
                    },
                    _ => unreachable!(),
                };
                let arity = match form {
                    "proj" => 1,
                    "let" => 3,
                    _ => 2,
                };
                let start = usize::from(form == "app");
                if form == "app" {
                    self.premise(0, Fact::NestedMiss(e, block))?;
                }
                let mut old_fields = [0; 3];
                let mut new_fields = [0; 3];
                let mut from = before;
                for (index, names) in [
                    ["x", "x_new", "middle"],
                    ["y", "y_new", "next"],
                    ["z", "z_new", ""],
                ]
                .into_iter()
                .take(arity)
                .enumerate()
                {
                    let (old, new) = (n(names[0]), n(names[1]));
                    let to = if index + 1 == arity {
                        after
                    } else {
                        n(names[2])
                    };
                    self.premise(
                        start + index,
                        Fact::NestedExpand(context, old, new, from, to),
                    )?;
                    old_fields[index] = old;
                    new_fields[index] = new;
                    from = to;
                }
                self.expr("e", constructors(old_fields))?;
                self.expr("out", constructors(new_fields))?;
            }
        }
        Ok(Fact::NestedExpand(context, e, out, before, after))
    }
}
