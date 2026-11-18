use super::*;

impl Replay<'_, '_> {
    pub(super) fn nested_restore_context(&self) -> [u64; 8] {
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

    pub(in crate::ranked) fn nested_restore(&self, form: &str) -> Result<Fact> {
        use StructuralFact::{
            Apps, CloseLam, ClosePi, Concat, Get, Inst, LInst, LamTail, LocalsAfter, Member,
            Occurs, Spine,
        };
        let n = |key: &str| self.n(key);
        let context = self.nested_restore_context();
        let [aliases, targets, aux_types, templates, aux_ctors, ctor_sources, ctor_recipes, shifted] =
            context;
        let [e, out, params] = ["e", "out", "params"].map(n);
        let restores = |input, output| Fact::NestedRestore(context, params, input, output);
        let expr = |id| self.stores.expressions.get(id).map(|e| &e.node);
        let len = |id| self.stores.expression_arrays.get(id).map(|xs| xs.len);
        let prem = |fact| self.structural.premise(fact);
        match form {
            "rec" | "rule" => {
                let [body, restored, np] = ["body", "restored", "np"].map(n);
                let close = if form == "rec" { ClosePi } else { CloseLam };
                require(
                    len(params)? == np,
                    "nested restoration has the wrong parameter count",
                )?;
                prem(LocalsAfter(params, 0))?;
                prem(close(body, params, e))?;
                prem(close(restored, params, out))?;
                self.premise(0, restores(body, restored))?;
                return Ok(Fact::NestedRestored(context, np, e, out));
            }
            "plain" => {
                require(
                    e == out,
                    "nested restoration changed a private-slot-free expression",
                )?;
                for names in [aliases, aux_types, aux_ctors] {
                    prem(Occurs(e, names, 0))?;
                }
            }
            "alias" => {
                let [i, from, to, old, new] = ["i", "from", "to", "old", "new"].map(n);
                prem(Get(aliases, i, from))?;
                prem(Get(targets, i, to))?;
                self.check_const_entry(from, old)?;
                self.check_const_entry(to, new)?;
                let ExprNode::Const { levels, .. } = *expr(e)? else {
                    return Err(Error("expected a constant alias to restore".into()));
                };
                self.expr("e", ExprNode::Const { slot: old, levels })?;
                self.expr("out", ExprNode::Const { slot: new, levels })?;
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
                .map(n);
                let [all, leading, rest] = ["all", "leading", "rest"].map(n);
                let ctor = form == "ctor";
                let nparams = len(params)?;
                require(
                    len(leading)? == nparams,
                    "nested restoration dropped the wrong number of arguments",
                )?;
                self.check_const_entry(entry, aux)?;
                self.check_const_entry(head, aux)?;
                for fact in [
                    Get(if ctor { aux_ctors } else { aux_types }, i, entry),
                    Spine(e, head, all),
                    Concat(leading, rest, all),
                    Get(if ctor { ctor_recipes } else { templates }, i, recipe),
                    LInst(recipe, shifted, instantiated),
                    LamTail(instantiated, nparams, tail),
                    StructuralFact::ArrayReverse(params, n("reversed")),
                    Inst(tail, n("reversed"), 0, app),
                ] {
                    prem(fact)?;
                }
                let applied = if ctor {
                    let [external, source, container, ctor_head, args, applied] = [
                        "external",
                        "source",
                        "container",
                        "ctor_head",
                        "args",
                        "applied",
                    ]
                    .map(n);
                    let ExprNode::Const { levels, .. } = *expr(container)? else {
                        return Err(Error(
                            "expected a constant head in the restored container".into(),
                        ));
                    };
                    prem(Get(ctor_sources, i, source))?;
                    self.check_const_entry(source, external)?;
                    prem(Spine(app, container, args))?;
                    self.expr(
                        "ctor_head",
                        ExprNode::Const {
                            slot: external,
                            levels,
                        },
                    )?;
                    prem(Apps(ctor_head, args, applied))?;
                    applied
                } else {
                    app
                };
                prem(Apps(applied, rest, out))?;
            }
            _ => {
                let constructor = |[x, y, z]: [Id; 3]| match form {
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
                if form == "app" {
                    let head = n("head");
                    prem(Spine(e, head, n("all")))?;
                    if let ExprNode::Const { slot, .. } = *expr(head)? {
                        require(
                            slot == n("head_slot"),
                            "wrong head slot in nested restoration",
                        )?;
                        prem(Member(slot, aux_types, 0))?;
                        prem(Member(slot, aux_ctors, 0))?;
                    }
                }
                let arity = match form {
                    "proj" => 1,
                    "let" => 3,
                    _ => 2,
                };
                let mut input = [0; 3];
                let mut output = [0; 3];
                for (j, [x, y]) in [["x", "x_new"], ["y", "y_new"], ["z", "z_new"]]
                    .into_iter()
                    .take(arity)
                    .enumerate()
                {
                    (input[j], output[j]) = (n(x), n(y));
                    self.premise(j, restores(input[j], output[j]))?;
                }
                self.expr("e", constructor(input))?;
                self.expr("out", constructor(output))?;
            }
        }
        Ok(restores(e, out))
    }
}
