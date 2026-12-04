use super::*;

impl Replay<'_, '_> {
    pub(super) fn projection_type(&self, typing: impl Fn(Id, Id) -> Fact) -> Result<Id> {
        use StructuralFact::{Concat, CtorOf, LInstS, Spine};
        let n = |name| self.n(name);
        let [ind, ctor, target, family, head, levels, index, nf, universes, ty, shifted, result] =
            [
                "c", "k", "x", "family", "head", "us", "i", "nf", "u", "ctor_ty", "shifted", "T",
            ]
            .map(n);
        self.expr(
            "e",
            ExprNode::Proj {
                structure: ind,
                index,
                target,
            },
        )?;
        self.expr("head", ExprNode::Const { slot: ind, levels })?;
        require(
            index < nf
                && self.stores.slots.get(ind)?.u == universes
                && self.stores.level_arrays.get(levels)?.len == universes,
            "projection binder position or universe arity mismatch",
        )?;
        let [params, indices, type_args, fields, args] =
            ["params", "indices", "type_args", "fields", "args"].map(n);
        let arrays = &self.stores.expression_arrays;
        let np = arrays.get(params)?.len;
        let ni = arrays.get(indices)?.len;
        require(ni == 0, "indexed projection family")?;
        self.premise(
            6,
            Fact::ConstType(ind, universes, self.stores.slots.get(ind)?.ty),
        )?;
        self.premise(7, Fact::ProjectionGuard([ind, ctor, levels, np, index]))?;
        require(
            arrays.get(fields)?.len == index,
            "projection field prefix has wrong length",
        )?;
        for fact in [
            CtorOf(ctor, ind, 0),
            Spine(family, head, type_args),
            Concat(params, indices, type_args),
            Concat(params, fields, args),
            LInstS(ty, levels, shifted),
        ] {
            self.structural.premise(fact)?;
        }
        self.premise(0, typing(target, n("S")))?;
        self.optional_red(1, n("S"), family)?;
        self.premise(2, Fact::IndData(ind, [np, ni, 1, n("rec")]))?;
        self.premise(3, Fact::CtorData(ctor, np, nf))?;
        self.premise(4, Fact::ConstType(ctor, universes, ty))?;
        require(
            self.premise_rank(3) == self.premise_rank(4),
            "constructor fact ranks disagree",
        )?;
        self.premise(
            5,
            Fact::ProjResult([ind, target, family, shifted, args, np, result]),
        )?;
        Ok(result)
    }

    pub(super) fn projection_guard(&self) -> Result<Fact> {
        let n = |s| self.n(s);
        let key = ["c", "k", "us", "np", "i"].map(n);
        if self.row.rule == "projection-guard-former" {
            self.structural.premise(StructuralFact::PiTail(
                self.stores.slots.get(key[0])?.ty,
                n("depth"),
                n("tail"),
            ))?;
            self.expr("tail", ExprNode::Sort { level: n("l") })?;
            require(
                !self.stores.level_flags(n("l"))?.0,
                "declared family sort is zero",
            )?;
        } else {
            self.structural.premise(StructuralFact::LInst(
                self.stores.slots.get(key[1])?.ty,
                key[2],
                n("raw"),
            ))?;
            self.premise(
                0,
                Fact::FieldPrefix(n("raw"), key[3], key[3] + key[4], n("cursor")),
            )?;
            require(
                matches!(self.stores.expressions.get(n("cursor"))?.node,ExprNode::Pi{domain,..} if domain==n("A")),
                "incorrect selected field domain",
            )?;
            self.projection_sort(n("A"), ["S", "sort", "l"], 1, true)?;
        }
        Ok(Fact::ProjectionGuard(key))
    }

    pub(super) fn field_prefix(&self) -> Result<Fact> {
        let n = |s| self.n(s);
        let (raw, np) = (n("raw"), n("np"));
        if self.row.rule == "field-prefix-start" {
            return Ok(Fact::FieldPrefix(raw, np, 0, raw));
        }
        let d = n("d");
        self.premise(0, Fact::FieldPrefix(raw, np, d, n("cursor")))?;
        self.expr(
            "cursor",
            ExprNode::Pi {
                domain: n("A"),
                body: n("body"),
            },
        )?;
        if self.row.rule == "field-prefix-param" {
            require(d < np, "expected a parameter binder")?;
        } else {
            require(d >= np, "expected a field binder")?;
            if self.row.rule == "field-prefix-proof" {
                self.projection_sort(n("A"), ["S", "sort", "l"], 1, true)?;
            } else {
                require(
                    self.stores.expressions.get(n("body"))?.lbr == 0,
                    "later field depends on this binder",
                )?;
            }
        }
        self.expr(
            "z",
            ExprNode::Fvar {
                level: d,
                ty: n("A"),
            },
        )?;
        self.inst(n("body"), self.singleton(n("z"))?, n("opened"))?;
        Ok(Fact::FieldPrefix(raw, np, d + 1, n("opened")))
    }

    pub(super) fn projection_cursor(&self) -> Result<Fact> {
        let n = |name| self.n(name);
        let [ind, target, np, prop, t] = ["c", "x", "np", "prop", "t"].map(n);
        let key = [ind, target, np, prop, t];
        let cursor = n("cursor");
        let args = n("args");
        let arrays = &self.stores.expression_arrays;
        require(prop <= 1, "projection sort flag is not boolean")?;
        let rule = self.row.rule.as_str();
        if rule == "proj-cursor-nil" {
            require(
                arrays.get(args)?.node == ArrayNode::Nil && cursor == t,
                "wrong initial projection cursor",
            )?;
        } else {
            let [p, one, arg, init, domain, body] = ["p", "one", "arg", "init", "A", "body"].map(n);
            let index = arrays.get(p)?.len;
            require(
                arrays.get(args)?.node
                    == (ArrayNode::Snoc {
                        prefix: p,
                        entry: arg,
                    }),
                "projection prefix does not append the indicated argument",
            )?;
            self.expr("init", ExprNode::Pi { domain, body })?;
            self.premise(0, Fact::ProjCursor(key, p, init))?;
            if rule == "proj-cursor-param" {
                require(index < np, "constructor parameter position out of range")?;
            } else {
                let field = index
                    .checked_sub(np)
                    .ok_or_else(|| Error("projection argument precedes the fields".into()))?;
                self.expr(
                    "arg",
                    ExprNode::Proj {
                        structure: ind,
                        index: field,
                        target,
                    },
                )?;
                if rule == "proj-cursor-proof" {
                    require(prop == 1, "proof projection requires a proposition")?;
                    self.projection_sort(domain, ["S", "sort", "l"], 1, true)?;
                } else {
                    require(
                        prop == 0 || self.stores.expressions.get(body)?.lbr == 0,
                        "a proposition's dependent field must be a proof",
                    )?;
                }
            }
            require(
                arrays.get(one)?.len == 1
                    && matches!(arrays.get(one)?.node, ArrayNode::Snoc { entry, .. } if entry == arg),
                "projection cursor substitution is not a singleton",
            )?;
            self.inst(body, one, cursor)?;
        }
        Ok(Fact::ProjCursor(key, args, cursor))
    }

    pub(super) fn projection_result(&self) -> Result<Fact> {
        let n = |name| self.n(name);
        let [ind, target, family, t, args, np, cursor, result] =
            ["c", "x", "family", "t", "args", "np", "cursor", "T"].map(n);
        let proof = self.row.rule == "proj-result-proof";
        self.projection_sort(family, ["S", "sort", "l"], 0, proof)?;
        self.premise(
            2,
            Fact::ProjCursor([ind, target, np, u64::from(proof), t], args, cursor),
        )?;
        require(
            matches!(self.stores.expressions.get(cursor)?.node, ExprNode::Pi { domain, .. } if domain == result),
            "projection result is not the selected constructor field",
        )?;
        if proof {
            self.projection_sort(result, ["S_field", "sort_field", "l_field"], 3, true)?;
        }
        Ok(Fact::ProjResult([ind, target, family, t, args, np, result]))
    }

    pub(super) fn projection_sort(
        &self,
        e: Id,
        names: [&str; 3],
        premise: usize,
        proof: bool,
    ) -> Result<()> {
        let [ty, sort, level] = names.map(|name| self.n(name));
        self.premise(premise, Fact::Infer(e, ty))?;
        self.optional_red(premise + 1, ty, sort)?;
        self.expr(names[1], ExprNode::Sort { level })?;
        require(
            self.stores.level_flags(level)?.0 == proof,
            "projection sort does not match the proposition flag",
        )
    }

    pub(super) fn projection_reduction(&self) -> Result<Id> {
        use StructuralFact::{CtorOf, Get, Spine};
        let n = |name| self.n(name);
        let [ind, ctor, index, target, major, head, args, position, np, nf, out] = [
            "c", "k", "i", "x", "major", "head", "args", "j", "np", "nf", "e_prime",
        ]
        .map(n);
        self.expr(
            "e",
            ExprNode::Proj {
                structure: ind,
                index,
                target,
            },
        )?;
        if self.row.rule == "red-proj-string" {
            self.string_major(target, major, 0, 2)?;
        } else {
            self.optional_red(0, target, major)?;
        }
        self.premise(1, Fact::CtorData(ctor, np, nf))?;
        require(
            index < nf
                && matches!(self.stores.expressions.get(head)?.node, ExprNode::Const { slot, .. } if slot == ctor),
            "projection reduction has the wrong field or constructor",
        )?;
        let ExprNode::Const { levels, .. } = self.stores.expressions.get(head)?.node else {
            return Err(Error("missing projection constructor".into()));
        };
        require(
            position == 0
                && self.stores.level_arrays.get(levels)?.len == self.stores.slots.get(ind)?.u
                && self.stores.expression_arrays.get(args)?.len == np + nf,
            "projection constructor ordinal or arity differs",
        )?;
        self.premise(
            if self.row.rule == "red-proj-string" {
                4
            } else {
                2
            },
            Fact::IndData(ind, [np, 0, 1, n("rec")]),
        )?;
        self.structural.premise(CtorOf(ctor, ind, position))?;
        self.structural.premise(Spine(major, head, args))?;
        self.structural
            .premise(Get(args, natural(np + index)?, out))?;
        Ok(out)
    }
}
