use super::*;

impl Replay<'_, '_> {
    pub(super) fn eta_fields(&self) -> Result<Fact> {
        let n = |name| self.n(name);
        let [ind, a, fields, exact] = ["c", "a", "fields", "exact"].map(n);
        let arrays = &self.stores.expression_arrays;
        require(exact <= 1, "invalid structure eta field mode")?;
        if self.row.rule == "eta-fields-nil" {
            require(
                arrays.get(fields)?.node == ArrayNode::Nil,
                "expected empty eta field list",
            )?;
        } else {
            let [p, proj, value] = ["p", "proj", "value"].map(n);
            require(
                arrays.get(fields)?.node
                    == (ArrayNode::Snoc {
                        prefix: p,
                        entry: value,
                    }),
                "eta field list does not append the selected field",
            )?;
            let index = arrays.get(p)?.len;
            self.expr(
                "proj",
                ExprNode::Proj {
                    structure: ind,
                    index,
                    target: a,
                },
            )?;
            self.premise(0, Fact::EtaFields(ind, a, p, exact))?;
            require(
                exact == 0 || proj == value,
                "eta expansion must use the exact projection",
            )?;
            // `EtaFields` carries no mode: the comparison holds in eager mode as well.
            self.optional_eq(1, proj, value, 1)?;
        }
        Ok(Fact::EtaFields(ind, a, fields, exact))
    }

    fn structure_constructor(&self, b: Id, premise: usize) -> Result<Id> {
        use StructuralFact::{Concat, CtorOf, Spine};
        let [ind, ctor, head, args, params, fields] =
            ["c", "k", "head", "args", "params", "fields"].map(|name| self.n(name));
        let ExprNode::Const { slot, levels } = self.stores.expressions.get(head)?.node else {
            return Err(Error("eta constructor has no constant head".into()));
        };
        require(slot == ctor, "eta constructor slot mismatch")?;
        let arrays = &self.stores.expression_arrays;
        let np = arrays.get(params)?.len;
        let nf = arrays.get(fields)?.len;
        self.structural.premise(Spine(b, head, args))?;
        self.structural.premise(Concat(params, fields, args))?;
        self.structural.premise(CtorOf(ctor, ind, 0))?;
        self.premise(premise, Fact::IndData(ind, [np, 0, 1, 0]))?;
        self.premise(premise + 1, Fact::CtorData(ctor, np, nf))?;
        Ok(levels)
    }

    pub(super) fn parameter_pairs(&self) -> Result<Fact> {
        let n = |f| self.n(f);
        let nil = self.row.rule == "parameter-pairs-nil";
        for (list, prefix, entry) in [("xs", "xp", "x"), ("ys", "yp", "y")] {
            let expected = if nil {
                ArrayNode::Nil
            } else {
                ArrayNode::Snoc {
                    prefix: n(prefix),
                    entry: n(entry),
                }
            };
            require(
                self.stores.expression_arrays.get(n(list))?.node == expected,
                "parameter pair array differs",
            )?;
        }
        if !nil {
            self.premise(0, Fact::ParameterPairs(n("xp"), n("yp")))?;
            self.optional_eq(1, n("x"), n("y"), 0)?;
        }
        Ok(Fact::ParameterPairs(n("xs"), n("ys")))
    }

    pub(super) fn structure_equality(&self, a: Id, b: Id, strict: u64) -> Result<()> {
        let n = |name| self.n(name);
        require(
            self.structure_constructor(b, 3)? == n("us"),
            "constructor universes differ",
        )?;
        self.optional_red(8, n("A"), n("family"))?;
        self.structural.premise(StructuralFact::Spine(
            n("family"),
            n("family_head"),
            n("family_params"),
        ))?;
        self.expr(
            "family_head",
            ExprNode::Const {
                slot: n("c"),
                levels: n("vs"),
            },
        )?;
        require(
            self.stores.level_arrays.get(n("vs"))?.len == self.stores.slots.get(n("c"))?.u,
            "family universe arity differs",
        )?;
        if n("us") != n("vs") {
            self.premise(9, Fact::LevelArraysEqual(n("us"), n("vs")))?;
        }
        self.premise(10, Fact::ParameterPairs(n("params"), n("family_params")))?;
        self.premise(0, Fact::Infer(a, n("A")))?;
        self.premise(1, Fact::Infer(b, n("B")))?;
        self.optional_eq(2, n("A"), n("B"), strict)?;
        self.premise(5, Fact::EtaFields(n("c"), a, n("fields"), 0))
    }

    pub(super) fn eta_major(&self) -> Result<Fact> {
        let n = |name| self.n(name);
        let [a, b, ty, family, head, ind, params, fields, levels] = [
            "a",
            "b",
            "A",
            "family",
            "family_head",
            "c",
            "params",
            "fields",
            "us",
        ]
        .map(n);
        require(
            self.structure_constructor(b, 2)? == levels,
            "eta expansion universe instance mismatch",
        )?;
        require(
            self.stores.level_arrays.get(levels)?.len == self.stores.slots.get(ind)?.u,
            "eta major universe arity differs",
        )?;
        self.expr("family_head", ExprNode::Const { slot: ind, levels })?;
        self.structural
            .premise(StructuralFact::Spine(family, head, params))?;
        self.premise(0, Fact::Infer(a, ty))?;
        self.optional_red(1, ty, family)?;
        self.premise(4, Fact::EtaFields(ind, a, fields, 1))?;
        self.premise(5, Fact::EtaData(family))?;
        Ok(Fact::EtaMajor(a, b))
    }

    pub(super) fn eta_data(&self) -> Result<Fact> {
        let family = self.n("family");
        self.projection_sort(family, ["S", "sort", "l"], 0, false)?;
        Ok(Fact::EtaData(family))
    }
}
