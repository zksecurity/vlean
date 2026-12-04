use super::*;

impl Replay<'_, '_> {
    pub(super) fn peel_args(&self) -> Result<Fact> {
        let n = |s| self.n(s);
        let (t, args) = (n("t"), n("args"));
        let arrays = &self.stores.expression_arrays;
        let (checked, out) = if self.row.rule == "peel-start" {
            require(
                arrays.get(args)?.node == ArrayNode::Nil && n("checked") <= 1,
                "invalid initial telescope cursor",
            )?;
            (n("checked"), t)
        } else {
            let checked = u64::from(self.row.rule == "peel-checked");
            require(
                arrays.get(args)?.node
                    == ArrayNode::Snoc {
                        prefix: n("p"),
                        entry: n("x"),
                    },
                "telescope argument differs",
            )?;
            self.premise(0, Fact::PeelArgs(checked, t, n("p"), n("cursor")))?;
            self.expr(
                "cursor",
                ExprNode::Pi {
                    domain: n("A"),
                    body: n("body"),
                },
            )?;
            if checked == 1 {
                self.premise(1, Fact::Check(n("x"), n("T")))?;
                self.optional_eq(2, n("T"), n("A"), 0)?;
            }
            let one = arrays.get(n("args_one"))?;
            require(
                one.len == 1 && matches!(one.node,ArrayNode::Snoc{entry,..} if entry==n("x")),
                "wrong telescope substitution",
            )?;
            self.inst(n("body"), n("args_one"), n("opened"))?;
            (checked, n("opened"))
        };
        Ok(Fact::PeelArgs(checked, t, args, out))
    }

    pub(super) fn iota_certificate(&self) -> Result<Fact> {
        use StructuralFact::{Concat, LInst, Spine};
        let n = |s| self.n(s);
        let key = [
            "r",
            "us",
            "before_major",
            "k",
            "family_slot",
            "ctor_levels",
            "ctor_prefix",
            "ctor_args",
            "indices",
            "ctor_rank",
        ]
        .map(n);
        let [r, us, before, k, parent, ctor_levels, prefix, args, indices, ctor_rank] = key;
        let rec = self.stores.slots.get(r)?;
        self.structural
            .premise(LInst(rec.ty, us, n("rec_instance")))?;
        self.premise(
            1,
            Fact::PeelArgs(0, n("rec_instance"), before, n("major_pi")),
        )?;
        require(
            matches!(self.stores.expressions.get(n("major_pi"))?.node,ExprNode::Pi{domain,..} if domain==n("domain")),
            "recursor major domain differs",
        )?;
        self.structural
            .premise(Spine(n("domain"), n("domain_head"), n("domain_args")))?;
        self.expr(
            "domain_head",
            ExprNode::Const {
                slot: parent,
                levels: n("vs"),
            },
        )?;
        self.structural
            .premise(Concat(n("params"), n("domain_indices"), n("domain_args")))?;
        if ctor_levels != n("vs") {
            self.premise(2, Fact::LevelArraysEqual(ctor_levels, n("vs")))?;
        }
        self.premise(3, Fact::ParameterPairs(prefix, n("params")))?;
        let ctor = self.stores.slots.get(k)?;
        self.premise(
            0,
            Fact::ConstType(k, self.stores.level_arrays.get(n("vs"))?.len, ctor.ty),
        )?;
        require(
            self.premise_rank(0) == ctor_rank,
            "constructor type provider differs",
        )?;
        self.structural
            .premise(LInst(ctor.ty, n("vs"), n("ctor_instance")))?;
        self.premise(
            4,
            Fact::PeelArgs(1, n("ctor_instance"), args, n("residual")),
        )?;
        let arrays = &self.stores.expression_arrays;
        let indexed = self.row.rule == "iota-certificate-indexed";
        require(
            indexed == (arrays.get(indices)?.len != 0),
            "iota index comparison presence differs",
        )?;
        if indexed {
            self.structural.premise(Spine(
                n("residual"),
                n("residual_head"),
                n("residual_args"),
            ))?;
            self.structural.premise(Concat(
                n("residual_params"),
                n("residual_indices"),
                n("residual_args"),
            ))?;
            require(
                arrays.get(prefix)?.len == arrays.get(n("residual_params"))?.len,
                "constructor result parameter length differs",
            )?;
            self.premise(5, Fact::ParameterPairs(n("residual_indices"), indices))?;
        }
        Ok(Fact::IotaCertificate(key))
    }
}
