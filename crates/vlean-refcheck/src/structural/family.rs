use super::*;

pub(crate) fn target_key(row: &RuleInstance) -> [u64; 6] {
    [
        "block",
        "rec_entries",
        "params",
        "shifted",
        "prefix",
        "motives",
    ]
    .map(|key| number(&row.fields, key))
}

impl Structural {
    pub(super) fn validate_annotation(
        &self,
        row: &RuleInstance,
        stores: &Stores<'_>,
    ) -> Result<()> {
        use vlean_hash as hash;
        let n = |key| number(&row.fields, key);
        let (e, h, args) = (n("e"), n("h"), n("args"));
        self.premise(Fact::Spine(e, h, args))?;
        let head = &stores.expressions.get(h)?.node;
        if row.rule == "annotation-leaf" {
            return require(
                !matches!(head, ExprNode::Const { .. }),
                "annotation leaf has a constant head",
            );
        }
        let c = n("c");
        require(
            matches!(head, ExprNode::Const { slot, .. } if *slot == c),
            "annotation head slot mismatch",
        )?;
        let name = crate::canonical(stores.slots.get(c)?.name)?;
        let arity = stores.expression_arrays.get(args)?.len;
        let mut annotation = false;
        for (keyword, count) in vlean_cert::inductive::BINDER_ANNOTATIONS {
            annotation |= arity == count && name == hash::name_str(&hash::name_anon(), keyword)?;
        }
        let strip = row.rule == "annotation-step";
        require(
            annotation == strip,
            "invalid binder annotation arity or name",
        )?;
        if strip {
            let inner = n("inner");
            require(inner < e, "annotation did not descend into the expression")?;
            self.premise(Fact::Get(args, 0, inner))?;
            self.premise(Fact::Annotation(inner, n("out")))?;
        }
        Ok(())
    }
}
