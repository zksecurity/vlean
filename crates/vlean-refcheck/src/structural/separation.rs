use super::*;

impl Structural {
    pub(crate) fn locals_absent(&self, stores: &Stores<'_>, locals: Id, xs: Id) -> Result<()> {
        if stores.expression_arrays.get(locals)?.len != 0
            && stores.expression_arrays.get(xs)?.len != 0
        {
            self.premise(Fact::LocalsArrayAbsent(locals, xs))?;
        }
        Ok(())
    }

    pub(super) fn check_local_absence(
        &self,
        row: &RuleInstance,
        stores: &Stores<'_>,
    ) -> Result<()> {
        use Fact::*;
        let n = |key| number(&row.fields, key);
        let array = |id| stores.expression_arrays.get(id);
        let expr = |id| stores.expressions.get(id);
        let need = |fact| self.premise(fact);
        match row.rule.as_str() {
            "local-absent" => {
                let d = n("d");
                let node = expr(n("e"))?;
                if node.fvb <= d {
                    return Ok(());
                }
                let child = |id| need(LocalAbsent(d, id));
                match node.node {
                    ExprNode::Fvar { level, .. } => {
                        require(level != d, "recursive field occurs in walked telescope")
                    }
                    ExprNode::App { function, argument } => {
                        child(function)?;
                        child(argument)
                    }
                    ExprNode::Lam { domain, body } | ExprNode::Pi { domain, body } => {
                        child(domain)?;
                        child(body)
                    }
                    ExprNode::Let { ty, value, body } => {
                        child(ty)?;
                        child(value)?;
                        child(body)
                    }
                    ExprNode::Proj { target, .. } => child(target),
                    _ => Ok(()),
                }
            }
            "local-array-absent" => {
                let d = n("d");
                if let ArrayNode::Snoc { prefix, entry } = array(n("xs"))?.node {
                    need(LocalArrayAbsent(d, prefix))?;
                    need(LocalAbsent(d, entry))?;
                }
                Ok(())
            }
            "locals-array-absent" => {
                let xs = n("xs");
                if let ArrayNode::Snoc { prefix, entry } = array(n("locals"))?.node {
                    let ExprNode::Fvar { level, .. } = expr(entry)?.node else {
                        return Err(Error("separation expects a recursive field local".into()));
                    };
                    need(LocalsArrayAbsent(prefix, xs))?;
                    need(LocalArrayAbsent(level, xs))?;
                }
                Ok(())
            }
            _ => unreachable!("local absence rule"),
        }
    }
}
