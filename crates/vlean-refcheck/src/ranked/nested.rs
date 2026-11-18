use super::*;

mod expand;
mod group;
mod map;
mod publish;
mod recursor;
mod restore;
mod scan;
mod spec;

pub(crate) use publish::{seed as seed_publication, Link, Seeds};
pub(super) use spec::AxiomList;

impl Replay<'_, '_> {
    pub(super) fn nested_copy(&self, ctor: bool) -> Result<Fact> {
        use StructuralFact::{
            ArrayReverse, BlockType, ClosePi, CtorOf, Inst, LInstS, LocalsAfter, PiTail,
        };
        let n = |key| self.n(key);
        let root = hash::to_u32s(&crate::digest_field(&self.row.fields, "root")?);
        let [ind, u, np, count, i, ty, levels, args, params, shifted, tail, instance, out] = [
            "c", "u", "np", "count", "i", "t", "us", "args", "params", "shifted", "tail",
            "instance", "out",
        ]
        .map(n);
        self.structural
            .premise(BlockType(root, [u, np, count, i, ind]))?;
        let source = if ctor {
            let ctor = n("k");
            self.structural.premise(CtorOf(ctor, ind, n("j")))?;
            ctor
        } else {
            ind
        };
        self.premise(0, Fact::ConstType(source, u, ty))?;
        require(
            self.stores.level_arrays.get(levels)?.len == u
                && self.stores.expression_arrays.get(args)?.len == np,
            "nested specialization has the wrong number of levels or arguments",
        )?;
        let reversed = n("reversed");
        // Universe instantiation simplifies `max` and `imax` as Lean's kernel does; every
        // simplification is a semantic identity (`docs/rules.md` section 3.10).
        for fact in [
            LInstS(ty, levels, shifted),
            PiTail(shifted, np, tail),
            ArrayReverse(args, reversed),
            Inst(tail, reversed, 0, instance),
            LocalsAfter(params, 0),
            ClosePi(instance, params, out),
        ] {
            self.structural.premise(fact)?;
        }
        Ok(Fact::NestedCopy([ind, source, levels, args, params, out]))
    }

    pub(super) fn nested_miss(&self, constant: bool) -> Result<Fact> {
        let [e, head, args, block] = ["e", "head", "args", "block"].map(|key| self.n(key));
        self.nested_spine(e, head, args)?;
        match self.stores.expressions.get(head)?.node {
            ExprNode::Const { slot, .. } if constant => {
                require(slot == self.n("c"), "wrong nested application head slot")?;
                if self.stores.slots.get(slot)?.kind == SlotKind::Inductive {
                    self.structural
                        .premise(StructuralFact::Member(slot, block, 1))?;
                }
            }
            ExprNode::Const { .. } => return Err(Error("expected a nonconstant head".into())),
            _ => require(!constant, "expected a constant head")?,
        }
        Ok(Fact::NestedMiss(e, block))
    }

    pub(super) fn nested_site(&self, rule: &str) -> Result<Fact> {
        let [e, head, all, block, container, np, ni, nctors, is_rec] = [
            "e", "head", "all", "block", "c", "np", "ni", "nctors", "is_rec",
        ]
        .map(|key| self.n(key));
        self.nested_spine(e, head, all)?;
        let ExprNode::Const { slot, levels } = self.stores.expressions.get(head)?.node else {
            return Err(Error(
                "expected a nested application with a constant head".into(),
            ));
        };
        require(slot == container, "wrong nested container slot")?;
        self.structural
            .premise(StructuralFact::Member(container, block, 0))?;
        self.premise(0, Fact::IndData(container, [np, ni, nctors, is_rec]))?;
        if rule == "nested-site-short" {
            require(
                self.stores.expression_arrays.get(all)?.len < np,
                "nested application is supplied with all parameters",
            )?;
            return Ok(Fact::NestedMiss(e, block));
        }
        let (params, indices) = (self.n("params"), self.n("indices"));
        let parameters = self.stores.expression_arrays.get(params)?;
        require(
            parameters.len == np,
            "wrong nested application parameter count",
        )?;
        self.structural
            .premise(StructuralFact::Concat(params, indices, all))?;
        let hit = rule == "nested-site-replace";
        self.structural
            .premise(StructuralFact::ArrayOccurs(params, block, u64::from(hit)))?;
        if hit {
            require(
                parameters.lbr == 0,
                "nested parameters contain loose bound variables",
            )?;
            Ok(Fact::NestedSite([
                e, block, container, levels, params, indices,
            ]))
        } else {
            Ok(Fact::NestedMiss(e, block))
        }
    }

    fn nested_spine(&self, e: Id, head: Id, args: Id) -> Result<()> {
        require(
            matches!(self.stores.expressions.get(e)?.node, ExprNode::App { .. }),
            "nested site must be an application",
        )?;
        self.structural
            .premise(StructuralFact::Spine(e, head, args))
    }
}
