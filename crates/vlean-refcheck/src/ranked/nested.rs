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
            let parent = self.stores.slots.get(ind)?;
            let slot = self.stores.slots.get(ctor)?;
            let owner = canonical(parent.name)?;
            let suffix = match slot.name_components.last() {
                Some(vlean_cert::NameComponent::Num(n)) => hash::name_num(&owner, n)?,
                Some(vlean_cert::NameComponent::Str(s))
                    if !(s.contains('_') && s.ends_with(|c: char| c.is_ascii_digit())) =>
                {
                    hash::name_str(&owner, s)?
                }
                _ => {
                    return Err(Error(
                        "nested constructor requires an unambiguous child name".into(),
                    ))
                }
            };
            require(
                hash::to_u32s(&suffix) == slot.name,
                "nested constructor name has another parent",
            )?;
            let (vlean_cert::Field::Digests(member), vlean_cert::Field::Digests(specs)) =
                (&self.row.fields["member"], &self.row.fields["specs"])
            else {
                return Err(Error("invalid nested constructor opening".into()));
            };
            let (ty, pairs) = member
                .split_first()
                .ok_or_else(|| Error("empty member opening".into()))?;
            let (pairs, rest) = pairs.as_chunks::<2>();
            require(
                rest.is_empty()
                    && pairs
                        .get(n("j") as usize)
                        .is_some_and(|p| p[0] == slot.name),
                "wrong nested constructor at index",
            )?;
            let mut digest = hash::hash_tagged(
                hash::tag::IND_SPEC,
                &[pairs.len() as u64],
                &[owner, canonical(*ty)?],
            )?;
            for &[name, ty] in pairs {
                digest =
                    hash::compress(&hash::compress(&digest, &canonical(name)?), &canonical(ty)?);
            }
            require(
                specs.len() as u64 == count
                    && specs.get(i as usize) == Some(&hash::to_u32s(&digest)),
                "wrong nested member specification",
            )?;
            let specs = specs
                .iter()
                .copied()
                .map(canonical)
                .collect::<Result<Vec<_>>>()?;
            require(
                hash::to_u32s(&hash::block_address_from_specs(u, np, &specs)?) == root,
                "wrong nested container root",
            )?;
            self.structural.premise(CtorOf(ctor, ind, n("j")))?;
            ctor
        } else {
            ind
        };
        require(
            !self.stores.slots.get(ind)?.role.is_private()
                && !self.stores.slots.get(source)?.role.is_private(),
            "nested copy requires a public source",
        )?;
        self.stores.public_expression(out)?;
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
        require(
            !self.stores.slots.get(container)?.role.is_private(),
            "nested container must be public",
        )?;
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
