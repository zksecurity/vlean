use super::*;

impl Replay<'_, '_> {
    pub(in crate::ranked) fn nested_spec(
        &self,
        form: &str,
        hashes: &mut Digests<'_>,
    ) -> Result<Fact> {
        let n = |key| self.n(key);
        let context = self.nested_block_context();
        let [block, _, _, public_ctors, levels, np, ..] = context;
        let group = |i, offset, digest: hash::Digest| {
            Fact::NestedBlockSpec(context, [i, offset], hash::to_u32s(&digest))
        };
        let digest = |key| crate::digest_field(&self.row.fields, key);
        let len = |id| self.stores.expression_arrays.get(id).map(|a| a.len);
        match form {
            "nil" => Ok(group(0, 0, hash::ZERO)),
            "ctor-nil" | "ctor-step" => {
                let [i, offset, parent, entry, member] =
                    ["i", "offset", "parent", "entry", "member"].map(n);
                self.structural
                    .premise(StructuralFact::Get(block, i, entry))?;
                self.check_const_entry(entry, parent)?;
                let slot = self.stores.slots.get(member)?;
                let relative = digest("relative")?;
                require(
                    hashes.block_expr(self.stores, block, slot.ty)? == relative,
                    "wrong block-relative digest in nested specification",
                )?;
                let name = canonical(slot.name)?;
                if form == "ctor-nil" {
                    require(
                        parent == member && slot.kind == SlotKind::Inductive,
                        "wrong inductive in nested specification",
                    )?;
                    let chain = hash::compress(&name, &relative);
                    Ok(Fact::NestedCtorSpec(
                        context,
                        [i, offset, 0],
                        hash::to_u32s(&chain),
                    ))
                } else {
                    let [j, ctor_entry] = ["j", "ctor_entry"].map(n);
                    let previous = digest("previous")?;
                    self.premise(
                        0,
                        Fact::NestedCtorSpec(context, [i, offset, j], hash::to_u32s(&previous)),
                    )?;
                    self.structural.premise(StructuralFact::Get(
                        public_ctors,
                        offset + j,
                        ctor_entry,
                    ))?;
                    self.check_const_entry(ctor_entry, member)?;
                    require(
                        slot.kind == SlotKind::Constructor,
                        "expected a public constructor in nested specification",
                    )?;
                    let chain = hash::compress(&hash::compress(&previous, &name), &relative);
                    Ok(Fact::NestedCtorSpec(
                        context,
                        [i, offset, j + 1],
                        hash::to_u32s(&chain),
                    ))
                }
            }
            "member" => {
                let [i, offset, nctors, before, after] =
                    ["i", "offset", "nctors", "before", "after"].map(n);
                require(
                    i < len(block)?,
                    "nested specification member is out of range",
                )?;
                let prior = digest("previous")?;
                let ctor_spec = digest("ctor_spec")?;
                self.premise(0, group(i, offset, prior))?;
                self.premise(1, Fact::NestedScan(context, [i, before, offset, offset]))?;
                let next = offset + nctors;
                self.premise(2, Fact::NestedScan(context, [i + 1, after, next, next]))?;
                self.premise(
                    3,
                    Fact::NestedCtorSpec(context, [i, offset, nctors], hash::to_u32s(&ctor_spec)),
                )?;
                let member = hash::hash_tagged(hash::tag::IND_SPEC, &[nctors], &[ctor_spec])?;
                let chain = if i == 0 {
                    member
                } else {
                    hash::compress(&prior, &member)
                };
                Ok(group(i + 1, next, chain))
            }
            "root" => {
                let chain = digest("chain")?;
                let count = len(block)?;
                let u = self.stores.level_arrays.get(levels)?.len;
                self.premise(0, Fact::NestedCompiled(context))?;
                self.premise(1, group(count, len(public_ctors)?, chain))?;
                let root = hash::block_address_from_chain(u, np, count, &chain)?;
                Ok(Fact::NestedRoot(context, hash::to_u32s(&root)))
            }
            _ => unreachable!(),
        }
    }
}
