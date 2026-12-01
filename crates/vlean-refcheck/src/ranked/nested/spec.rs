use super::*;

/// The sorted, duplicate-free axiom-set identifiers whose union is an accumulated block axiom
/// set. Each `NestedCtorSpec`, `NestedBlockSpec`, and `NestedRoot` fact carries one
/// (`docs/rules.md` section 9.3); the reference checker keeps it next to the fact.
pub(in crate::ranked) type AxiomList = Vec<Id>;

fn merge(left: &[Id], right: &[Id]) -> AxiomList {
    let mut ids: AxiomList = left.iter().chain(right).copied().collect();
    ids.sort_unstable();
    ids.dedup();
    ids
}

impl Replay<'_, '_> {
    /// The block-relative axiom collection of `ty`: the axiom sets of the external constants
    /// it mentions (references to the block's own types contribute nothing).
    fn block_axioms(&self, block: Id, ty: Id) -> Result<AxiomList> {
        let own = super::publish::entries(self.stores, block)?
            .into_iter()
            .collect::<FxHashSet<_>>();
        Ok(merge(&self.block_external_axioms(vec![ty], &own)?, &[]))
    }

    fn spec_axioms(&self, fact: &Fact) -> Result<&AxiomList> {
        self.facts
            .spec_axioms
            .get(fact)
            .ok_or_else(|| Error("nested specification fact without an axiom set".into()))
    }

    pub(in crate::ranked) fn nested_spec(
        &self,
        form: &str,
        hashes: &mut Digests<'_>,
    ) -> Result<(Fact, AxiomList)> {
        let n = |key| self.n(key);
        let context = self.nested_block_context();
        let [block, _, _, public_ctors, levels, np, ..] = context;
        let group = |i, offset, digest: hash::Digest| {
            Fact::NestedBlockSpec(context, [i, offset], hash::to_u32s(&digest))
        };
        let digest = |key| crate::digest_field(&self.row.fields, key);
        let len = |id| self.stores.expression_arrays.get(id).map(|a| a.len);
        match form {
            "nil" => Ok((
                group(
                    0,
                    0,
                    hash::hash_tagged(
                        hash::tag::ADDR_BLOCK,
                        &[self.stores.level_arrays.get(levels)?.len, np, len(block)?],
                        &[],
                    )?,
                ),
                Vec::new(),
            )),
            "ctor-nil" | "ctor-step" => {
                let [i, offset, parent, entry, member] =
                    ["i", "offset", "parent", "entry", "member"].map(n);
                self.structural
                    .premise(StructuralFact::Get(block, i, entry))?;
                self.check_const_entry(entry, parent)?;
                let slot = self.stores.slots.get(member)?;
                require(
                    slot.role != SlotRole::Imported,
                    "nested block member must be admitted locally",
                )?;
                let relative = digest("relative")?;
                require(
                    hashes.block_expr(self.stores, block, slot.ty)? == relative,
                    "wrong block-relative digest in nested specification",
                )?;
                let name = canonical(slot.name)?;
                let own = self.block_axioms(block, slot.ty)?;
                if form == "ctor-nil" {
                    require(
                        parent == member && slot.kind == SlotKind::Inductive,
                        "wrong inductive in nested specification",
                    )?;
                    let chain =
                        hash::hash_tagged(hash::tag::IND_SPEC, &[n("nctors")], &[name, relative])?;
                    Ok((
                        Fact::NestedCtorSpec(
                            context,
                            [i, offset, n("nctors"), 0],
                            hash::to_u32s(&chain),
                        ),
                        own,
                    ))
                } else {
                    let [j, ctor_entry] = ["j", "ctor_entry"].map(n);
                    let previous = digest("previous")?;
                    let prior = Fact::NestedCtorSpec(
                        context,
                        [i, offset, n("nctors"), j],
                        hash::to_u32s(&previous),
                    );
                    self.premise(0, prior)?;
                    let prior = self.spec_axioms(&prior)?;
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
                    Ok((
                        Fact::NestedCtorSpec(
                            context,
                            [i, offset, n("nctors"), j + 1],
                            hash::to_u32s(&chain),
                        ),
                        merge(prior, &own),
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
                let previous = group(i, offset, prior);
                self.premise(0, previous)?;
                self.premise(1, Fact::NestedScan(context, [i, before, offset, offset]))?;
                let next = offset + nctors;
                self.premise(2, Fact::NestedScan(context, [i + 1, after, next, next]))?;
                let ctors = Fact::NestedCtorSpec(
                    context,
                    [i, offset, n("nctors"), nctors],
                    hash::to_u32s(&ctor_spec),
                );
                self.premise(3, ctors)?;
                let chain = hash::compress(&prior, &ctor_spec);
                let axioms = merge(self.spec_axioms(&previous)?, self.spec_axioms(&ctors)?);
                Ok((group(i + 1, next, chain), axioms))
            }
            "root" => {
                let chain = digest("chain")?;
                let count = len(block)?;
                self.premise(0, Fact::NestedCompiled(context))?;
                let complete = group(count, len(public_ctors)?, chain);
                self.premise(1, complete)?;
                Ok((
                    Fact::NestedRoot(context, hash::to_u32s(&chain)),
                    self.spec_axioms(&complete)?.clone(),
                ))
            }
            _ => unreachable!(),
        }
    }
}
