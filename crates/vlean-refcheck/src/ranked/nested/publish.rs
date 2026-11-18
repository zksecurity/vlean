use super::*;

pub(in crate::ranked) struct Publication {
    slots: Vec<(Id, hash::Digest, Interface)>,
    rules: Vec<(Id, u64, hash::Digest)>,
    external_axioms: Vec<Id>,
    generated_axioms: Vec<Id>,
    ax: Id,
}

enum Interface {
    Inductive([u64; 4]),
    Constructor(u64, u64),
    Recursor(u64, u64),
}

fn entries(stores: &Stores<'_>, mut array: Id) -> Result<Vec<Id>> {
    let mut slots = Vec::new();
    while let ArrayNode::Snoc { prefix, entry } = stores.expression_arrays.get(array)?.node {
        let ExprNode::Const { slot, .. } = stores.expressions.get(entry)?.node else {
            return Err(Error("nested member array contains a nonconstant".into()));
        };
        slots.push(slot);
        array = prefix;
    }
    slots.reverse();
    Ok(slots)
}

impl Facts {
    pub fn index_nested_publication(&mut self, row: &RuleInstance, rank: u64) -> Result<()> {
        let n = |key| number(&row.fields, key);
        let key = (n("block"), rank, n("i"));
        let previous = if row.rule == "nested-publish-member" {
            self.nested_members.insert(key, row.clone())
        } else {
            self.nested_rules
                .insert((key.0, key.1, key.2, n("j")), row.clone())
        };
        require(previous.is_none(), "duplicate nested publication position")
    }

    pub fn seed_nested_publication(
        &self,
        stores: &Stores<'_>,
        hashes: &mut Digests<'_>,
        row: &RuleInstance,
    ) -> Result<()> {
        let n = |key| number(&row.fields, key);
        let owner = n("block");
        let rank = row.rank.expect("ranked nested block");
        let root = crate::digest_field(&row.fields, "root")?;
        let ctors = entries(stores, n("public_ctors"))?;
        let mut offset = 0usize;
        for (i, slot) in entries(stores, owner)?.into_iter().enumerate() {
            let i = i as u64;
            hashes.seed_nested_member(stores, slot, &root, hash::role::INDUCTIVE, i, 0)?;
            let member = self
                .nested_members
                .get(&(owner, rank, i))
                .ok_or_else(|| Error("missing original nested member".into()))?;
            let count = number(&member.fields, "nctors") as usize;
            let end = offset + count;
            let group = ctors
                .get(offset..end)
                .ok_or_else(|| Error("invalid public constructor segment".into()))?;
            for (j, &ctor) in group.iter().enumerate() {
                hashes.seed_nested_member(
                    stores,
                    ctor,
                    &root,
                    hash::role::CONSTRUCTOR,
                    i,
                    j as u64,
                )?;
            }
            offset = end;
        }
        require(
            offset == ctors.len(),
            "nested specification omits a public constructor",
        )?;
        for (i, rec) in entries(stores, n("public_recs"))?.into_iter().enumerate() {
            hashes.seed_nested_member(stores, rec, &root, hash::role::RECURSOR, i as u64, 0)?;
        }
        Ok(())
    }

    pub(in crate::ranked) fn finish_nested(
        &mut self,
        publication: Publication,
        rank: u64,
        stores: &mut Stores<'_>,
        hashes: &mut Digests<'_>,
    ) -> Result<()> {
        let expected = stores.axioms.get(publication.ax)?.digest;
        let inferred = stores.axiom_union(&publication.external_axioms, None)?;
        require(
            hash::to_u32s(&inferred) == expected,
            "nested block axiom set mismatch",
        )?;
        let mut generated = publication.generated_axioms;
        generated.push(publication.ax);
        let included = stores.axiom_union(&generated, None)?;
        require(
            hash::to_u32s(&included) == expected,
            "restoration introduced an undeclared axiom",
        )?;
        for (id, info, interface) in publication.slots {
            let slot = stores.slots.get(id)?;
            require(
                slot.role == (SlotRole::Admitted { rank })
                    && stores.axioms.get(slot.ax)?.digest == expected,
                "nested member slot has the wrong rank or axiom set",
            )?;
            hashes.finish_nested_member(stores, id, info)?;
            self.judgments
                .insert((Fact::ConstType(id, slot.u, slot.ty), rank));
            self.judgments.insert((Fact::Admitted(id), rank));
            match interface {
                Interface::Inductive(data) => self.inductive(id, data, rank),
                Interface::Constructor(np, fields) => self.constructor(id, np, fields, rank),
                Interface::Recursor(prefix, ni) => self.recursor(id, prefix, ni, rank),
            }
        }
        for (rec, index, digest) in publication.rules {
            self.rec_item(rec, index, digest);
        }
        Ok(())
    }
}

impl Replay<'_, '_> {
    pub(in crate::ranked) fn nested_publication(
        &self,
        hashes: &mut Digests<'_>,
    ) -> Result<Publication> {
        let n = |key| self.n(key);
        let context = self.nested_block_context();
        let restore = self.nested_restore_context();
        let meta = [
            "shadow_recs",
            "public_recs",
            "u",
            "count",
            "nminors",
            "is_rec",
            "large",
        ]
        .map(n);
        let [_, public_recs, u, count, nminors, is_rec, large] = meta;
        let [block, _, templates, public_ctors, _, np, _, _, _] = context;
        let [private, hidden, first, ax] = ["private_rank", "hidden", "first", "ax"].map(n);
        let complete = [
            meta[0],
            public_recs,
            u,
            count,
            nminors,
            is_rec,
            large,
            private,
            hidden,
        ];
        let root = crate::digest_field(&self.row.fields, "root")?;
        require(
            private < first
                && self.premise_rank(0) < first
                && self.facts.spans.contains(&(block, first, self.rank)),
            "nested block has an invalid public admission interval",
        )?;
        self.premise(0, Fact::NestedMaps(context, restore, meta, private, hidden))?;
        self.premise(1, Fact::NestedRoot(context, hash::to_u32s(&root)))?;
        self.premise(2, Fact::NestedTemplatesChecked(templates, hidden))?;
        let types = entries(self.stores, block)?;
        let ctors = entries(self.stores, public_ctors)?;
        let recs = entries(self.stores, public_recs)?;
        let mut result = Publication {
            slots: Vec::new(),
            rules: Vec::new(),
            external_axioms: Vec::new(),
            generated_axioms: Vec::new(),
            ax,
        };
        let mut names = FxHashSet::default();
        let mut public_types = Vec::new();
        for &id in types.iter().chain(&ctors).chain(&recs) {
            let slot = self.stores.slots.get(id)?;
            require(
                names.insert(slot.name),
                "duplicate name in the public nested block",
            )?;
            self.structural
                .premise(StructuralFact::ScopeClear(slot.ty, hidden))?;
        }
        let mut ctor_offset = 0usize;
        let first_id = *types
            .first()
            .ok_or_else(|| Error("empty original nested block".into()))?;
        let first_type = self.stores.slots.get(first_id)?;
        let mut total = 0;
        for (i, r) in recs.into_iter().enumerate() {
            let i = i as u64;
            let row = self
                .facts
                .nested_members
                .get(&(block, self.rank, i))
                .ok_or_else(|| Error("missing nested recursor publication".into()))?;
            let member = |key| number(&row.fields, key);
            let (ni, nctors) = (member("ni"), member("nctors"));
            require(
                member("r") == r,
                "nested recursor publication is out of order",
            )?;
            self.nested_public_premise(
                row,
                Fact::NestedRecType(context, restore, complete, [i, r, ni, nctors]),
            )?;
            total += nctors;
            require(
                total <= nminors,
                "nested rule count exceeds the private minor count",
            )?;
            let slot = self.stores.slots.get(r)?;
            let source = types.get(i as usize).copied();
            let name = if let Some(c) = source {
                let original = self.stores.slots.get(c)?;
                require(
                    self.facts
                        .judgments
                        .contains(&(Fact::FamilyType(block, c, self.rank), first)),
                    "missing staged public inductive type formation",
                )?;
                let ty = hashes.expr(self.stores, original.ty)?;
                let info = hash::inductive_info(u, np, ni, nctors, is_rec == 1, &ty)?;
                result
                    .slots
                    .push((c, info, Interface::Inductive([np, ni, nctors, is_rec])));
                public_types.push(original.ty);
                hash::name_str(&canonical(original.name)?, "rec")?
            } else {
                let suffix = format!("rec_{}", i - types.len() as u64 + 1);
                hash::name_str(&canonical(first_type.name)?, &suffix)?
            };
            require(
                canonical(slot.name)? == name,
                "incorrect public nested recursor name",
            )?;
            let mut rules = Vec::new();
            for j in 0..nctors {
                let row = self
                    .facts
                    .nested_rules
                    .get(&(block, self.rank, i, j))
                    .ok_or_else(|| Error("missing restored nested rule publication".into()))?;
                let rule = |key| number(&row.fields, key);
                let [ctor, fields, rhs] = ["source", "nfields", "rhs"].map(rule);
                self.nested_public_premise(
                    row,
                    Fact::NestedRecRule(context, restore, complete, [i, r, j, ctor, fields, rhs]),
                )?;
                let constructor = self.stores.slots.get(ctor)?;
                if source.is_some() {
                    require(
                        ctors.get(ctor_offset) == Some(&ctor),
                        "nested constructor publication is out of order",
                    )?;
                    ctor_offset += 1;
                    let ty = hashes.expr(self.stores, constructor.ty)?;
                    let info = hash::constructor_info(u, np, fields, &ty)?;
                    result
                        .slots
                        .push((ctor, info, Interface::Constructor(np, fields)));
                    public_types.push(constructor.ty);
                }
                let opened = hash::RecRule {
                    ctor: hashes.address(self.stores, ctor)?,
                    nfields: fields,
                    rhs: hashes.expr(self.stores, rhs)?,
                };
                result.rules.push((r, j, hash::rec_rule(&opened)?));
                rules.push(opened);
                result
                    .generated_axioms
                    .push(self.stores.expressions.get(rhs)?.ax);
            }
            let info = hash::recursor_info(&hash::RecursorInfo {
                u: slot.u,
                num_params: np,
                num_indices: ni,
                num_motives: count,
                num_minors: nminors,
                k: false,
                ty: hashes.expr(self.stores, slot.ty)?,
                rules,
            })?;
            result
                .slots
                .push((r, info, Interface::Recursor(np + count + nminors, ni)));
            result
                .generated_axioms
                .push(self.stores.expressions.get(slot.ty)?.ax);
        }
        require(
            total == nminors && ctor_offset == ctors.len(),
            "nested publication is incomplete",
        )?;
        result.external_axioms =
            self.block_external_axioms(public_types, &types.into_iter().collect())?;
        Ok(result)
    }

    fn nested_public_premise(&self, row: &RuleInstance, fact: Fact) -> Result<()> {
        let rank = number(&row.fields, "premise_0_rank");
        require(
            rank < self.rank && self.facts.judgments.contains(&(fact, rank)),
            "missing checked recursor restoration at nested publication",
        )
    }
}
