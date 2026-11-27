//! The public seal of a nested block in rule form (`docs/rules.md` section 9.3).
//!
//! `adm-nested-block` checks the block once and starts the outer publication chain. Each
//! `nested-publish-type` (original type and its recursor) or `nested-publish-aux` (auxiliary
//! recursor) row is one outer step and starts the inner chain of its recursor's rules. Each
//! `nested-publish-ctor` (rule of an original recursor, publishing the constructor) or
//! `nested-publish-rule` (rule of an auxiliary recursor) row is one inner step. All of them have
//! the seal's rank; their only same-rank premises are the chain links, which have fixed
//! multiplicity: every provided link must be consumed exactly once and every consumed link
//! provided exactly once (`Facts::finish_links`). So every row that publishes a fact lies on a
//! chain that starts and ends at a valid seal of the same context.
use super::*;

/// The checked context of a nested seal: the `NestedMaps` message, the public interval's first
/// rank, the block's axiom set, the block address, and the seal's rank.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub(crate) struct Seal {
    block: [u64; 9],
    restore: [u64; 8],
    complete: [u64; 9],
    first: u64,
    ax: Id,
    root: vlean_cert::Digest,
    rank: u64,
}

/// A same-rank chain link of the nested publication, consumed exactly once.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub(crate) enum Link {
    /// `NestedOuter(C, i, offset, total, spec)`: recursors `0..i` are published, the
    /// constructors of the published original types end at `offset`, their rules number
    /// `total`, and `spec` is the specification chain of the published original types.
    Outer(Seal, [u64; 3], vlean_cert::Digest),
    /// `NestedInner(C, i, j, offset, chain)`: rules `0..j` of recursor `i` are published and
    /// `chain` is the recursor's type digest folded with their rule digests.
    Inner(Seal, [u64; 3], vlean_cert::Digest),
}

pub(in crate::ranked) enum Interface {
    Inductive([u64; 4]),
    Constructor(u64, u64),
    Recursor(u64, u64),
}

/// What one publication row concludes, applied by `Facts::finish_publication`.
pub(in crate::ranked) struct Publication {
    pub block: Id,
    pub first: u64,
    pub ax: Id,
    pub given: Vec<Link>,
    pub needed: Vec<Link>,
    /// Published members: slot, info digest, and the interface fact.
    pub members: Vec<(Id, hash::Digest, Interface)>,
    /// Recursor rule items `(recursor, index, rule digest)`.
    pub items: Vec<(Id, u64, hash::Digest)>,
    /// Published types and restored terms, whose axioms must lie within the block's set.
    pub within: Vec<Id>,
    /// At the seal, the specification's accumulated axiom set.
    pub block_axioms: Option<AxiomList>,
}

pub(in crate::ranked) fn entries(stores: &Stores<'_>, mut array: Id) -> Result<Vec<Id>> {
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

/// What the pre-pass reads to seed the addresses of a nested block's members.
#[derive(Default)]
pub(crate) struct Seeds {
    /// `nested-spec-root`: the block address of the original types and constructors.
    pub root: Option<hash::Digest>,
    /// `nested-map-seal`: the public constructor and recursor arrays.
    pub arrays: Option<(Id, Id)>,
    /// `nested-spec-member`: each original type's constructor segment `(i, offset, count)`.
    pub segments: Vec<(u64, u64, u64)>,
}

/// Seed the addresses of a nested block's members before replay: type `i` from the block array,
/// recursor `i` from the public recursor array, and constructor `j` of type `i` from its
/// segment. Every input is unverified here: replay checks each published slot's address against
/// the root that the seal authenticates through `NestedRoot` and against the publication row's
/// checked position. A member that is never published never reaches a constant fact or an
/// export. The circuit's slot address column is likewise a claim checked by the publishing row
/// (`docs/rules.md` section 9.3).
pub(crate) fn seed(
    stores: &Stores<'_>,
    hashes: &mut Digests<'_>,
    block: Id,
    seeds: &Seeds,
) -> Result<()> {
    let (Some(root), Some((public_ctors, public_recs))) = (seeds.root, seeds.arrays) else {
        return Ok(());
    };
    for (i, slot) in entries(stores, block)?.into_iter().enumerate() {
        hashes.seed_nested_member(stores, slot, &root, hash::role::INDUCTIVE, i as u64, 0)?;
    }
    for (i, slot) in entries(stores, public_recs)?.into_iter().enumerate() {
        hashes.seed_nested_member(stores, slot, &root, hash::role::RECURSOR, i as u64, 0)?;
    }
    let ctors = entries(stores, public_ctors)?;
    for &(i, offset, nctors) in &seeds.segments {
        for j in 0..nctors {
            if let Some(&slot) = ctors.get((offset + j) as usize) {
                hashes.seed_nested_member(stores, slot, &root, hash::role::CONSTRUCTOR, i, j)?;
            }
        }
    }
    Ok(())
}

impl Facts {
    pub(in crate::ranked) fn finish_publication(
        &mut self,
        publication: Publication,
        rank: u64,
        stores: &mut Stores<'_>,
        hashes: &mut Digests<'_>,
    ) -> Result<()> {
        let expected = stores.axioms.get(publication.ax)?.digest;
        if let Some(ids) = publication.block_axioms {
            let inferred = stores.axiom_union(&ids, None)?;
            require(
                hash::to_u32s(&inferred) == expected,
                "nested block axiom set mismatch",
            )?;
        }
        for e in publication.within {
            stores.public_expression(e)?;
            let ax = stores.expressions.get(e)?.ax;
            let included = stores.axiom_union(&[publication.ax, ax], None)?;
            require(
                hash::to_u32s(&included) == expected,
                "restoration introduced an undeclared axiom",
            )?;
        }
        for (id, info, interface) in publication.members {
            let slot = stores.slots.get(id)?;
            require(
                slot.role == (SlotRole::Admitted { rank })
                    && slot.value.is_none()
                    && stores.axioms.get(slot.ax)?.digest == expected,
                "nested member slot has the wrong rank or axiom set",
            )?;
            let previous = self.nested_names.insert((publication.block, slot.name), id);
            require(
                previous.is_none(),
                "duplicate name in the public nested block",
            )?;
            hashes.finish_nested_member(stores, id, info)?;
            self.judgments
                .insert((Fact::ConstType(id, slot.u, slot.ty), rank));
            self.judgments.insert((Fact::Admitted(id), rank));
            if matches!(
                interface,
                Interface::Constructor(..) | Interface::Recursor(..)
            ) {
                self.nested_stage_slots
                    .insert([publication.block, id, publication.first, rank]);
            }
            match interface {
                Interface::Inductive(data) => self.inductive(id, data, rank),
                Interface::Constructor(np, fields) => self.constructor(id, np, fields, rank),
                Interface::Recursor(prefix, ni) => self.recursor(id, prefix, ni, rank),
            }
        }
        for (rec, index, digest) in publication.items {
            self.rec_item(rec, index, digest);
        }
        for link in publication.given {
            *self.links.entry(link).or_default() += 1;
        }
        for link in publication.needed {
            *self.links.entry(link).or_default() -= 1;
        }
        Ok(())
    }

    /// Fixed multiplicity of the same-rank publication chains: every link that a row provides
    /// is consumed by exactly one row, and every consumed link is provided exactly once.
    pub fn finish_links(&self) -> Result<()> {
        require(
            self.private_families.is_empty(),
            "private family has no consuming nested admission",
        )?;
        let mut unbalanced: Vec<_> = self.links.iter().filter(|(_, &n)| n != 0).collect();
        unbalanced.sort_by_key(|(link, _)| match link {
            Link::Outer(seal, [i, ..], _) => (seal.rank, *i, 0, 0),
            Link::Inner(seal, [i, j, _], _) => (seal.rank, *i, 1, *j),
        });
        match unbalanced.first() {
            None => require(
                self.nested_stage_uses.is_subset(&self.nested_stage_slots),
                "staged nested slot has no matching publication",
            ),
            Some((link, &count)) => {
                let (chain, position) = match link {
                    Link::Outer(_, [i, ..], _) => ("outer", format!("recursor {i}")),
                    Link::Inner(_, [i, j, _], _) => ("inner", format!("recursor {i} rule {j}")),
                };
                let side = if count > 0 {
                    "provided but not consumed"
                } else {
                    "consumed but not provided"
                };
                Err(Error(format!(
                    "unbalanced nested publication chain: {chain} link at {position} is {side}"
                )))
            }
        }
    }
}

impl Replay<'_, '_> {
    fn nested_seal_context(&self) -> Result<Seal> {
        let n = |key| self.n(key);
        let [private, hidden] = ["private_rank", "hidden"].map(n);
        let complete = [
            "shadow_recs",
            "public_recs",
            "u",
            "count",
            "nminors",
            "is_rec",
            "large",
        ]
        .map(n);
        Ok(Seal {
            block: self.nested_block_context(),
            restore: self.nested_restore_context(),
            complete: [
                complete[0],
                complete[1],
                complete[2],
                complete[3],
                complete[4],
                complete[5],
                complete[6],
                private,
                hidden,
            ],
            first: n("first"),
            ax: n("ax"),
            root: hash::to_u32s(&crate::digest_field(&self.row.fields, "root")?),
            rank: self.rank,
        })
    }

    fn maps_fact(seal: &Seal) -> Fact {
        let c = seal.complete;
        Fact::NestedMaps(
            seal.block,
            seal.restore,
            [c[0], c[1], c[2], c[3], c[4], c[5], c[6]],
            c[7],
            c[8],
        )
    }

    /// The array entry at `index` is the constant `slot` with an empty universe array.
    fn nested_entry(&self, array: Id, index: u64, entry: Id, slot: Id) -> Result<()> {
        self.structural
            .premise(StructuralFact::Get(array, index, entry))?;
        match self.stores.expressions.get(entry)?.node {
            ExprNode::Const {
                slot: actual,
                levels,
            } if actual == slot && self.stores.level_arrays.get(levels)?.len == 0 => Ok(()),
            _ => Err(Error("incorrect public nested block entry".into())),
        }
    }

    fn check_member_address(
        &self,
        hashes: &mut Digests<'_>,
        seal: &Seal,
        id: Id,
        [role, i, j]: [u64; 3],
    ) -> Result<hash::Digest> {
        let address = hashes.address(self.stores, id)?;
        require(
            address
                == hash::member_address(
                    &hashes.bound_root(seal.rank, hash::from_u32s(seal.root)),
                    role,
                    i,
                    j,
                )?,
            "nested member address does not match its position in the sealed block",
        )?;
        Ok(address)
    }

    pub(in crate::ranked) fn nested_seal(&self) -> Result<Publication> {
        let seal = self.nested_seal_context()?;
        let n = |key| self.n(key);
        let [block, _, templates, public_ctors, levels, np, ..] = seal.block;
        let [private, hidden] = [seal.complete[7], seal.complete[8]];
        let (first, count, nminors) = (seal.first, seal.complete[3], seal.complete[4]);
        require(
            private < first
                && self.premise_rank(0) < first
                && self.facts.spans.contains(&(block, first, self.rank)),
            "nested block has an invalid public admission interval",
        )?;
        self.premise(0, Self::maps_fact(&seal))?;
        let root = Fact::NestedRoot(seal.block, seal.root);
        self.premise(1, root)?;
        self.premise(2, Fact::NestedTemplatesChecked(templates, hidden))?;
        let block_axioms =
            self.facts.spec_axioms.get(&root).cloned().ok_or_else(|| {
                Error("nested block address without an accumulated axiom set".into())
            })?;
        let ctors = self.stores.expression_arrays.get(public_ctors)?.len;
        // The publication chain folds the specification chain that the block address hashes.
        let chain = crate::digest_field(&self.row.fields, "chain")?;
        let types = self.stores.expression_arrays.get(block)?.len;
        let u = self.stores.level_arrays.get(levels)?.len;
        require(
            chain == hash::from_u32s(seal.root),
            "nested publication chain does not hash to the block root",
        )?;
        Ok(Publication {
            block,
            first: seal.first,
            ax: n("ax"),
            given: vec![Link::Outer(
                seal,
                [0, 0, 0],
                hash::to_u32s(&hash::hash_tagged(
                    hash::tag::ADDR_BLOCK,
                    &[u, np, types],
                    &[],
                )?),
            )],
            needed: vec![Link::Outer(
                seal,
                [count, ctors, nminors],
                hash::to_u32s(&chain),
            )],
            members: Vec::new(),
            items: Vec::new(),
            within: Vec::new(),
            block_axioms: Some(block_axioms),
        })
    }

    pub(in crate::ranked) fn nested_stage(&self) -> Result<(Fact, [u64; 4])> {
        let [block, id, first, last] = ["block", "c", "first", "last"].map(|key| self.n(key));
        let slot = self.stores.slots.get(id)?;
        require(
            first < self.rank
                && self.rank < last
                && slot.role == (SlotRole::Admitted { rank: last }),
            "invalid staged nested slot or rank",
        )?;
        Ok((
            Fact::ConstType(id, slot.u, slot.ty),
            [block, id, first, last],
        ))
    }

    pub(in crate::ranked) fn nested_publish(
        &self,
        form: &str,
        hashes: &mut Digests<'_>,
    ) -> Result<Publication> {
        let seal = self.nested_seal_context()?;
        let n = |key| self.n(key);
        let [block, _, _, public_ctors, _, np, ..] = seal.block;
        let [_, _, u, count, nminors, is_rec, _, _, hidden] = seal.complete;
        let original_types = self.stores.expression_arrays.get(block)?.len;
        let mut publication = Publication {
            block,
            first: seal.first,
            ax: seal.ax,
            given: Vec::new(),
            needed: Vec::new(),
            members: Vec::new(),
            items: Vec::new(),
            within: Vec::new(),
            block_axioms: None,
        };
        let maps = Self::maps_fact(&seal);
        let Fact::NestedMaps(context, restore, _, _, _) = maps else {
            unreachable!()
        };
        match form {
            "type" | "aux" => {
                let [i, offset, total, c, entry, r, ni, nctors] =
                    ["i", "offset", "total", "c", "entry", "r", "ni", "nctors"].map(n);
                let rules = hash::to_u32s(&crate::digest_field(&self.row.fields, "rules")?);
                let original = form == "type";
                if original {
                    require(
                        i < original_types,
                        "nested type publication is out of range",
                    )?;
                    self.nested_entry(block, i, entry, c)?;
                } else {
                    require(
                        original_types <= i,
                        "auxiliary nested recursor precedes an original type",
                    )?;
                    self.nested_entry(block, 0, entry, c)?;
                }
                self.premise(
                    0,
                    Fact::NestedRecType(context, restore, seal.complete, [i, r, ni, nctors]),
                )?;
                let next_offset = if original { offset + nctors } else { offset };
                let spec = crate::digest_field(&self.row.fields, "spec")?;
                let next_spec = if original {
                    // Type `i`'s constructors are the specification's at this offset.
                    let ctor_spec = crate::digest_field(&self.row.fields, "ctor_spec")?;
                    self.premise(
                        1,
                        Fact::NestedCtorSpec(
                            seal.block,
                            [i, offset, nctors, nctors],
                            hash::to_u32s(&ctor_spec),
                        ),
                    )?;
                    hash::compress(&spec, &ctor_spec)
                } else {
                    spec
                };
                publication.needed.push(Link::Outer(
                    seal,
                    [i, offset, total],
                    hash::to_u32s(&spec),
                ));
                publication.given.push(Link::Outer(
                    seal,
                    [i + 1, next_offset, total + nctors],
                    hash::to_u32s(&next_spec),
                ));
                let rec = self.stores.slots.get(r)?;
                self.premise(if original { 2 } else { 1 }, Fact::Check(rec.ty, n("S")))?;
                let rec_ty = hashes.expr(self.stores, rec.ty)?;
                let seed = hash::hash_tagged(
                    hash::tag::INFO_REC,
                    &[rec.u, np, ni, count, nminors, 0, nctors],
                    &[canonical(rec.name)?, rec_ty],
                )?;
                publication
                    .given
                    .push(Link::Inner(seal, [i, 0, offset], hash::to_u32s(&seed)));
                publication
                    .needed
                    .push(Link::Inner(seal, [i, nctors, offset], rules));

                let source = self.stores.slots.get(c)?;
                require(
                    source.role != SlotRole::Imported,
                    "nested block member must be admitted locally",
                )?;
                let source_name = canonical(source.name)?;
                let name = if original {
                    hash::name_str(&source_name, "rec")?
                } else {
                    let k = i - original_types + 1;
                    require(
                        k <= MAX_AUXILIARY_RECURSOR,
                        "auxiliary nested recursor index exceeds 99",
                    )?;
                    hash::name_str(&source_name, &format!("rec_{k}"))?
                };
                require(
                    canonical(rec.name)? == name,
                    "incorrect public nested recursor name",
                )?;
                let _ =
                    self.check_member_address(hashes, &seal, r, [hash::role::RECURSOR, i, 0])?;
                let info = hash::from_u32s(rules);
                publication
                    .members
                    .push((r, info, Interface::Recursor(np + count + nminors, ni)));
                publication.within.push(rec.ty);

                if original {
                    require(
                        source.kind == SlotKind::Inductive && source.u == u,
                        "invalid public nested inductive slot",
                    )?;
                    require(
                        self.facts
                            .judgments
                            .contains(&(Fact::FamilyType(block, c, self.rank), seal.first)),
                        "missing staged public inductive type formation",
                    )?;
                    self.structural
                        .premise(StructuralFact::ScopeClear(source.ty, hidden))?;
                    let _ =
                        self.check_member_address(hashes, &seal, c, [hash::role::INDUCTIVE, i, 0])?;
                    publication.within.push(source.ty);
                    let ty = hashes.expr(self.stores, source.ty)?;
                    let info = hash::inductive_info(
                        &canonical(source.name)?,
                        u,
                        np,
                        ni,
                        nctors,
                        is_rec == 1,
                        &ty,
                    )?;
                    publication.members.push((
                        c,
                        info,
                        Interface::Inductive([np, ni, nctors, is_rec]),
                    ));
                }
            }
            "ctor" | "rule" => {
                let [i, offset, j, r, k, nfields, rhs] =
                    ["i", "offset", "j", "r", "k", "nfields", "rhs"].map(n);
                let previous = crate::digest_field(&self.row.fields, "previous")?;
                self.premise(
                    0,
                    Fact::NestedRecRule(
                        context,
                        restore,
                        seal.complete,
                        [i, r, j, k, nfields, rhs],
                    ),
                )?;
                self.premise(1, Fact::Check(rhs, n("S")))?;
                let address = if form == "ctor" {
                    require(
                        i < original_types,
                        "nested constructor publication belongs to an auxiliary recursor",
                    )?;
                    self.nested_entry(public_ctors, offset + j, n("entry"), k)?;
                    let ctor = self.stores.slots.get(k)?;
                    self.premise(2, Fact::Check(ctor.ty, n("ctor_S")))?;
                    require(
                        ctor.kind == SlotKind::Constructor && ctor.u == u,
                        "invalid public nested constructor slot",
                    )?;
                    self.structural
                        .premise(StructuralFact::ScopeClear(ctor.ty, hidden))?;
                    let address = self.check_member_address(
                        hashes,
                        &seal,
                        k,
                        [hash::role::CONSTRUCTOR, i, j],
                    )?;
                    publication.within.push(ctor.ty);
                    let ty = hashes.expr(self.stores, ctor.ty)?;
                    publication.members.push((
                        k,
                        hash::constructor_info(&canonical(ctor.name)?, u, np, nfields, &ty)?,
                        Interface::Constructor(np, nfields),
                    ));
                    address
                } else {
                    require(
                        original_types <= i,
                        "auxiliary nested rule belongs to an original recursor",
                    )?;
                    hashes.address(self.stores, k)?
                };
                let rule = hash::rec_rule(&hash::RecRule {
                    ctor: address,
                    nfields,
                    rhs: hashes.expr(self.stores, rhs)?,
                })?;
                publication.items.push((r, j, rule));
                publication.within.push(rhs);
                publication.needed.push(Link::Inner(
                    seal,
                    [i, j, offset],
                    hash::to_u32s(&previous),
                ));
                publication.given.push(Link::Inner(
                    seal,
                    [i, j + 1, offset],
                    hash::to_u32s(&hash::compress(&previous, &rule)),
                ));
            }
            _ => unreachable!(),
        }
        Ok(publication)
    }
}

/// The largest auxiliary recursor index `k` of `I.rec_k` whose name the circuit spells: the
/// suffix `rec_k` must fit the inline name header (`docs/hashing.md` section 8).
pub(in crate::ranked) const MAX_AUXILIARY_RECURSOR: u64 = 99;
