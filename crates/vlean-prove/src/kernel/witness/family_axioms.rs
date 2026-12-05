use super::*;

pub(super) struct FamilyAxioms {
    pub group: Vec<Id>,
    pub members: Vec<Vec<Id>>,
}

/// The accumulated block axiom sets of a nested specification fold (`docs/rules.md` 9.3).
#[derive(Default)]
pub(super) struct NestedAxioms {
    /// `(i, j)`: type `i` and its first `j` constructors.
    pub ctors: FxHashMap<(u64, u64), Id>,
    /// `group[i]`: the types before `i` and all their constructors.
    pub group: Vec<Id>,
}

pub(super) fn array_slots(cert: &Certificate, mut array: Id) -> Result<Vec<Id>> {
    let mut slots = Vec::new();
    while let ArrayNode::Snoc { prefix, entry } =
        cert.stores.expression_arrays.rows[array as usize].node.node
    {
        let ExprNode::Const { slot, .. } =
            cert.stores.expressions.rows[(entry / 4) as usize].node.node
        else {
            return Err(eyre!("nested member array contains a nonconstant"));
        };
        slots.push(slot);
        array = prefix;
    }
    slots.reverse();
    Ok(slots)
}

impl Witness {
    pub(super) fn family_axioms(&mut self, cert: &Certificate, hashes: &Hashes<'_>) -> Result<()> {
        let mut ids: Vec<_> = self.sets.keys().copied().collect();
        ids.sort_unstable();
        let mut by_digest = FxHashMap::default();
        for id in ids {
            let set = &self.sets[&id];
            let entry = by_digest.entry(set.digest).or_insert(id);
            if self.sets[entry].opening.is_none() && set.opening.is_some() {
                *entry = id;
            }
        }
        let mut expressions: Vec<_> = hashes
            .values
            .keys()
            .filter_map(|node| {
                if let Node::BlockExpr(block, e) = *node {
                    Some((block, e))
                } else {
                    None
                }
            })
            .collect();
        expressions.sort_unstable();
        let expr = |id: Id| &cert.stores.expressions.rows[(id / 4) as usize].node;
        for (block, e) in expressions {
            let mut child_sets = Vec::new();
            match expr(e).node {
                ExprNode::Const { slot, .. } if hashes.block_indices[&(block, slot)].is_none() => {
                    child_sets.push(expr(e).ax);
                }
                ExprNode::App { function, argument } => {
                    child_sets
                        .extend([function, argument].map(|id| self.block_axioms[&(block, id)]));
                }
                ExprNode::Lam { domain, body } | ExprNode::Pi { domain, body } => {
                    child_sets.extend([domain, body].map(|id| self.block_axioms[&(block, id)]));
                }
                ExprNode::Let { ty, value, body } => {
                    child_sets.extend([ty, value, body].map(|id| self.block_axioms[&(block, id)]));
                }
                ExprNode::Proj { target, .. } => {
                    child_sets.push(self.block_axioms[&(block, target)])
                }
                _ => (),
            }
            let ax = if matches!(expr(e).node, ExprNode::Const { .. }) {
                child_sets.first().copied().unwrap_or(0)
            } else {
                self.intern_union(&child_sets, &mut by_digest)?
            };
            self.block_axioms.insert((block, e), ax);
        }

        let families = vlean_cert::inductive::Families::new(&cert.rules)?;
        for header in cert
            .rules
            .iter()
            .filter(|row| row.rule == "adm-family-block")
        {
            let (block, rank) = (read_id(header, "block"), header.rank.unwrap());
            let mut group = vec![0];
            let mut members = Vec::new();
            for (i, row) in families.members(block, rank).iter().enumerate() {
                let ind = &cert.slots.rows[read_id(row, "c") as usize].node;
                let mut combined = self.block_axioms[&(block, ind.ty)];
                let mut chain = vec![combined];
                for ctor in families.constructors(block, rank, i as u64) {
                    let ty = cert.slots.rows[read_id(ctor, "k") as usize].node.ty;
                    combined = self.intern_union(
                        &[combined, self.block_axioms[&(block, ty)]],
                        &mut by_digest,
                    )?;
                    chain.push(combined);
                }
                let previous = *group.last().unwrap();
                group.push(self.intern_union(&[previous, combined], &mut by_digest)?);
                members.push(chain);
            }
            self.family_axioms
                .insert((block, rank), FamilyAxioms { group, members });
        }

        // Per nested block: its public constructor array and each type's constructor segment.
        type Segments = (Id, BTreeMap<u64, (u64, u64)>);
        let mut segments: FxHashMap<Id, Segments> = FxHashMap::default();
        for row in cert.rules.iter().filter(|r| r.rule == "nested-spec-member") {
            segments
                .entry(read_id(row, "block"))
                .or_insert_with(|| (read_id(row, "public_ctors"), BTreeMap::new()))
                .1
                .insert(
                    read_id(row, "i"),
                    (read_id(row, "offset"), read_id(row, "nctors")),
                );
        }
        for (block, (public_ctors, segments)) in segments {
            let types = array_slots(cert, block)?;
            let ctors = array_slots(cert, public_ctors)?;
            let own = |this: &Self, slot: Id| {
                let ty = cert.slots.rows[slot as usize].node.ty;
                this.block_axioms
                    .get(&(block, ty))
                    .copied()
                    .ok_or_else(|| eyre!("missing block-relative axioms of a nested member"))
            };
            let mut nested = NestedAxioms {
                ctors: FxHashMap::default(),
                group: vec![0],
            };
            for (expected, (&i, &(offset, nctors))) in segments.iter().enumerate() {
                ensure!(i == expected as u64, "noncontiguous nested specification");
                let ty = *types
                    .get(i as usize)
                    .ok_or_else(|| eyre!("nested specification member out of range"))?;
                let mut acc = own(self, ty)?;
                nested.ctors.insert((i, 0), acc);
                for j in 0..nctors {
                    let ctor = *ctors
                        .get((offset + j) as usize)
                        .ok_or_else(|| eyre!("nested specification constructor out of range"))?;
                    let next = own(self, ctor)?;
                    acc = self.intern_union(&[acc, next], &mut by_digest)?;
                    nested.ctors.insert((i, j + 1), acc);
                }
                let previous = *nested.group.last().unwrap();
                nested
                    .group
                    .push(self.intern_union(&[previous, acc], &mut by_digest)?);
            }
            self.nested_axioms.insert(block, nested);
        }
        Ok(())
    }

    fn intern_union(&mut self, sets: &[Id], by_digest: &mut FxHashMap<Digest, Id>) -> Result<Id> {
        let empty = self.sets[&0].digest;
        let mut nonempty = Vec::new();
        for id in sets {
            let d = self.sets[id].digest;
            if d != empty && !nonempty.contains(&d) {
                nonempty.push(d);
            }
        }
        match nonempty.as_slice() {
            [] => Ok(0),
            [d] => Ok(by_digest[d]),
            _ => {
                let mut addresses = Vec::new();
                for digest in nonempty {
                    let set = &self.sets[&by_digest[&digest]];
                    let opening = set
                        .opening
                        .as_ref()
                        .ok_or_else(|| eyre!("inductive axiom union needs a set opening"))?;
                    addresses.extend(opening.iter().map(|(address, _)| *address));
                }
                let addresses = hash::canonical_axioms(&addresses);
                let digest = hash::axiom_set(&addresses)?;
                let id = *by_digest.entry(digest).or_insert_with(|| {
                    let new = self.sets.len() as u64;
                    self.sets
                        .insert(new, Set::new(digest, Some(addresses.clone())));
                    new
                });
                if self.sets[&id].opening.is_none() {
                    self.sets.insert(id, Set::new(digest, Some(addresses)));
                }
                Ok(id)
            }
        }
    }
}
