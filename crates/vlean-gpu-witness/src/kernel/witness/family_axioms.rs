use super::*;

pub(super) struct FamilyAxioms {
    pub group: Vec<Id>,
    pub members: Vec<Vec<Id>>,
}

/// The block axiom sets of a nested specification fold, as the `np-seal-spec-*` rows chain them.
#[derive(Default)]
pub(super) struct NestedAxioms {
    /// `(t, n)`: entry `n` of member `t`'s fold (its type, then constructor `n - 1`) on its own.
    own: FxHashMap<(u64, u64), Id>,
    /// `(t, n)`: member `t`'s type and its first `n` constructors (`NpCtorSpec(t, n)`).
    ctors: FxHashMap<(u64, u64), Id>,
    /// `group[t]`: every member before `t` with its constructors (`NpSpec(t)`).
    group: Vec<Id>,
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

        // Per nested block: each member's type and its constructors' types in order, from the
        // specification rows, folded as the circuit's `NpCtorSpec`/`NpSpec` chains fold them.
        let mut specs: FxHashMap<Id, BTreeMap<u64, BTreeMap<u64, Id>>> = FxHashMap::default();
        for row in &cert.rules {
            let (t, member, j) = match row.rule.as_str() {
                "np-seal-spec-ctor-nil" => (read_id(row, "t"), read_id(row, "slot"), 0),
                "np-seal-spec-ctor-step" => (
                    read_id(row, "t"),
                    read_id(row, "ctor"),
                    read_id(row, "j") + 1,
                ),
                _ => continue,
            };
            specs
                .entry(read_id(row, "block"))
                .or_default()
                .entry(t)
                .or_default()
                .insert(j, cert.slots.rows[member as usize].node.ty);
        }
        for (block, members) in specs {
            // A fold with a gap is not a specification the circuit can chain: its rows keep the
            // certificate's columns and the circuit rejects (or a test states the missing facts).
            let gapless = |keys: Vec<u64>| keys.iter().enumerate().all(|(i, &k)| k == i as u64);
            if !gapless(members.keys().copied().collect())
                || !members
                    .values()
                    .all(|types| gapless(types.keys().copied().collect()))
            {
                continue;
            }
            let mut nested = NestedAxioms {
                group: vec![0],
                ..NestedAxioms::default()
            };
            for (&t, types) in &members {
                let mut acc = 0;
                for (&n, &ty) in types {
                    let own = *self
                        .block_axioms
                        .get(&(block, ty))
                        .ok_or_else(|| eyre!("missing block-relative axioms of a nested member"))?;
                    acc = if n == 0 {
                        own
                    } else {
                        self.intern_union(&[acc, own], &mut by_digest)?
                    };
                    nested.own.insert((t, n), own);
                    nested.ctors.insert((t, n), acc);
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

    /// The axiom-set columns of a nested specification, admission or publication row, from the
    /// fold `family_axioms` computed. The certificate's own ids are not the circuit's: set 0 is
    /// the empty set there, and a type's block-relative set is the witness's to intern.
    pub(super) fn nested_axiom_columns(
        &self,
        rule: &vlean_cert::RuleInstance,
        row: &mut Inputs,
    ) -> Result<()> {
        let block = read_id(rule, "block");
        let Some(nested) = self.nested_axioms.get(&block) else {
            // No specification rows for this block: nothing in the certificate can provide its
            // facts, so the circuit rejects the row whatever these columns hold.
            return Ok(());
        };
        let get = |map: &FxHashMap<(u64, u64), Id>, key: (u64, u64)| {
            map.get(&key)
                .copied()
                .ok_or_else(|| eyre!("nested axiom fold has no entry {key:?}"))
        };
        let group = |t: u64| {
            nested
                .group
                .get(t as usize)
                .copied()
                .ok_or_else(|| eyre!("nested axiom fold has no member {t}"))
        };
        let all = *nested
            .group
            .last()
            .expect("the fold starts with the empty set");
        let t = || read_id(rule, "t");
        match rule.rule.as_str() {
            "np-seal-spec-ctor-nil" => field(row, "type_axioms", get(&nested.own, (t(), 0))?)?,
            "np-seal-spec-ctor-step" => {
                let j = read_id(rule, "j");
                field(row, "type_axioms", get(&nested.own, (t(), j + 1))?)?;
                field(row, "prior_axioms", get(&nested.ctors, (t(), j))?)?;
                field(row, "next_axioms", get(&nested.ctors, (t(), j + 1))?)?;
            }
            "np-seal-spec-member" => {
                let t = t();
                let nctors = read_id(rule, "nctors");
                field(row, "prior_axioms", group(t)?)?;
                field(row, "member_axioms", get(&nested.ctors, (t, nctors))?)?;
                field(row, "next_axioms", group(t + 1)?)?;
            }
            "np-seal-spec-root" => field(row, "ax", all)?,
            "np-seal-adm" => field(row, "block_axioms", all)?,
            "np-seal-publish-type" => {
                field(row, "ax", all)?;
                let i = read_id(rule, "i");
                let nctors = read_id(rule, "rec_nrules");
                field(row, "ctor_axioms", get(&nested.ctors, (i, nctors))?)?;
            }
            name if name.starts_with("np-seal-publish-") => field(row, "ax", all)?,
            _ => (),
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
