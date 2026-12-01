use super::*;
use vlean_cert::RuleInstance;

pub(crate) struct DirectBlock {
    pub id: Id,
    pub rec_id: Id,
    pub rank: u64,
    pub ctors: Id,
    pub levels: Id,
    pub rec: Id,
    pub major: Id,
    pub proposition: bool,
    pub nil: [Id; 2],
    pub members: Vec<DirectMember>,
    pub result: Id,
    pub recursive: bool,
    pub block: Digest,
    pub spec_chain: Digest,
    pub rule_chain: Digest,
}

pub(crate) struct DirectMember {
    pub constructor: Id,
    pub entry: Id,
    pub rhs: Id,
    pub prefix: [Id; 2],
    pub next: [Id; 2],
    pub recursive_field: bool,
    pub field: Option<(Id, u64)>,
    pub name: Digest,
    pub cursor: Id,
    pub body: Id,
    pub recursive_prefix: bool,
    pub spec_chain: Digest,
    pub rule_chain: Digest,
}

#[derive(Clone, Copy)]
struct Cell {
    id: Id,
    prefix: Id,
    entry: Id,
}

struct Constructor {
    entry: Cell,
    slot: Id,
    name: Digest,
    recursive: bool,
    domain: Option<Id>,
}

fn cells(cert: &Certificate, mut id: Id) -> Result<(Id, Vec<Cell>)> {
    let mut cells = Vec::new();
    while let ArrayNode::Snoc { prefix, entry } =
        cert.stores.expression_arrays.rows[id as usize].node.node
    {
        ensure!(prefix < id, "non-earlier constructor array prefix");
        cells.push(Cell { id, prefix, entry });
        id = prefix;
    }
    cells.reverse();
    Ok((id, cells))
}

impl DirectBlock {
    pub(super) fn open(
        hashes: &mut Hashes<'_>,
        row: &RuleInstance,
        field_ranks: &FxHashMap<(Id, Id, Id), u64>,
    ) -> Result<Self> {
        let n = |key| match row.fields[key] {
            Field::Integer(n) => n,
            _ => unreachable!("normalized direct admission field"),
        };
        let [id, rec_id, ctors, rules, levels, rec] = [
            n("c"),
            n("r"),
            n("ctors"),
            n("rules"),
            n("levels"),
            n("rec"),
        ];
        let (cnil, entries) = cells(hashes.cert, ctors)?;
        let (rnil, rhs) = cells(hashes.cert, rules)?;
        ensure!(
            entries.len() == rhs.len() && !entries.is_empty(),
            "direct admission member counts"
        );

        let cert = hashes.cert;
        let slot = |id: Id| &cert.slots.rows[id as usize].node;
        let ind = slot(id);
        let rec_slot = slot(rec_id);
        let ind_ty = Node::Expr(ind.ty);
        let rec_ty = Node::Expr(rec_slot.ty);
        let levels_node = Node::Levels(levels);
        hashes.compute(ind_ty)?;
        hashes.compute(levels_node)?;
        let ind_hash = hashes.values[&ind_ty];
        let ind_name = digest(ind.name)?;
        let self_hash = hash::expr_self(0, &hashes.values[&levels_node])?;
        let unary_hash = hash::expr_pi(&self_hash, &self_hash);
        let constructors = entries
            .into_iter()
            .map(|cell| {
                let ExprNode::Const { slot: ctor, .. } = *hashes.expr(cell.entry) else {
                    return Err(eyre!("expected constructor constant in direct admission"));
                };
                let ctor_slot = slot(ctor);
                let (recursive, domain) = match *hashes.expr(ctor_slot.ty) {
                    ExprNode::Pi { domain, body } if domain == body => (true, None),
                    ExprNode::Pi { domain, .. } => (false, Some(domain)),
                    _ => (false, None),
                };
                Ok(Constructor {
                    entry: cell,
                    slot: ctor,
                    name: digest(ctor_slot.name)?,
                    recursive,
                    domain,
                })
            })
            .collect::<Result<Vec<_>>>()?;

        let count = constructors.len() as u64;
        let mut spec_chain =
            hash::hash_tagged(hash::tag::IND_SPEC, &[count], &[ind_name, ind_hash])?;
        let mut before = Vec::with_capacity(constructors.len());
        let mut recursive = false;
        for ctor in &constructors {
            before.push((spec_chain, recursive));
            let relative = if let Some(domain) = ctor.domain {
                let domain = Node::Expr(domain);
                hashes.compute(domain)?;
                hash::expr_pi(&hashes.values[&domain], &self_hash)
            } else if ctor.recursive {
                unary_hash
            } else {
                self_hash
            };
            spec_chain = hash::compress(&hash::compress(&spec_chain, &ctor.name), &relative);
            recursive |= ctor.recursive;
        }
        let block = hash::hash_tagged(hash::tag::ADDR_BLOCK, &[ind.u, 0, 1], &[spec_chain])?;

        let bound = hashes.bound_root(row.rank.expect("admission rank"), block);
        let mut publish = |id, role, index| {
            let address = hash::member_address(&bound, role, 0, index)?;
            ensure!(
                hashes.values.insert(Node::Address(id), address).is_none(),
                "duplicate direct member slot"
            );
            Ok(())
        };
        publish(id, 0, 0)?;
        publish(rec_id, 2, 0)?;
        for (j, ctor) in constructors.iter().enumerate() {
            publish(ctor.slot, 1, j as u64)?;
        }

        hashes.compute(rec_ty)?;
        let k = row.rule == "adm-direct-prop" && count == 1 && !recursive;
        let mut rule_chain = hash::hash_tagged(
            hash::tag::INFO_REC,
            &[rec_slot.u, 0, 0, 1, count, u64::from(k), count],
            &[digest(rec_slot.name)?, hashes.values[&rec_ty]],
        )?;
        let [motive, mut cursor] = pi(hashes, rec_slot.ty)?;
        let [major, _] = pi(hashes, motive)?;
        let mut members = Vec::with_capacity(constructors.len());
        for ((ctor, rule), (spec_before, rec_before)) in
            constructors.into_iter().zip(rhs).zip(before)
        {
            let mut body = rule.entry;
            for _ in 0..=count {
                let ExprNode::Lam { body: next, .. } = *hashes.expr(body) else {
                    return Err(eyre!("expected lambda prefix in direct recursor rule"));
                };
                body = next;
            }
            let [minor, next] = pi(hashes, cursor)?;
            let field = if let Some(domain) = ctor.domain {
                let rank = field_ranks
                    .get(&(id, ctor.slot, domain))
                    .copied()
                    .unwrap_or(0);
                Some((pi(hashes, minor)?[0], rank))
            } else {
                None
            };
            members.push(DirectMember {
                constructor: ctor.slot,
                entry: ctor.entry.entry,
                rhs: rule.entry,
                prefix: [ctor.entry.prefix, rule.prefix],
                next: [ctor.entry.id, rule.id],
                recursive_field: ctor.recursive,
                field,
                name: ctor.name,
                cursor,
                body,
                recursive_prefix: rec_before,
                spec_chain: spec_before,
                rule_chain,
            });
            cursor = next;
            let rhs = Node::Expr(rule.entry);
            hashes.compute(rhs)?;
            let addr = hashes.values[&Node::Address(ctor.slot)];
            let nfields = u64::from(ctor.recursive || ctor.domain.is_some());
            let rule_digest = hash::rec_rule(&hash::RecRule {
                ctor: addr,
                nfields,
                rhs: hashes.values[&rhs],
            })?;
            rule_chain = hash::compress(&rule_chain, &rule_digest);

            let cslot = slot(ctor.slot);
            let ty = Node::Expr(cslot.ty);
            hashes.compute(ty)?;
            let info = hash::constructor_info(
                &digest(cslot.name)?,
                cslot.u,
                0,
                nfields,
                &hashes.values[&ty],
            )?;
            hashes.declarations.insert(
                ctor.slot,
                AddrInfo {
                    address: addr,
                    info,
                },
            );
        }

        let ind_info =
            hash::inductive_info(&digest(ind.name)?, ind.u, 0, 0, count, recursive, &ind_hash)?;
        let rec_info = rule_chain;
        for (id, info) in [(id, ind_info), (rec_id, rec_info)] {
            hashes.declarations.insert(
                id,
                AddrInfo {
                    address: hashes.values[&Node::Address(id)],
                    info,
                },
            );
        }
        Ok(Self {
            id,
            rec_id,
            rank: row.rank.unwrap(),
            ctors,
            levels,
            rec,
            major,
            proposition: row.rule == "adm-direct-prop",
            nil: [cnil, rnil],
            members,
            result: cursor,
            recursive,
            block,
            spec_chain,
            rule_chain,
        })
    }
}

fn pi(hashes: &Hashes<'_>, id: Id) -> Result<[Id; 2]> {
    let ExprNode::Pi { domain, body } = *hashes.expr(id) else {
        return Err(eyre!("expected Pi in direct recursor type"));
    };
    Ok([domain, body])
}
