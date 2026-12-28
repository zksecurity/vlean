use super::*;
use crate::kernel::interface_stores;
use vlean_cert::inductive::interfaces::{Group, Input, Opening, Stores};
use vlean_hash::inductive::Member;

fn coordinates(row: &mut Inputs, prefix: &str, member: Member) -> Result<()> {
    for (key, value) in ["role", "i", "j"].into_iter().zip(member.fields()) {
        field(row, Key::from(prefix).then(key), value)?;
    }
    Ok(())
}

fn reference(row: &mut Inputs, group: &Group, slot: Id) -> Result<()> {
    if let Some(&position) = group.positions.get(&slot) {
        coordinates(row, "ref-", position)?;
    }
    Ok(())
}

impl Witness {
    pub(super) fn interface_rows(&mut self, hashes: &Hashes<'_>) -> Result<()> {
        if hashes.interfaces.is_empty() {
            return Ok(());
        }
        let cert = hashes.cert;
        let read = interface_stores::for_openings(cert, hashes.interfaces.values());
        let stores = Stores::new(&read)?;
        let mut absolute = |input| {
            let node = match input {
                Input::Address(id) => Node::Address(id),
                Input::Expr(id) => Node::Expr(id),
                Input::Levels(id) => Node::Levels(id),
            };
            hashes
                .values
                .get(&node)
                .copied()
                .ok_or_else(|| eyre!("missing absolute digest for interface: {node:?}"))
        };
        for (&rank, group) in &hashes.interfaces {
            let Some(commitment) = group.opened_commitment() else {
                continue;
            };
            let mut base = valid();
            field(&mut base, "rank", rank)?;
            let mut opening = Opening {
                expressions: BTreeMap::new(),
                stores: &stores,
                group,
            };
            let total = group.members.len() as u64;
            let mut previous = hash::hash_tagged(hash::tag::MEMBER_INTERFACES, &[total], &[])?;
            let mut last = Member {
                role: 0,
                i: 0,
                j: 0,
            };
            let mut fold = base.clone();
            field(&mut fold, "total", total)?;
            for (i, (&member, item)) in group.members.iter().enumerate() {
                let mut info = opening.seed(member.role, item, &mut absolute)?;
                let ty = cert.slots.rows[item.slot as usize].node.ty;
                let mut row = base.clone();
                field(&mut row, "slot", item.slot)?;
                field(&mut row, "i", member.i)?;
                field(&mut row, "j", member.j)?;
                for (i, &scalar) in item.fields.iter().enumerate().skip(1) {
                    field(&mut row, Key::from("field").index(i), scalar)?;
                }
                limbs(&mut row, "type", opening.expressions[&ty]);
                for (&j, &rule) in &item.rules {
                    let digest = opening.rule(rule, &mut absolute)?;
                    let mut row = base.clone();
                    for (key, value) in [
                        ("rec", item.slot),
                        ("j", j),
                        ("ctor", rule.ctor),
                        ("fields", rule.fields),
                        ("rhs", rule.rhs),
                    ] {
                        field(&mut row, key, value)?;
                    }
                    reference(&mut row, group, rule.ctor)?;
                    limbs(&mut row, "rhs", opening.expressions[&rule.rhs]);
                    limbs(&mut row, "previous", info);
                    self.row("interface-rec-rule", row);
                    info = hash::compress(&info, &digest);
                }
                limbs(&mut row, "rules", info);
                self.row(
                    Key::from("interface-member-").index(member.role as usize),
                    row,
                );
                let mut row = fold.clone();
                field(&mut row, "position", i as u64)?;
                coordinates(&mut row, "", member)?;
                coordinates(&mut row, "old-", last)?;
                limbs(&mut row, "previous", previous);
                limbs(&mut row, "info", info);
                self.row("interface-step", row);
                previous = hash::compress(&previous, &member.interface(info)?);
                last = member;
            }
            coordinates(&mut fold, "", last)?;
            limbs(&mut fold, "interfaces", commitment);
            field(&mut fold, "admission", rank)?;
            self.row(vlean_cert::inductive::interfaces::CLAIM, fold);

            for &id in opening.expressions.keys() {
                let mut row = base.clone();
                field(&mut row, "id", id)?;
                let expr = &cert.stores.expressions.rows[(id / 4) as usize].node.node;
                let children: &[Id] = match *expr {
                    ExprNode::App { function, argument } => &[function, argument],
                    ExprNode::Lam { domain, body } | ExprNode::Pi { domain, body } => {
                        &[domain, body]
                    }
                    ExprNode::Let { ty, value, body } => &[ty, value, body],
                    ExprNode::Const { slot, .. } => {
                        reference(&mut row, group, slot)?;
                        &[]
                    }
                    ExprNode::Proj {
                        structure, target, ..
                    } => {
                        reference(&mut row, group, structure)?;
                        &[target]
                    }
                    _ => &[],
                };
                for (i, &child) in children.iter().enumerate() {
                    limbs(
                        &mut row,
                        Key::from("child").index(i),
                        opening.expressions[&child],
                    );
                }
                self.row(
                    Key::from("interface-expression-").index(expr_kind(expr) as usize),
                    row,
                );
            }
        }
        Ok(())
    }
}
