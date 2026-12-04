use super::*;
use vlean_cert::inductive::interfaces::{Input, Opening, Stores, CLAIM};
use vlean_prove::kernel::hash_witness::{Hashes, Node};
use vlean_prove::KernelTraces;

#[test]
fn fixed_address_rejects_alternate_recursor_interfaces() {
    let cert = emit(INDUCTIVES, &["True", "True.intro", "True.rec"]);
    let cert = vlean_prove::repack_stores(cert).unwrap();
    let hashes = Hashes::build(&cert).unwrap();
    let group = hashes.interfaces.values().next().unwrap();
    let stores = Stores::new(&cert).unwrap();
    let mut input = |value| {
        Ok::<_, eyre::Report>(
            hashes.values[&match value {
                Input::Expr(id) => Node::Expr(id),
                Input::Levels(id) => Node::Levels(id),
                Input::Address(id) => Node::Address(id),
            }],
        )
    };
    let circuit = KernelCircuit::new();
    let engine = engine();
    let (_, vk) = circuit.keygen(&engine);
    for kind in ["type", "rule body", "minor count", "K flag"] {
        let mut opening = Opening {
            stores: &stores,
            group,
            expressions: Default::default(),
        };
        let mut items = Vec::new();
        for (&member, item) in &group.members {
            let mut info = opening.seed(member.role, item, &mut input).unwrap();
            if member.role == hash::role::RECURSOR {
                let mut fields = item.fields.clone();
                let ty = cert.slots.rows[item.slot as usize].node.ty;
                let mut relative_type = opening.expressions[&ty];
                match kind {
                    "type" => relative_type = hash::expr_sort(&hash::level_zero()),
                    "minor count" => fields[4] += 1,
                    "K flag" => fields[5] ^= 1,
                    _ => (),
                }
                let name = hash::from_u32s(cert.slots.rows[item.slot as usize].node.name);
                info = hash::hash_tagged(hash::tag::INFO_REC, &fields, &[name, relative_type])
                    .unwrap();
                for &rule in item.rules.values() {
                    let digest = if kind == "rule body" {
                        hash::rec_rule(&hash::RecRule {
                            ctor: opening.reference(rule.ctor, &mut input).unwrap(),
                            nfields: rule.fields,
                            rhs: hash::expr_bvar(0).unwrap(),
                        })
                        .unwrap()
                    } else {
                        opening.rule(rule, &mut input).unwrap()
                    };
                    info = hash::compress(&info, &digest);
                }
            }
            items.push(member.interface(info).unwrap());
        }
        let alternate = hash::inductive::interface_root(&items).unwrap();
        assert_ne!(Some(alternate), group.commitment, "{kind}");
        let mut mismatched = cert.clone();
        // Rebuild the member addresses for this alternate commitment while
        // retaining the admission evidence and ordinary interface of the original.
        mismatched.rules.retain(|row| row.rule != "digest");
        let claim = mismatched
            .rules
            .iter_mut()
            .find(|row| row.rule == CLAIM)
            .unwrap();
        claim.fields.insert(
            "interfaces".into(),
            Field::Digest(hash::to_u32s(&alternate)),
        );
        let error = vlean_refcheck::check(&mismatched).unwrap_err();
        assert!(
            error
                .to_string()
                .contains("inductive interface commitment does not match the published members"),
            "{kind}: {error}"
        );
        let (traces, counts) =
            vlean_prove::kernel::witness::build(&circuit, &mismatched, &vk).unwrap();
        assert!(
            !vlean_prove::kernel::interactions::messages_on_bus(
                &counts,
                vlean_circuit::air::Bus::InterfaceFold.index()
            )
            .is_empty(),
            "{kind}"
        );
        reject_trace(&engine, &circuit, &traces, kind);
    }
}

#[test]
fn repeated_mutual_admissions_publish_identical_leaves() {
    let names = [
        "LeftTree",
        "RightTree",
        "LeftTree.leaf",
        "LeftTree.branch",
        "RightTree.branch",
        "LeftTree.rec",
        "RightTree.rec",
    ];
    let first = emit(INDUCTIVES, &names);
    let mut forward = names.to_vec();
    forward.extend(["Nat", "Nat.zero", "Nat.succ", "Nat.rec"]);
    forward.reverse();
    let second = emit(INDUCTIVES, &forward);
    let left = vlean_refcheck::check(&first).unwrap();
    let right = vlean_refcheck::check(&second).unwrap();
    let members = |cert: &Certificate, result: &vlean_refcheck::CheckedBatch| {
        cert.exports
            .iter()
            .zip(&result.exports)
            .map(|(&slot, leaf)| {
                (
                    cert.slots.rows[slot as usize].node.name,
                    (leaf.address, leaf.info),
                )
            })
            .collect::<HashMap<_, _>>()
    };
    let original = members(&first, &left);
    let combined = members(&second, &right);
    assert!(combined.len() > original.len());
    for (name, leaf) in original {
        assert_eq!(combined[&name], leaf);
    }
    let circuit = KernelCircuit::new();
    let engine = engine();
    let (_, vk) = circuit.keygen(&engine);
    for (cert, result) in [(first, left), (second, right)] {
        let traces = circuit.traces(&cert, &vk).unwrap();
        engine.debug(&circuit.airs(), &proving_ctx(&traces));
        assert_eq!(
            traces[EXPORTS_AIR].as_ref().unwrap().public_values,
            hash::from_u32s(result.export_root)
        );
    }
}

#[test]
fn public_inductive_roots_cannot_share_an_admission_rank() {
    let cert = emit(
        INDUCTIVES,
        &[
            "Nat",
            "Nat.zero",
            "Nat.succ",
            "Nat.rec",
            "Bool",
            "Bool.false",
            "Bool.true",
            "Bool.rec",
        ],
    );
    let mut duplicate = cert.clone();
    let mut claims = duplicate.rules.iter_mut().filter(|row| row.rule == CLAIM);
    let first = claims.next().unwrap().fields["admission"].clone();
    claims
        .next()
        .unwrap()
        .fields
        .insert("admission".into(), first);
    let error = vlean_refcheck::check(&duplicate).unwrap_err();
    assert!(error
        .to_string()
        .contains("duplicate inductive interface commitment"));

    let circuit = KernelCircuit::new();
    let engine = engine();
    let (_, vk) = circuit.keygen(&engine);
    let (traces, missing) =
        vlean_prove::kernel::witness::build_with(&circuit, &cert, &vk, |rows, _, _| {
            let roots = rows.get_mut(CLAIM).unwrap();
            assert_eq!(roots.len(), 2);
            let rank = roots[0]["admission"];
            roots[1].insert("admission".into(), rank);
        })
        .unwrap();
    assert!(
        !vlean_prove::kernel::interactions::messages_on_bus(
            &missing,
            vlean_circuit::air::Bus::Range12.index()
        )
        .is_empty(),
        "the strict rank comparison must fail its integer range check"
    );
    reject_trace(
        &engine,
        &circuit,
        &traces,
        "two roots at the same admission rank",
    );
}
