//! Composition of four real Init batches with independently computed roots.
#[path = "tree/negative.rs"]
mod negative;
use eyre::{ensure, Result};
use openvm_stark_backend::{
    proof::Proof,
    prover::{AirProvingContext, DeviceDataTransporter},
    StarkEngine,
};
use openvm_stark_sdk::config::app_params_with_100_bits_security;
use p3_field::PrimeCharacteristicRing;
use p3_matrix::dense::RowMajorMatrix;
use std::{io::Cursor, sync::Arc};
use vlean_hash::{self as hash, Digest};
use vlean_join::{Before, Item, Mode};
use vlean_link::{Boundary, Level, LinkProver, Opening};
use vlean_spike::{agg::ExpectedKeys, Engine, F, SC};
use vlean_trace::{
    certificate::{emit_selected, Boundary as KernelBoundary},
    env,
};
const INIT: &str = include_str!("../../../tests/lean/InitSelected.ndjson");
fn batch(names: &[&str]) -> Result<vlean_cert::Certificate> {
    let mut source = vlean_import::Import::new();
    source.read(Cursor::new(INIT))?;
    let (e, ds) = env::load(Cursor::new(INIT)).map_err(eyre::Report::msg)?;
    let boundary = KernelBoundary::from_export(&e, &ds, &mut source)?;
    Ok(emit_selected(
        e,
        ds,
        boundary,
        &names.iter().map(|s| s.to_string()).collect::<Vec<_>>(),
    )?)
}
fn payload(c: &vlean_refcheck::Core) -> Digest {
    hash::compress(
        &hash::compress(&hash::from_u32s(c.address), &hash::from_u32s(c.info)),
        &hash::from_u32s(c.axioms),
    )
}
fn core(c: &vlean_refcheck::Core) -> Digest {
    hash::core(
        &hash::from_u32s(c.address),
        &hash::from_u32s(c.info),
        &hash::from_u32s(c.axioms),
    )
}
fn branch(leaves: &[Digest], idx: usize) -> Vec<Level> {
    if leaves.len() == 1 {
        return vec![];
    }
    let m = hash::largest_power_of_two_below(leaves.len());
    let (l, r) = leaves.split_at(m);
    let right = idx >= m;
    let mut path = if right {
        branch(r, idx - m)
    } else {
        branch(l, idx)
    };
    path.push(Level {
        sibling: hash::leaf_tree(if right { l } else { r }),
        current_on_right: right,
    });
    path
}
fn prove_with_unused_tables(
    key: &vlean_join::JoinKey,
    children: &[Proof<SC>],
    mode: Mode<'_>,
) -> Result<Proof<SC>> {
    let mut ctx = key.proving_ctx(children, mode)?;
    for id in 42..=44 {
        if !ctx.per_trace.iter().any(|(index, _)| *index == id) {
            let width = key.proving_key().per_air[id].vk.params.width.common_main;
            ctx.per_trace.push((
                id,
                AirProvingContext::simple_no_pis(RowMajorMatrix::new(F::zero_vec(width), width)),
            ));
        }
    }
    ctx.per_trace.sort_by_key(|(index, _)| *index);
    let engine = Engine::new(key.proving_key().params.clone());
    engine
        .prove(
            &engine.device().transport_pk_to_device(key.proving_key()),
            ctx,
        )
        .map_err(|e| eyre::eyre!("{e:?}"))
}

fn check_native_pin_slots(
    first: &vlean_join::JoinKey,
    recursive: &vlean_join::JoinKey,
    proof: &Proof<SC>,
    depth: usize,
) {
    let expected = proof.public_values[1][8..].try_into().unwrap();
    let mut changed = proof.clone();
    for (offset, set) in [(1, true), (17, true), (33, depth >= 1), (50, depth >= 2)] {
        let message = if set {
            format!("root key pair at {offset}")
        } else {
            format!("unused root key at {offset}")
        };
        for limb in offset..offset + 16 {
            changed.public_values[0][limb] += F::ONE;
            assert_eq!(
                vlean_join::verify_root(first, recursive, &changed, Before::Empty, expected)
                    .unwrap_err()
                    .to_string(),
                message
            );
            changed.public_values[0][limb] -= F::ONE;
        }
    }
    let actual = &mut changed.trace_vdata[3].as_mut().unwrap().cached_commitments;
    actual[0][7] += F::ONE;
    assert_eq!(
        vlean_join::verify_root(first, recursive, &changed, Before::Empty, expected)
            .unwrap_err()
            .to_string(),
        "root cached commitment or layout"
    );
}

#[test]
fn closed_init_tree() -> Result<()> {
    let names: [&[&str]; 4] = [
        &["Eq", "Eq.refl", "Eq.rec"],
        &["rfl"],
        &["Eq.symm"],
        &["Eq.trans"],
    ];
    let certs = names.map(batch).into_iter().collect::<Result<Vec<_>>>()?;
    let checked = certs
        .iter()
        .map(vlean_refcheck::check)
        .collect::<Result<Vec<_>, _>>()?;
    let leaves: Vec<Vec<_>> = checked
        .iter()
        .map(|c| c.exports.iter().map(|x| hash::leaf(&core(x))).collect())
        .collect();
    let subjects: Vec<_> = leaves.iter().map(|l| hash::leaf_tree(l)).collect();

    let k = vlean_circuit::KernelCircuit::new();
    let engine = Engine::new(app_params_with_100_bits_security(24));
    let (pk, vk) = k.keygen(&engine);
    let vk = Arc::new(vk);
    let link = LinkProver::new(vk.clone())?;
    let (first, recursive) = vlean_join::generate_keys()?;
    let pins = vlean_join::expected_keys(&link, &first, &recursive)?;
    let mut before = hash::empty();
    let mut history = Vec::new();
    let mut links = vec![];
    let mut imports = 0;
    let mut rfl_proof = None;
    for (i, c) in checked.iter().enumerate() {
        let mut openings = vec![];
        // Locate each import in the accumulated exports of earlier batches.
        let mut located = vec![];
        for needed in &c.imports {
            let pair = checked[..i]
                .iter()
                .enumerate()
                .find_map(|(b, c)| c.exports.iter().position(|x| x == needed).map(|e| (b, e)))
                .ok_or_else(|| eyre::eyre!("missing earlier export for batch {i}"))?;
            located.push(pair);
        }
        for ((b, e), needed) in located.into_iter().zip(&c.imports) {
            let mut path = branch(&leaves[b], e);
            if b > 0 {
                path.push(Level {
                    sibling: history[b],
                    current_on_right: true,
                });
            }
            for sibling in &subjects[b + 1..i] {
                path.push(Level {
                    sibling: *sibling,
                    current_on_right: false,
                });
            }
            openings.push(Opening {
                core: core(needed),
                path,
            });
        }
        imports += openings.len();
        let proof = vlean_spike::kernel::circuit::prove(&engine, &pk, &k.traces(&certs[i], &vk)?)?;
        let qs = c.exports.iter().map(payload).collect::<Vec<_>>();
        let boundary = Boundary {
            before,
            anchor: before,
            anchor_path: &[],
            append: i > 0,
            imports: &openings,
            export_payloads: &qs,
        };
        if i == 0 {
            // The link introduces K.cache. Its actual committed K DAG is authenticated
            // at J0. Keep every link row and the actual DAG, change one advertised limb,
            // and prove the resulting statement under the real L key.
            let mut ctx = link.proving_ctx(&proof, &boundary)?;
            ctx.per_trace[0].1.public_values[1] += F::ONE;
            let leaf = Engine::new(link.pk.params.clone());
            let bad = leaf
                .prove(&leaf.device().transport_pk_to_device(&link.pk), ctx)
                .map_err(|e| eyre::eyre!("link cache fixture: {e:?}"))?;
            leaf.verify(&link.pk.get_vk(), &bad)
                .map_err(|e| eyre::eyre!("{e:?}"))?;
            assert_ne!(
                bad.public_values[0][1..9],
                bad.trace_vdata[3].as_ref().unwrap().cached_commitments[0]
            );
            let ctx = first.proving_ctx(&[bad], Mode::Replace(&[]))?;
            let internal = Engine::new(first.proving_key().params.clone());
            let result = internal.prove(
                &internal
                    .device()
                    .transport_pk_to_device(first.proving_key()),
                ctx,
            );
            // CachedCommitBus has exactly one unmatched receive and send. The
            // original advertised limb is used in the passing J0 lift below.
            assert!(matches!(
                result,
                Err(openvm_cpu_backend::CpuProverError::LogupZerocheck(
                    openvm_stark_backend::prover::error::LogupZerocheckError::NonZeroRootSum
                ))
            ));
        }
        let p = link.prove(&proof, &boundary)?;
        Engine::new(link.pk.params.clone())
            .verify(&link.pk.get_vk(), &p)
            .map_err(|e| eyre::eyre!("{e:?}"))?;
        history.push(before);
        before = if i == 0 {
            subjects[i]
        } else {
            hash::node(&before, &subjects[i])
        };
        assert_eq!(p.public_values[1][8..], before);
        if let Ok(prefix) = std::env::var("VLEAN_JOIN_FIXTURE_PREFIX") {
            use openvm_stark_backend::codec::Encode;
            std::fs::write(format!("{prefix}-{i}.proof"), p.encode_to_vec()?)?;
        }
        if i == 1 {
            rfl_proof = Some(proof);
        }
        links.push(p);
    }
    ensure!(imports > 0);
    negative::check_edges(&first, &recursive, &link, &pins, &links)?;
    let root = before;
    let plain = Mode::Replace(&[]);
    let left = first.prove(&links[..2], plain)?;
    let right = first.prove(&links[2..], plain)?;
    let final_proof = recursive.prove(&[left.clone(), right.clone()], plain)?;
    let close =
        |p: &Proof<SC>, root| vlean_join::verify_root(&first, &recursive, p, Before::Empty, root);
    let authenticated = close(&final_proof, root)?;
    check_native_pin_slots(&first, &recursive, &left, 0);
    check_native_pin_slots(&first, &recursive, &final_proof, 1);
    // Eq.trans is the rightmost singleton batch. Use its kernel-level type
    // digest, its name and the accepted empty axiom list at the verified root.
    let last = &certs[3];
    let slot = &last
        .slots
        .rows
        .iter()
        .find(|row| row.id(last.slots.providers) == Some(last.exports[0]))
        .unwrap()
        .node;
    assert_eq!(slot.kind, vlean_cert::SlotKind::Theorem);
    let type_rule = last
        .rules
        .iter()
        .find(|r| r.rule == "digest" && r.fields["e"] == vlean_cert::Field::Integer(slot.ty))
        .unwrap();
    let vlean_cert::Field::Digest(type_digest) = type_rule.fields["D"] else {
        eyre::bail!("expected theorem type digest");
    };
    let ty = hash::from_u32s(type_digest);
    let name = hash::from_u32s(slot.name);
    let path = [Level {
        sibling: history[3],
        current_on_right: true,
    }];
    authenticated.check_prehashed_opening(slot.u, name, ty, &[], &path)?;
    assert_eq!(
        authenticated
            .check_prehashed_opening(slot.u, name, ty, &[], &[])
            .unwrap_err()
            .to_string(),
        "theorem opening"
    );
    assert_eq!(
        close(&right, root).unwrap_err().to_string(),
        "before or after root"
    );
    vlean_join::verify_root(&first, &recursive, &right, Before::Closed(&left), root)?;
    let entry = |c: &vlean_refcheck::Core| vlean_join::Assumption::Entry {
        address: hash::from_u32s(c.address),
        info: hash::from_u32s(c.info),
        axiom_set: hash::from_u32s(c.axioms),
    };
    let eq = &checked[0].exports;
    let assumptions = [
        entry(&eq[0]),
        entry(&eq[1]),
        vlean_join::Assumption::Branch,
        entry(&eq[2]),
        vlean_join::Assumption::Branch,
        entry(&checked[1].exports[0]),
        vlean_join::Assumption::Branch,
    ];
    vlean_join::verify_root(
        &first,
        &recursive,
        &right,
        Before::Assumptions(&assumptions),
        root,
    )?;
    assert_eq!(
        vlean_join::verify_root(
            &first,
            &recursive,
            &right,
            Before::Assumptions(&[vlean_join::Assumption::Empty]),
            root
        )
        .unwrap_err()
        .to_string(),
        "before or after root"
    );
    for (idx, value, reason) in [
        (0, 0, "root flag or depth"),
        (49, 257, "root flag or depth"),
        (50, 9, "unused root key"),
        (49, 2, "cached commitment"),
    ] {
        let mut bad = final_proof.clone();
        bad.public_values[0][idx] = F::from_u32(value);
        assert!(close(&bad, root).unwrap_err().to_string().contains(reason));
    }
    let mut extra_cache = final_proof.clone();
    extra_cache.trace_vdata[0]
        .as_mut()
        .unwrap()
        .cached_commitments
        .push(pins.kernel.cached_commit);
    assert!(close(&extra_cache, root)
        .unwrap_err()
        .to_string()
        .contains("cached commitment"));
    assert_eq!(
        close(&links[0], root).unwrap_err().to_string(),
        "root PV layout"
    );
    assert_eq!(
        close(&final_proof, hash::empty()).unwrap_err().to_string(),
        "before or after root"
    );

    // Group the Eq block with Eq.symm. This batch imports rfl, whose own
    // batch imports the Eq block. Both conditional transitions verify.
    let mutual_cert = batch(&["Eq", "Eq.refl", "Eq.rec", "Eq.symm"])?;
    let mutual = vlean_refcheck::check(&mutual_cert)?;
    assert!(mutual
        .imports
        .iter()
        .any(|c| checked[1].exports.contains(c)));
    let mutual_proof =
        vlean_spike::kernel::circuit::prove(&engine, &pk, &k.traces(&mutual_cert, &vk)?)?;
    let conditional = |child: &Proof<SC>,
                       batch: &vlean_refcheck::CheckedBatch,
                       source: &vlean_refcheck::CheckedBatch|
     -> Result<_> {
        let leaves: Vec<_> = source
            .exports
            .iter()
            .map(|c| hash::leaf(&core(c)))
            .collect();
        let before = hash::leaf_tree(&leaves);
        let openings = batch
            .imports
            .iter()
            .map(|c| {
                let index = source
                    .exports
                    .iter()
                    .position(|x| x == c)
                    .ok_or_else(|| eyre::eyre!("missing export in mutual batch"))?;
                Ok(Opening {
                    core: core(c),
                    path: branch(&leaves, index),
                })
            })
            .collect::<Result<Vec<_>>>()?;
        link.prove(
            child,
            &Boundary {
                before,
                anchor: before,
                anchor_path: &[],
                append: false,
                imports: &openings,
                export_payloads: &batch.exports.iter().map(payload).collect::<Vec<_>>(),
            },
        )
    };
    let forward = conditional(&mutual_proof, &mutual, &checked[1])?;
    let backward = conditional(&rfl_proof.unwrap(), &checked[1], &mutual)?;
    let backend_check = |key: &vlean_join::JoinKey, p: &Proof<SC>| {
        let vk = key.proving_key().get_vk();
        Engine::new(vk.inner.params.clone())
            .verify(&vk, p)
            .map_err(|e| eyre::eyre!("join STARK: {e:?}"))
    };
    for p in [&forward, &backward] {
        Engine::new(link.pk.params.clone())
            .verify(&link.pk.get_vk(), p)
            .map_err(|e| eyre::eyre!("conditional link: {e:?}"))?;
    }
    for pair in [[forward.clone(), backward.clone()], [backward, forward]] {
        let expected = pair[0].public_values[1][..8].try_into()?;
        let cycle = first.prove(&pair, plain)?;
        backend_check(&first, &cycle)?;
        assert_eq!(cycle.public_values[1], [expected, expected].concat());
        // Native before-root equality rejects both orders of the cycle. The
        // proof and the requested after root are correct.
        assert_eq!(
            close(&cycle, expected).unwrap_err().to_string(),
            "before or after root"
        );
    }

    // Both modes authenticate the indexed child PVs. These library links start at M.
    let m = subjects[0];
    let a = subjects[1];
    // Init.id forms a separate library and needs no imports. Append it to M
    // independently of the proof that appends rfl to the same M.
    let id_cert = batch(&["id"])?;
    let id_batch = vlean_refcheck::check(&id_cert)?;
    assert!(id_batch.imports.is_empty());
    let b = hash::leaf_tree(
        &id_batch
            .exports
            .iter()
            .map(|x| hash::leaf(&core(x)))
            .collect::<Vec<_>>(),
    );
    let proof = vlean_spike::kernel::circuit::prove(&engine, &pk, &k.traces(&id_cert, &vk)?)?;
    let independent = link.prove(
        &proof,
        &Boundary {
            before: m,
            anchor: m,
            anchor_path: &[],
            append: true,
            imports: &[],
            export_payloads: &id_batch.exports.iter().map(payload).collect::<Vec<_>>(),
        },
    )?;
    let left_path = [Level {
        sibling: a,
        current_on_right: false,
    }];
    let combined = first.prove(&[links[1].clone(), independent], Mode::Replace(&left_path))?;
    let mb = hash::node(&m, &b);
    vlean_join::verify_root(
        &first,
        &recursive,
        &combined,
        Before::Assumptions(&assumptions[..5]),
        hash::node(&mb, &a),
    )?;
    assert_eq!(combined.public_values[1], [m, hash::node(&mb, &a)].concat());

    // Rebuild a duplicate, regroup with E, then prune and retain one occurrence.
    let dup = prove_with_unused_tables(
        &first,
        &links[..1],
        Mode::Rearrange(&[Item::Open(m, &[]), Item::Open(m, &[]), Item::Branch]),
    )?;
    let duplicate = hash::node(&m, &m);
    let one = [Level {
        sibling: m,
        current_on_right: true,
    }];
    let grouped = recursive.prove(
        &[dup],
        Mode::Rearrange(&[Item::Empty, Item::Open(m, &one), Item::Branch]),
    )?;
    let em = hash::node(&hash::empty(), &m);
    close(&grouped, em)?;
    let reduced = recursive.prove(
        &[grouped],
        Mode::Rearrange(&[Item::Open(
            m,
            &[Level {
                sibling: hash::empty(),
                current_on_right: true,
            }],
        )]),
    )?;
    close(&reduced, m)?;
    let outer_sibling = subjects[3];
    let levels = [
        one[0],
        Level {
            sibling: outer_sibling,
            current_on_right: false,
        },
    ];
    let moved = first.prove(&links[..1], Mode::Replace(&levels))?;
    assert_eq!(
        moved.public_values[1],
        [
            hash::node(&hash::node(&m, &hash::empty()), &outer_sibling),
            hash::node(&duplicate, &outer_sibling)
        ]
        .concat()
    );

    let combined_after = hash::node(&mb, &a);
    let two = recursive.prove(&[moved.clone(), combined.clone()], Mode::Replace(&levels))?;
    let edited = hash::node(&hash::node(&m, &combined_after), &outer_sibling);
    let moved_before = [
        entry(&eq[0]),
        entry(&eq[1]),
        vlean_join::Assumption::Branch,
        entry(&eq[2]),
        vlean_join::Assumption::Branch,
        vlean_join::Assumption::Empty,
        vlean_join::Assumption::Branch,
        entry(&checked[3].exports[0]),
        vlean_join::Assumption::Branch,
    ];
    vlean_join::verify_root(
        &first,
        &recursive,
        &moved,
        Before::Assumptions(&moved_before),
        hash::node(&duplicate, &outer_sibling),
    )?;
    vlean_join::verify_root(
        &first,
        &recursive,
        &two,
        Before::Assumptions(&moved_before),
        edited,
    )?;
    // Both children are genuine and have matching middle roots; their layer flags differ.
    let mixed_layer = [links[0].clone(), combined];
    assert_eq!(
        recursive
            .proving_ctx(&mixed_layer, plain)
            .err()
            .unwrap()
            .to_string(),
        "wrong layer"
    );
    let reversed = [mixed_layer[1].clone(), mixed_layer[0].clone()];
    assert_eq!(
        recursive
            .proving_ctx(&reversed, plain)
            .err()
            .unwrap()
            .to_string(),
        "mixed child layers"
    );
    let lift = first.prove(&links[..1], plain)?;
    close(&lift, m)?;
    let with_zeros = prove_with_unused_tables(&first, &links[..1], plain)?;
    close(&with_zeros, m)?;
    let lifted = recursive.prove(&[lift], plain)?;
    close(&lifted, m)?;
    // The identity transition M -> M chains with itself in either depth profile.
    let identity = first.prove(&links[1..2], Mode::Rearrange(&[Item::Open(m, &left_path)]))?;
    let shallow = recursive.prove(&[identity], plain)?;
    let mut deep = shallow.clone();
    for _ in 0..6 {
        deep = recursive.prove(&[deep], plain)?;
        assert_eq!(deep.public_values[0][49], F::TWO);
    }
    check_native_pin_slots(&first, &recursive, &deep, 2);
    for children in [[shallow.clone(), deep.clone()], [deep, shallow]] {
        let mixed = recursive.prove(&children, plain)?;
        vlean_join::verify_root(&first, &recursive, &mixed, Before::Closed(&lifted), m)?;
    }
    Ok(())
}
