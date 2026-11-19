//! A closed tree over real Init declarations with two levels of weakening.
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
fn subject(p: &Proof<SC>) -> Digest {
    p.public_values[1][..8].try_into().unwrap()
}
#[test]
#[ignore = "superseded by DESIGN.md section 10.11; rewritten in B2"]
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
    let root = hash::leaf_tree(&subjects);
    let k = vlean_circuit::KernelCircuit::new();
    let engine = Engine::new(app_params_with_100_bits_security(24));
    let (pk, vk) = k.keygen(&engine);
    let vk = Arc::new(vk);
    let link = LinkProver::new(vk.clone())?;
    let (first, recursive) = vlean_join::generate_keys(vk.clone())?;
    let (_, trusted_kernel) = vlean_circuit::KernelCircuit::new().keygen(&engine);
    let trusted_kernel = Arc::new(trusted_kernel);
    let (trusted_first, trusted_recursive) = vlean_join::generate_keys(trusted_kernel.clone())?;
    let pins = vlean_join::expected_keys(
        &LinkProver::new(trusted_kernel)?,
        &trusted_first,
        &trusted_recursive,
    )?;
    let mut links = vec![];
    let mut imports = 0;
    for (i, c) in checked.iter().enumerate() {
        let mut openings = vec![];
        // Batches with imports open into the full tree. A zero-import batch
        // starts at its own subject, then weakens at the first join.
        let mut located = vec![];
        for needed in &c.imports {
            let pair = checked[..i]
                .iter()
                .enumerate()
                .find_map(|(b, c)| c.exports.iter().position(|x| x == needed).map(|e| (b, e)))
                .ok_or_else(|| eyre::eyre!("missing earlier export for batch {i}"))?;
            located.push(pair);
        }
        let context = if located.is_empty() {
            subjects[i]
        } else {
            root
        };
        for ((b, e), needed) in located.into_iter().zip(&c.imports) {
            let mut path = branch(&leaves[b], e);
            path.extend(branch(&subjects, b));
            openings.push(Opening {
                core: core(needed),
                path,
            });
        }
        imports += openings.len();
        let proof = vlean_spike::kernel::circuit::prove(&engine, &pk, &k.traces(&certs[i], &vk)?)?;
        let qs = c.exports.iter().map(payload).collect::<Vec<_>>();
        let p = link.prove(
            &proof,
            &Boundary {
                before: context,
                anchor: context,
                anchor_path: &[],
                append: false,
                imports: &openings,
                export_payloads: &qs,
            },
        )?;
        Engine::new(link.pk.params.clone())
            .verify(&link.pk.get_vk(), &p)
            .map_err(|e| eyre::eyre!("{e:?}"))?;
        assert_eq!(subject(&p), subjects[i]);
        links.push(p);
    }
    ensure!(imports > 0, "fixture has no cross-batch imports");
    let suffixes: Vec<_> = checked
        .iter()
        .enumerate()
        .map(|(i, c)| {
            if c.imports.is_empty() {
                branch(&subjects, i)
            } else {
                vec![]
            }
        })
        .collect();
    let left = first.prove(&links[..2], root, &[&suffixes[0], &suffixes[1]])?;
    let right = first.prove(&links[2..], root, &[&suffixes[2], &suffixes[3]])?;
    let final_proof = recursive.join(&[left.clone(), right], root, [&[], &[]])?;
    let close = |p: &Proof<SC>, pins: &ExpectedKeys, root| {
        vlean_join::verify_root(&trusted_first, &trusted_recursive, p, pins, root)
    };
    close(&final_proof, &pins, root)?;
    for (idx, value, reason) in [
        (0, 0, "root flag or depth"),
        (49, 257, "root flag or depth"),
        (50, 9, "unused root key"),
        (49, 2, "cached commitment"),
    ] {
        let mut bad = final_proof.clone();
        bad.public_values[0][idx] = F::from_u32(value);
        assert!(close(&bad, &pins, root)
            .unwrap_err()
            .to_string()
            .contains(reason));
    }
    let mut wrong_layer = pins;
    wrong_layer.join_recursive.vk_pre_hash[0] += F::ONE;
    assert!(close(&final_proof, &wrong_layer, root)
        .unwrap_err()
        .to_string()
        .contains("VK pre-hash"));
    let mut extra_cache = final_proof.clone();
    extra_cache.trace_vdata[0]
        .as_mut()
        .unwrap()
        .cached_commitments
        .push(pins.kernel.cached_commit);
    assert!(close(&extra_cache, &pins, root)
        .unwrap_err()
        .to_string()
        .contains("cached commitment"));
    assert_ne!(subject(&final_proof), subject(&links[0]));
    assert!(close(&links[0], &pins, root).is_err());
    assert!(close(&left, &pins, root).is_err());
    assert!(close(&final_proof, &pins, hash::empty()).is_err());
    let mut wrong = pins;
    wrong.kernel.vk_pre_hash[0] += F::ONE;
    assert!(close(&final_proof, &wrong, root).is_err());
    // Two independent, one-level paths with the same endpoint.
    let pair = hash::node(&subjects[0], &subjects[0]);
    let levels = [Level {
        sibling: subjects[0],
        current_on_right: false,
    }];
    let both = first.prove(
        &[links[0].clone(), links[0].clone()],
        pair,
        &[&levels, &levels],
    )?;
    close(&both, &pins, pair)?;
    let mut extra = first.proving_ctx(&links[..1], subjects[0], &[&[]])?;
    for id in [42, 44] {
        extra.per_trace.push((
            id,
            AirProvingContext::simple_no_pis(RowMajorMatrix::new(vec![F::ZERO], 1)),
        ));
    }
    extra.per_trace.sort_by_key(|(i, _)| *i);
    let internal = Engine::new(first.proving_key().params.clone());
    let with_reserved = internal
        .prove(
            &internal
                .device()
                .transport_pk_to_device(first.proving_key()),
            extra,
        )
        .map_err(|e| eyre::eyre!("{e:?}"))?;
    close(&with_reserved, &pins, subjects[0])?;
    let lifted_reserved = recursive.prove(&[with_reserved], subjects[0], &[&[]])?;
    close(&lifted_reserved, &pins, subjects[0])?;
    let lift = first.lift(&links[0], subjects[0], &[])?;
    close(&lift, &pins, subjects[0])?;
    assert!(close(&lift, &pins, root)
        .unwrap_err()
        .to_string()
        .contains("subject or context"));
    let lift = recursive.prove(&[lift], subjects[0], &[&[]])?;
    close(&lift, &pins, subjects[0])?;
    let deep = recursive.prove(std::slice::from_ref(&lift), subjects[0], &[&[]])?;
    close(&deep, &pins, subjects[0])?;
    for depth in [255, 256, 257] {
        let mut altered = deep.clone();
        altered.public_values[0][49] = F::from_u32(depth);
        // Preserve all initialized pairs, closure and actual J cache. The
        // first two profiles reach STARK verification of the altered PV.
        let reason = if depth <= 256 {
            "root STARK"
        } else {
            "root flag or depth"
        };
        assert!(close(&altered, &pins, subjects[0])
            .unwrap_err()
            .to_string()
            .contains(reason));
    }
    for pair_children in [[deep.clone(), lift.clone()], [lift, deep]] {
        let p = recursive.prove(&pair_children, pair, &[&levels, &levels])?;
        close(&p, &pins, pair)?;
    }
    let mut empty = certs[0].clone();
    empty.exports.clear();
    let proof = vlean_spike::kernel::circuit::prove(&engine, &pk, &k.traces(&empty, &vk)?)?;
    let expected = hash::node(&subjects[0], &hash::empty());
    let empty = link.prove(
        &proof,
        &Boundary {
            before: expected,
            anchor: expected,
            anchor_path: &[],
            append: false,
            imports: &[],
            export_payloads: &[],
        },
    )?;
    let p = first.prove(
        &[links[0].clone(), empty],
        expected,
        &[
            &[Level {
                sibling: hash::empty(),
                current_on_right: false,
            }],
            &[],
        ],
    )?;
    close(&p, &pins, expected)?;
    Ok(())
}
