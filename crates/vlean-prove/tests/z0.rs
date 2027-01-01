//! The Z0 circuit under its own proof system, and under the stock one, which hides nothing and is
//! faster. The join proof is that of the published RH claim, whose theorem is ten levels deep.
use eyre::{ensure, eyre, OptionExt, Result};
use openvm_stark_backend::{
    codec::{Decode, Encode},
    keygen::{
        types::{MultiStarkProvingKey, MultiStarkVerifyingKey},
        MultiStarkKeygenBuilder,
    },
    proof::Proof,
    prover::{DeviceDataTransporter, ProvingContext, TraceCommitter},
    StarkEngine,
};
use openvm_stark_sdk::config::internal_params_with_100_bits_security;
use p3_field::{PrimeCharacteristicRing, PrimeField32};
use p3_matrix::dense::RowMajorMatrix;
use serde::{Deserialize, Serialize};
use std::{borrow::BorrowMut, path::Path, sync::OnceLock};
use vlean_circuit::{Engine as Stark, SC};
use vlean_hash::{self as h, Digest, F};
use vlean_join::JoinKey;
use vlean_link::Level;
use vlean_prove::{
    z0::{normalize, tables, Item, Theorem},
    JoinProver, Mode,
};
use vlean_verify::{
    bundle::AxiomSet,
    wire::{Document, Hex},
};
use vlean_z0::{
    air::{EntryRow, StatementRow},
    first_table, Backend, Circuit, Engine, System, JOIN_AIR, STATEMENT_AIR, Z0,
};

struct Stock;

#[derive(Serialize, Deserialize)]
struct Key {
    vk: MultiStarkVerifyingKey<SC>,
    log_heights: Vec<usize>,
    join: Digest,
}

impl Engine for Stock {
    type ProvingKey = MultiStarkProvingKey<SC>;
    type VerifyingKey = Key;

    fn keygen(circuit: &Circuit) -> Result<(Self::ProvingKey, Key)> {
        let engine = Stark::new(internal_params_with_100_bits_security());
        let mut builder = MultiStarkKeygenBuilder::new(engine.config().clone());
        for air in &circuit.airs {
            builder.add_required_air(air.clone());
        }
        let pk = builder.generate_pk()?;
        for (i, air) in pk.per_air.iter().enumerate() {
            let public = if i == STATEMENT_AIR { 16 } else { 0 };
            let cached = usize::from(i == JOIN_AIR);
            let layout = &air.vk.params;
            ensure!(
                layout.num_public_values == public && layout.width.cached_mains.len() == cached,
                "AIR {i} has another layout"
            );
            ensure!(
                i < first_table() || air.vk.max_constraint_degree <= 3,
                "AIR {i} has the degree {}",
                air.vk.max_constraint_degree
            );
        }
        let key = Key {
            vk: pk.get_vk(),
            log_heights: circuit.log_heights.clone(),
            join: commit(&circuit.cached[0].1, &pk)?,
        };
        Ok((pk, key))
    }

    fn prove(pk: &Self::ProvingKey, tables: ProvingContext<Backend>) -> Result<Vec<u8>> {
        let engine = Stark::new(pk.params.clone());
        let proof = engine
            .prove(&engine.device().transport_pk_to_device(pk), tables)
            .map_err(|e| eyre!("{e:?}"))?;
        Ok(proof.encode_to_vec()?)
    }

    fn verify(key: &Key, public_values: &[Vec<F>], proof: &[u8]) -> Result<()> {
        let proof = Proof::<SC>::decode_from_bytes(proof)?;
        ensure!(proof.public_values == public_values, "public values");
        for (i, table) in proof.trace_vdata.iter().enumerate() {
            let table = table.as_ref().ok_or_eyre("a table is missing")?;
            ensure!(
                key.log_heights.get(i) == Some(&table.log_height),
                "height of AIR {i}"
            );
            let cached = if i == JOIN_AIR { &[key.join][..] } else { &[] };
            ensure!(table.cached_commitments == cached, "fixed table of AIR {i}");
        }
        Stark::new(key.vk.inner.params.clone())
            .verify(&key.vk, &proof)
            .map_err(|e| eyre!("{e:?}"))
    }
}

/// The commitment of the stock proof system to a cached table.
fn commit(table: &RowMajorMatrix<F>, pk: &MultiStarkProvingKey<SC>) -> Result<Digest> {
    let engine = Stark::new(pk.params.clone());
    let (commitment, _) = engine
        .device()
        .commit(&[table])
        .map_err(|e| eyre!("{e:?}"))?;
    Ok(commitment)
}

struct Setup {
    recursive: JoinKey,
    z0: Z0,
    pk: MultiStarkProvingKey<SC>,
    key: Key,
    claim: Claim,
}

/// The published claim: a join proof and the place of its theorem.
struct Claim {
    proof: Proof<SC>,
    theorem: Theorem,
    path: Vec<Level>,
}

fn claim() -> Result<Claim> {
    let path = "../../examples/riemann-hypothesis/riemannHypothesis.vclaim";
    let doc = Document::load(&Path::new(env!("CARGO_MANIFEST_DIR")).join(path))?;
    let opening = doc.openings().next().ok_or_eyre("the claim is empty")?;
    let theorem = Theorem {
        universes: opening.decl[0].1[0],
        name: opening.decl[0].2[0].digest(),
        ty: opening.decl[0].2[1].digest(),
        incoming: AxiomSet::from_addresses(opening.axioms)?.bits(),
        permitted: AxiomSet::ALL.bits(),
    };
    let level = |(side, sibling): &(u8, Hex)| Level {
        sibling: sibling.digest(),
        current_on_right: *side == 1,
    };
    Ok(Claim {
        proof: Proof::decode_from_bytes(doc.proof_bytes()?)?,
        theorem,
        path: opening.path.iter().map(level).collect(),
    })
}

fn setup() -> &'static Setup {
    static SETUP: OnceLock<Setup> = OnceLock::new();
    let make = || -> Result<Setup> {
        let axioms = AxiomSet::ALL.addresses();
        let axioms = [0, 1, 2].map(|i: usize| axioms[i].digest());
        let (first, recursive) = vlean_join::generate_keys()?;
        let z0 = Z0::new(&first, &recursive, axioms)?;
        let (pk, key) = Stock::keygen(&z0.circuit)?;
        ensure!(key.join == z0.join.commitment, "commitment to the join key");
        // A verifier reads its key.
        let key = serde_json::from_slice(&serde_json::to_vec(&key)?)?;
        Ok(Setup {
            recursive,
            z0,
            pk,
            key,
            claim: claim()?,
        })
    };
    SETUP.get_or_init(|| make().unwrap())
}

fn leaf(theorem: &Theorem, bits: u8) -> Digest {
    let hashes = h::theorem(theorem.universes, &theorem.name, &theorem.ty).unwrap();
    let set = setup().z0.axiom_sets[usize::from(bits)];
    h::leaf(&h::core(&hashes.address, &hashes.info, &set))
}

/// A tree with the theorem and `others` more places next to its path, each at another depth. It is
/// proved by the join circuit and normalized.
fn selection(theorem: Theorem, others: usize) -> Result<(Proof<SC>, Vec<Item>, Digest)> {
    let Claim { proof, path, .. } = &setup().claim;
    let mut current = leaf(&theorem, theorem.incoming);
    let mut openings = vec![(current, path.clone())];
    let mut beside = Vec::new();
    for (i, level) in path.iter().enumerate() {
        let mut turned = path[i..].to_vec();
        turned[0] = Level {
            sibling: current,
            current_on_right: !level.current_on_right,
        };
        beside.push((level.sibling, turned));
        current = if level.current_on_right {
            h::node(&level.sibling, &current)
        } else {
            h::node(&current, &level.sibling)
        };
    }
    openings.extend(beside.iter().cycle().take(others).cloned());
    let shape = postorder(0, openings.len());
    let opened: Vec<_> = shape
        .iter()
        .map(|token| match *token {
            Some(i) => vlean_prove::Item::Open(openings[i].0, &openings[i].1),
            None => vlean_prove::Item::Branch,
        })
        .collect();
    let recursive = &setup().recursive;
    let joined = recursive.prove(std::slice::from_ref(proof), Mode::Rearrange(&opened))?;
    let items = shape
        .iter()
        .map(|token| match *token {
            Some(0) => Item::Theorem(theorem),
            Some(i) => Item::Copy(openings[i].0),
            None => Item::Branch,
        })
        .collect();
    let mut leaves: Vec<_> = openings.iter().map(|(root, _)| *root).collect();
    leaves[0] = leaf(&theorem, theorem.permitted);
    Ok((normalize(recursive, joined)?, items, h::leaf_tree(&leaves)))
}

fn postorder(from: usize, n: usize) -> Vec<Option<usize>> {
    if n == 1 {
        return vec![Some(from)];
    }
    let left = h::largest_power_of_two_below(n);
    let mut out = postorder(from, left);
    out.extend(postorder(from + left, n - left));
    out.push(None);
    out
}

/// Whether the verifier takes a proof of these tables for their own public values. The stock
/// prover can notice that a witness is wrong.
fn accepted(tables: ProvingContext<Backend>) -> bool {
    let Setup { pk, key, .. } = setup();
    let public: Vec<_> = tables
        .per_trace
        .iter()
        .map(|t| t.1.public_values.clone())
        .collect();
    let prove = std::panic::AssertUnwindSafe(|| Stock::prove(pk, tables));
    match std::panic::catch_unwind(prove) {
        Ok(Ok(proof)) => Stock::verify(key, &public, &proof).is_ok(),
        _ => false,
    }
}

#[test]
fn z0_accepts_openings_of_any_depth_and_number() -> Result<()> {
    let Setup {
        z0, pk, key, claim, ..
    } = setup();
    let mut sizes = Vec::new();
    for others in [0, 4, 63] {
        let (child, items, after) = selection(claim.theorem, others)?;
        let proof = Stock::prove(pk, tables(z0, &child, &items)?)?;
        let public = z0.public_values(h::empty(), after);
        Stock::verify(key, &public, &proof)?;
        for i in [0, 15] {
            let mut other = public.clone();
            other[STATEMENT_AIR][i] += F::ONE;
            assert!(Stock::verify(key, &other, &proof).is_err(), "limb {i}");
        }
        sizes.push(proof.len());
    }
    assert!(sizes.windows(2).all(|pair| pair[0] == pair[1]), "{sizes:?}");
    Ok(())
}

/// The published theorem at the end of `levels` branches, after an assumed neighbour if there is
/// one. It is selected from there, proved by the join circuit.
fn moved(levels: usize, assumed: Option<Digest>) -> Result<Proof<SC>> {
    let Setup {
        recursive, claim, ..
    } = setup();
    let theorem = leaf(&claim.theorem, claim.theorem.incoming);
    let open = |proof: Proof<SC>, path: &[Level]| {
        let item = vlean_prove::Item::Open(theorem, path);
        recursive.prove(&[proof], Mode::Rearrange(&[item]))
    };
    let mut proof = open(claim.proof.clone(), &claim.path)?;
    if levels > 0 {
        let mut items = vec![vlean_prove::Item::Empty; levels];
        items.push(vlean_prove::Item::Open(theorem, &[]));
        items.extend(vec![vlean_prove::Item::Branch; levels]);
        proof = recursive.prove(&[proof], Mode::Rearrange(&items))?;
    }
    let beside = |sibling, current_on_right| Level {
        sibling,
        current_on_right,
    };
    let mut path = vec![beside(h::empty(), true); levels];
    if let Some(neighbour) = assumed {
        let place = beside(neighbour, false);
        proof = recursive.prove(&[proof], Mode::Replace(&[place]))?;
        path.push(place);
    }
    open(proof, &path)
}

/// Its own proof system shows neither how deep a theorem was nor whether anything is assumed.
#[test]
fn z0_hides_where_a_theorem_was() -> Result<()> {
    let Setup {
        z0,
        recursive,
        claim,
        ..
    } = setup();
    let (pk, key) = System::keygen(&z0.circuit)?;
    let neighbour = h::hash_tagged(h::tag::LEAF, &[], &[h::empty()])?;
    let after = leaf(&claim.theorem, claim.theorem.permitted);
    let items = [Item::Theorem(claim.theorem)];
    let mut proofs = Vec::new();
    for (levels, assumed) in [(0, None), (256, None), (3, Some(neighbour))] {
        let child = normalize(recursive, moved(levels, assumed)?)?;
        let proof = System::prove(&pk, tables(z0, &child, &items)?)?;
        let before = assumed.map_or(h::empty(), |root| h::node(&h::empty(), &root));
        System::verify(&key, &z0.public_values(before, after), &proof)?;
        for (before, after) in [(after, after), (before, before)] {
            let other = z0.public_values(before, after);
            assert!(System::verify(&key, &other, &proof).is_err());
        }
        proofs.push(proof);
    }
    assert!(proofs.iter().all(|proof| proof.len() == proofs[0].len()));
    let child = normalize(recursive, claim.proof.clone())?;
    let after = child.public_values[1][8..].try_into()?;
    let make = || System::prove(&pk, tables(z0, &child, &[Item::Copy(after)])?);
    let twice = [make()?, make()?];
    assert_ne!(twice[0], twice[1], "a proof has fresh randomness");
    assert_eq!(twice[0].len(), proofs[0].len(), "a lift looks like a claim");
    let error = moved(257, None).err().ok_or_eyre("a path of 257 levels")?;
    assert!(error.to_string().contains("256 levels"), "{error}");
    Ok(())
}

/// A claim that rests on another one becomes a proof from the empty tree, which looks like that of a
/// claim that rests on none.
#[test]
fn z0_proofs_are_hidden_in_a_recursive_one() -> Result<()> {
    use vlean_zk_rec::{
        vlean_ops::RearrangeTree,
        z_frame::ChildKind,
        zk_frame_builder::{
            prove_z, prove_z1, verify_z, ChildProofInput, ZFrameKeys, ZOpWitness,
            DEFAULT_Z_REC_LOG_FINAL, DEFAULT_Z_REC_LOG_HEIGHTS,
        },
    };
    let Setup {
        z0,
        recursive,
        claim,
        ..
    } = setup();
    let clock = std::time::Instant::now();
    let lap = |what: &str| eprintln!("{:7.1} s  {what}", clock.elapsed().as_secs_f64());
    let (pk, key) = System::keygen(&z0.circuit)?;
    lap("Z0 key");
    let axioms = AxiomSet::ALL.addresses();
    let axioms = [0, 1, 2].map(|i: usize| axioms[i].digest());
    let keys = ZFrameKeys::generate(
        &key,
        &axioms,
        &DEFAULT_Z_REC_LOG_HEIGHTS,
        DEFAULT_Z_REC_LOG_FINAL,
    )?;
    lap("Z keys");
    let empty = h::empty();
    let after = leaf(&claim.theorem, claim.theorem.permitted);
    let assumed = h::node(&empty, &after);
    let lift = |assume: bool| -> Result<Vec<u8>> {
        let (levels, neighbour, before) = if assume {
            (1, Some(after), assumed)
        } else {
            (0, None, empty)
        };
        let child = normalize(recursive, moved(levels, neighbour)?)?;
        lap("join proof");
        let items = [Item::Theorem(claim.theorem)];
        let proof = System::prove(&pk, tables(z0, &child, &items)?)?;
        lap("Z0");
        let (proof, _) = prove_z1(&keys, &key, before, after, &proof)?;
        lap("Z1");
        Ok(proof)
    };
    let input = |kind, before, after, proof_bytes| ChildProofInput {
        kind,
        before,
        after,
        proof_bytes,
    };
    let recurse = |what: &str,
                   first: &ChildProofInput<'_>,
                   second: Option<&ChildProofInput<'_>>,
                   op: ZOpWitness,
                   after: Digest|
     -> Result<Vec<u8>> {
        let (proof, _) = prove_z(&keys, first, second, &op)?;
        lap(what);
        verify_z(&keys.vk_z, &keys.release_pvs, empty, after, &proof)?;
        lap("verified");
        Ok(proof)
    };
    // The claim that is taken in, as it is published, and what the other one assumes.
    let first = lift(false)?;
    let first = input(ChildKind::Z1, empty, after, &first);
    let public = recurse("Z identity", &first, None, ZOpWitness::Identity, after)?;
    let public_input = input(ChildKind::Z, empty, after, &public);
    let tree = RearrangeTree::Branch(
        Box::new(RearrangeTree::Empty),
        Box::new(RearrangeTree::Open {
            leaf: after,
            path: Vec::new(),
        }),
    );
    let tree = ZOpWitness::Rearrange(tree);
    let provided = recurse("Z rearrange", &public_input, None, tree, assumed)?;
    let second = lift(true)?;
    let second = input(ChildKind::Z1, assumed, after, &second);
    let provided = input(ChildKind::Z, empty, assumed, &provided);
    let hidden = recurse(
        "Z replace",
        &provided,
        Some(&second),
        ZOpWitness::Replace,
        after,
    )?;
    let both = h::node(&after, &after);
    recurse(
        "Z join",
        &public_input,
        Some(&first),
        ZOpWitness::JoinEmpty,
        both,
    )?;
    assert_eq!(public.len(), hidden.len());
    for (before, after) in [(assumed, after), (empty, both)] {
        let wrong = verify_z(&keys.vk_z, &keys.release_pvs, before, after, &hidden);
        assert!(wrong.is_err());
    }
    let mut pins = keys.release_pvs;
    pins[47] += F::ONE;
    assert!(verify_z(&keys.vk_z, &pins, empty, after, &hidden).is_err());
    Ok(())
}

/// The recursive key and its pins in the verifier. With `VLEAN_BLESS` set, write them.
#[test]
fn z0_recursive_key() -> Result<()> {
    use vlean_zk_rec::zk_frame_builder::{
        ZFrameKeys, DEFAULT_Z_REC_LOG_FINAL, DEFAULT_Z_REC_LOG_HEIGHTS,
    };
    let (_, key) = System::keygen(&setup().z0.circuit)?;
    let axioms = AxiomSet::ALL.addresses();
    let axioms = [0, 1, 2].map(|i: usize| axioms[i].digest());
    let keys = ZFrameKeys::generate(
        &key,
        &axioms,
        &DEFAULT_Z_REC_LOG_HEIGHTS,
        DEFAULT_Z_REC_LOG_FINAL,
    )?;
    let pins = keys
        .release_pvs
        .map(|limb| limb.as_canonical_u32().to_le_bytes());
    embedded("z_key.bin", &bincode::serialize(&keys.vk_z)?)?;
    embedded("z_pins.bin", pins.as_flattened())
}

/// Compare a file of the verifier, or write it if `VLEAN_BLESS` is set.
fn embedded(file: &str, bytes: &[u8]) -> Result<()> {
    let path = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../vlean-verify/src/release")
        .join(file);
    if std::env::var_os("VLEAN_BLESS").is_some() {
        std::fs::write(path, bytes)?;
        return Ok(());
    }
    ensure!(
        std::fs::read(path)? == bytes,
        "{file} differs. Once the release has shipped, another key needs another number"
    );
    Ok(())
}

/// The key in the verifier is that of the circuit. With `VLEAN_BLESS` set, write it.
#[test]
fn z0_key() -> Result<()> {
    let (_, key) = System::keygen(&setup().z0.circuit)?;
    embedded("z0_key.bin", &bincode::serialize(&key)?)
}

#[test]
fn z0_lifts_a_join_proof_as_it_is() -> Result<()> {
    let Setup {
        z0,
        recursive,
        claim,
        ..
    } = setup();
    let child = normalize(recursive, claim.proof.clone())?;
    let after: Digest = child.public_values[1][8..].try_into()?;
    let tables = tables(z0, &child, &[Item::Copy(after)])?;
    assert_eq!(
        tables.per_trace[STATEMENT_AIR].1.public_values,
        [h::empty(), after].concat()
    );
    assert!(accepted(tables));
    Ok(())
}

#[test]
fn z0_refuses_wrong_witnesses() -> Result<()> {
    let Setup { z0, claim, .. } = setup();
    let (child, items, _) = selection(claim.theorem, 1)?;
    assert!(
        tables(z0, &child, &items[..1]).is_err(),
        "the items are another tree"
    );
    assert!(
        tables(z0, &claim.proof, &[Item::Copy(h::empty())]).is_err(),
        "the join proof is not normalized"
    );

    // All hashes of a permitted set are in the witness, whatever the set is. So a wrong set is
    // refused for itself.
    let edited = |permitted: u8, edit: &dyn Fn(&mut EntryRow<F>)| -> Result<bool> {
        let mut items = items.clone();
        items[0] = Item::Theorem(Theorem {
            permitted,
            ..claim.theorem
        });
        let mut tables = tables(z0, &child, &items)?;
        let width = EntryRow::<u8>::width();
        let table = &mut tables.per_trace[first_table() + 1].1.common_main;
        edit(table.values[..width].borrow_mut());
        Ok(accepted(tables))
    };
    let all = AxiomSet::ALL.bits();
    assert_eq!(claim.theorem.incoming, all, "the fixture uses every axiom");
    assert!(edited(all, &|_| ())?);
    assert!(!edited(0, &|_| ())?, "fewer axioms than are used");
    for k in 0..3 {
        assert!(!edited(all ^ 1 << k, &|_| ())?, "without axiom {k}");
    }
    assert!(
        !edited(0, &|row| row.bits[1] = [F::ONE; 3])?,
        "bits of another set than the permitted one"
    );
    assert!(
        !edited(0, &|row| row.bits[0] = [F::ZERO; 3])?,
        "bits of another set than the incoming one"
    );
    assert!(
        !edited(all, &|row| row.info[1][0] += F::ONE)?,
        "another info"
    );
    assert!(
        !edited(all, &|row| row.name[0] += F::ONE)?,
        "a preimage of another address"
    );
    assert!(!edited(all, &|row| row.on = F::ZERO)?, "an unused row");

    // Another root for the child.
    let mut tables = tables(z0, &child, &items)?;
    let width = StatementRow::<u8>::width();
    let table = &mut tables.per_trace[STATEMENT_AIR].1.common_main;
    let row: &mut StatementRow<F> = table.values[..width].borrow_mut();
    row.joined[0] += F::ONE;
    assert!(!accepted(tables));
    Ok(())
}
