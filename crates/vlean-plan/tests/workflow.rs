//! Real kernel, link and join proofs. Run in the scope documented in section 10.14.
use eyre::{ensure, Result};
use openvm_stark_backend::{
    codec::Encode, proof::Proof, prover::DeviceDataTransporter, StarkEngine,
};
use p3_field::PrimeCharacteristicRing;
use std::{
    fs::{self, File},
    io::BufReader,
    path::{Path, PathBuf},
    process::Command,
};
use vlean_hash as h;
use vlean_plan::{Manifest, Plan};
use vlean_spike::{Engine, F, SC};
use vlean_verify::{AcceptedNode, Component, Export, Opening, UserPolicy, Verifier};

fn name(s: &str) -> Vec<Component> {
    vec![Component::Str(s.to_owned())]
}
fn cli(args: &[&Path]) -> Result<String> {
    let o = Command::new(env!("CARGO_BIN_EXE_vlean-plan"))
        .args(args)
        .output()?;
    ensure!(
        o.status.success(),
        "{}\n{}",
        String::from_utf8_lossy(&o.stdout),
        String::from_utf8_lossy(&o.stderr)
    );
    Ok(String::from_utf8(o.stdout)?)
}
fn opening(m: &Manifest, b: usize, i: usize) -> Result<Opening> {
    let e = &m.batches[b][i];
    Ok(Opening {
        address: e.address,
        axioms: e.axioms.clone(),
        axiom_set: h::to_u32s(&h::axiom_set(
            &e.axioms
                .iter()
                .copied()
                .map(h::from_u32s)
                .collect::<Vec<_>>(),
        )?),
        path: m.batch_opening(b, i)?,
    })
}

fn other_key(run: &Path, plan: &Plan) -> Result<Vec<u8>> {
    // A separate transcript key over the same AIRs and roots. Authenticate the sample
    // under that key before using it in the production verifier negative test.
    let (first, j) = vlean_join::generate_keys()?;
    let n = plan.nodes.last().unwrap();
    assert_eq!(n.layer, 2);
    let mut pk = j.proving_key().clone();
    pk.vk_pre_hash[0] += F::ONE;
    let vk = pk.get_vk();
    let e = Engine::new(pk.params.clone());
    let dest = run.join("other-key.proof");
    let check = |p: &Proof<SC>| {
        e.verify(&vk, p)
            .map_err(|e| eyre::eyre!("other key: {e:?}"))
    };
    if let Ok(buf) = fs::read(&dest) {
        if let Ok(p) = Proof::<SC>::decode_from_bytes_using_vk(&vk.inner, &buf) {
            if p.public_values[1][8..] == h::from_u32s(plan.manifest.after_root)
                && check(&p).is_ok()
            {
                return Ok(buf);
            }
        }
    }
    let children = n
        .children
        .iter()
        .map(|i| {
            Ok(Proof::<SC>::decode_from_bytes_using_vk(
                &first.proving_key().get_vk().inner,
                &fs::read(run.join(format!("joins/{i}.proof")))?,
            )?)
        })
        .collect::<Result<Vec<_>>>()?;
    let ctx = j.proving_ctx(&children, vlean_join::Mode::Replace(&[]))?;
    let p = e
        .prove(&e.device().transport_pk_to_device(&pk), ctx)
        .map_err(|e| eyre::eyre!("{e:?}"))?;
    check(&p)?;
    let buf = p.encode_to_vec()?;
    fs::write(dest, &buf)?;
    Ok(buf)
}
#[test]
fn verify_and_resume_phase_a() -> Result<()> {
    let dir = Path::new(env!("CARGO_MANIFEST_DIR"));
    let input = dir.join("../../tests/lean/PhaseA.ndjson");
    let records = dir.join("tests/data/phase-a.ndjson");
    let target = std::env::var_os("CARGO_TARGET_DIR")
        .map(PathBuf::from)
        .unwrap_or_else(|| dir.join("../../target"));
    let run = target.join("b3/phase-a");
    let p = Path::new;
    cli(&[
        p("plan"),
        &input,
        &run,
        p("--strict"),
        p("--rows"),
        p("80"),
        p("--memory-mib"),
        p("10240"),
        p("--coverage"),
        &records,
    ])?;
    cli(&[p("run"), &input, &run])?;
    let m: Manifest = serde_json::from_reader(File::open(run.join("manifest.json"))?)?;
    let readproof = || fs::read(run.join("final.proof"));
    assert!(m.batches.len() >= 3);
    let export = Export::read(BufReader::new(File::open(&input)?))?;
    let mut policy = UserPolicy {
        root: m.after_root,
        theorem: name("useAxiom"),
        allowed_axioms: vec![name("baseP"), name("baseProof")],
        before: vec![],
    };
    let mut w = opening(&m, 2, 2)?;
    let verifier = Verifier::local()?;
    let proof = readproof()?;
    assert!(
        !verifier
            .verify(&export, &policy, &w, &proof, None)?
            .conditional
    );
    let reject = |p: &UserPolicy, w: &Opening, b: &[u8]| {
        verifier
            .verify(&export, p, w, b, None)
            .err()
            .expect("must reject")
            .to_string()
    };
    // Same hashed statement and allowed list, distinct native rejection reasons.
    policy.theorem = name("idProof");
    assert_eq!(reject(&policy, &w, &proof), "theorem address");
    policy.theorem = name("useAxiom");
    let ax = w.axioms.pop().unwrap();
    assert_eq!(reject(&policy, &w, &proof), "axiom set digest");
    w.axioms.push(ax);
    let allowed = policy.allowed_axioms.pop().unwrap();
    assert_eq!(reject(&policy, &w, &proof), "axiom outside allowlist");
    policy.allowed_axioms.push(allowed);
    w.path[0].current_on_right = !w.path[0].current_on_right;
    assert_eq!(reject(&policy, &w, &proof), "theorem opening endpoint");
    w.path[0].current_on_right = !w.path[0].current_on_right;
    // The right half is a genuine open J0 proof. Its after root is the published root.
    let plan: Plan = serde_json::from_reader(File::open(run.join("plan.json"))?)?;
    let right = *plan.nodes.last().unwrap().children.last().unwrap();
    let right_proof = fs::read(run.join(format!("joins/{right}.proof")))?;
    assert_eq!(reject(&policy, &w, &right_proof), "before or after root");
    let left = plan.nodes.last().unwrap().children[0];
    let left_path = run.join(format!("joins/{left}.proof"));
    let left_proof = fs::read(&left_path)?;
    let closed = verifier.verify(&export, &policy, &w, &right_proof, Some(&left_proof))?;
    closed.require_unconditional()?;
    assert_eq!(closed.before_basis, "closed_prior");
    assert_eq!(closed.prior_proof_sha256.as_ref().unwrap().len(), 64);
    for invalid_prior in [&right_proof, &proof] {
        assert_eq!(
            verifier
                .verify(&export, &policy, &w, &right_proof, Some(invalid_prior))
                .err()
                .unwrap()
                .to_string(),
            "before or after root"
        );
    }
    // An interpreted assumption whose content the consumer knows cannot stand in for the full before tree.
    policy.before.push(AcceptedNode::Entry {
        declaration: name("baseP"),
        axioms: vec![name("baseP")],
    });
    assert_eq!(reject(&policy, &w, &right_proof), "before or after root");
    assert!(verifier
        .verify(&export, &policy, &w, &right_proof, Some(&left_proof))
        .err()
        .unwrap()
        .to_string()
        .contains("or a closed prior"));
    let premise = |s: &str, axioms: &[&str]| AcceptedNode::Entry {
        declaration: name(s),
        axioms: axioms.iter().map(|x| name(x)).collect(),
    };
    policy.before.extend([
        premise("baseProof", &["baseP", "baseProof"]),
        AcceptedNode::Branch,
        premise("polyId", &[]),
        AcceptedNode::Branch,
        premise("deltaId", &[]),
        AcceptedNode::Branch,
    ]);
    assert_eq!(
        reject(&policy, &w, &right_proof),
        "theorem check rests on explicit assumptions"
    );
    let conditional =
        verifier.verify_allow_assumptions(&export, &policy, &w, &right_proof, None)?;
    assert!(conditional.require_unconditional().is_err());
    assert_eq!(conditional.before_basis, "assumptions");
    assert!(conditional.theorem_assumption_index.is_none());
    assert!(conditional.assumed_axioms_missing_self.is_empty());
    assert!(conditional.conditional);
    assert_eq!(conditional.assumed_triples_in_leaf_order.len(), 4);
    for (triple, entry) in conditional
        .assumed_triples_in_leaf_order
        .iter()
        .zip(m.batches[..2].iter().flatten())
    {
        assert_eq!((triple.address, triple.info), (entry.address, entry.info));
        assert_eq!(
            triple.axiom_set,
            h::to_u32s(&h::axiom_set(
                &entry
                    .axioms
                    .iter()
                    .copied()
                    .map(h::from_u32s)
                    .collect::<Vec<_>>()
            )?)
        );
    }
    // The last link preserves a theorem already present among its seven premises.
    // Its unary lift supplies a section 7.6 proof of that conditional transition.
    policy.before.extend([
        premise("letId", &[]),
        premise("idProof", &[]),
        AcceptedNode::Branch,
        premise("useAxiom", &["baseP", "baseProof"]),
        AcceptedNode::Branch,
        AcceptedNode::Branch,
    ]);
    let self_case = |bytes: &[u8]| -> Result<()> {
        let checked = verifier.verify_allow_assumptions(&export, &policy, &w, bytes, None)?;
        ensure!(
            checked.theorem_assumption_index == Some(6),
            "assumed theorem occurrence"
        );
        ensure!(
            checked.require_unconditional().is_err(),
            "conditional result accepted as unconditional"
        );
        Ok(())
    };
    let sample = run.join("assumed-theorem.proof");
    if fs::read(&sample)
        .ok()
        .is_none_or(|buf| self_case(&buf).is_err())
    {
        let e = Engine::new(openvm_stark_sdk::config::app_params_with_100_bits_security(
            24,
        ));
        let (_, k) = vlean_circuit::KernelCircuit::new().keygen(&e);
        let l = vlean_link::LinkProver::new(std::sync::Arc::new(k))?;
        let last = Proof::<SC>::decode_from_bytes_using_vk(
            &l.pk.get_vk().inner,
            &fs::read(run.join("links/3.proof"))?,
        )?;
        drop(l);
        let (first, _) = vlean_join::generate_keys()?;
        let proof = first
            .prove(&[last], vlean_join::Mode::Replace(&[]))?
            .encode_to_vec()?;
        self_case(&proof)?;
        fs::write(sample, proof)?;
    }
    policy.before.clear();
    let link = fs::read(run.join("links/0.proof"))?;
    let msg = reject(&policy, &w, &link);
    assert_eq!(msg, "final proof does not use the join frame");
    let other = other_key(&run, &plan)?;
    assert!(reject(&policy, &w, &other).contains("root STARK"));
    fs::rename(&left_path, run.join("withheld-join.proof"))?;
    let report = cli(&[p("run"), &input, &run])?;
    fs::write(run.join("resume.ndjson"), &report)?;
    let created = report
        .lines()
        .map(serde_json::from_str::<serde_json::Value>)
        .collect::<Result<Vec<_>, _>>()?
        .into_iter()
        .filter(|v| v["created"] == true)
        .collect::<Vec<_>>();
    assert_eq!(created.len(), 1);
    assert_eq!(created[0]["stage"], "join");
    assert_eq!(created[0]["index"], left);
    verifier.verify(&export, &policy, &w, &readproof()?, None)?;
    Ok(())
}
