//! Link and join layers over toy kernel proofs: key repetition, a tree of at least three levels,
//! and native verification of the top proof against expected key commitments.

use std::sync::Arc;

use openvm_continuations::circuit::inner::VerifierCircuitType;
use openvm_recursion_circuit::system::check_param_compatibility;
use openvm_stark_backend::{
    proof::Proof, test_utils::test_system_params_small, StarkEngine, SystemParams,
};
use vlean_spike::{
    agg::{air::VleanPvs, verify_root, AggProver, ChildKind, ExpectedKeys, RootError, EMPTY},
    kernel::{circuit, circuit::KernelCircuit, examples, witness::compress},
    Engine, SC,
};

fn kernel_params() -> SystemParams {
    test_system_params_small(2, 10, 3)
}

fn agg_params() -> SystemParams {
    let mut p = test_system_params_small(2, 17, 3);
    p.max_constraint_degree = 4;
    p
}

type KernelSetup = (
    Arc<openvm_stark_backend::keygen::types::MultiStarkVerifyingKey<SC>>,
    Vec<Proof<SC>>,
    Vec<[vlean_spike::F; 8]>,
    [vlean_spike::F; 8],
);

fn kernel_proofs() -> KernelSetup {
    let engine = Engine::new(kernel_params());
    let kc = KernelCircuit::new(0);
    let (pk, vk) = kc.keygen(&engine);
    let batches = [
        examples::full(),
        examples::beta_only(1),
        examples::beta_only(2),
        examples::beta_only(3),
    ];
    let imports = batches[0].imports_digest();
    let mut proofs = vec![];
    let mut exports = vec![];
    for b in &batches {
        assert_eq!(b.imports_digest(), imports);
        let (traces, left) = b.build_traces(&kc, &vk, |_| {});
        assert!(left.is_empty());
        let p = circuit::prove(&engine, &pk, &traces).unwrap();
        engine.verify(&vk, &p).unwrap();
        proofs.push(p);
        exports.push(b.exports_digest());
    }
    (Arc::new(vk), proofs, exports, imports)
}

#[test]
fn tree_of_toy_proofs() {
    check_param_compatibility(&kernel_params(), &agg_params(), &agg_params());
    let (kvk, kproofs, exports, imports) = kernel_proofs();

    let link = AggProver::new(kvk.clone(), agg_params(), VerifierCircuitType::Leaf);
    let j1 = AggProver::new(
        link.vk.clone(),
        agg_params(),
        VerifierCircuitType::InternalForLeaf,
    );
    let j2 = AggProver::new(
        j1.vk.clone(),
        agg_params(),
        VerifierCircuitType::InternalRecursive,
    );
    let j3 = AggProver::new(
        j2.vk.clone(),
        agg_params(),
        VerifierCircuitType::InternalRecursive,
    );

    // Key repetition: link, join-for-link, and recursive join differ; the recursive join key is a
    // fixed point.
    let hashes = [&link, &j1, &j2, &j3].map(|p| p.vk.pre_hash);
    println!(
        "pre-hashes: link {:?}\n j1 {:?}\n j2 {:?}\n j3 {:?}",
        hashes[0], hashes[1], hashes[2], hashes[3]
    );
    assert_ne!(hashes[0], hashes[1]);
    assert_ne!(hashes[1], hashes[2]);
    assert_eq!(
        hashes[2], hashes[3],
        "recursive join key is not a fixed point"
    );
    assert_eq!(link.vk.inner.per_air.len(), j2.vk.inner.per_air.len());
    println!(
        "AIRs: kernel {}, aggregation {}",
        kvk.inner.per_air.len(),
        j2.vk.inner.per_air.len()
    );

    // Level 1: link.
    link.debug(&[kproofs[0].clone()], ChildKind::Kernel);
    let l: Vec<_> = kproofs
        .iter()
        .map(|p| {
            link.prove(std::slice::from_ref(p), ChildKind::Kernel)
                .unwrap()
        })
        .collect();
    for p in &l {
        link.engine.verify(&link.vk, p).unwrap();
    }
    // Level 2: join over link proofs.
    let a = j1
        .prove(&[l[0].clone(), l[1].clone()], ChildKind::Standard)
        .unwrap();
    let b = j1
        .prove(&[l[2].clone(), l[3].clone()], ChildKind::Standard)
        .unwrap();
    // Level 3: recursive join over join-for-link proofs.
    let r1 = j2.prove(&[a, b], ChildKind::Standard).unwrap();
    // Levels 4 and 5: recursive join over its own proofs, unary and binary.
    let r2 = j2
        .prove(std::slice::from_ref(&r1), ChildKind::RecursiveSelf)
        .unwrap();
    let r3 = j2
        .prove(&[r2.clone(), r2.clone()], ChildKind::RecursiveSelf)
        .unwrap();

    let expected = ExpectedKeys {
        kernel: link.vk_commit(false),
        link: j1.vk_commit(false),
        join_for_link: j2.vk_commit(false),
        join_recursive: j2.vk_commit(true),
    };
    let leaf = |i: usize| compress(exports[i], EMPTY);
    let s1 = compress(compress(leaf(0), leaf(1)), compress(leaf(2), leaf(3)));
    let s2 = compress(s1, EMPTY);
    let s3 = compress(s2, s2);
    for (proof, subject, depth) in [(&r1, s1, 1), (&r2, s2, 2), (&r3, s3, 3)] {
        let st = VleanPvs {
            subject,
            context: imports,
        };
        verify_root(&j2.vk, proof, &expected, &st).unwrap();
        println!("root at recursion depth {depth} verified");
    }

    // The native verifier rejects wrong expectations.
    let st1 = VleanPvs {
        subject: s1,
        context: imports,
    };
    let mut wrong = expected;
    wrong.kernel.vk_pre_hash[0] += vlean_spike::F::ONE;
    assert!(matches!(
        verify_root(&j2.vk, &r1, &wrong, &st1),
        Err(RootError::KeyMismatch("kernel"))
    ));
    let mut wrong = expected;
    wrong.join_recursive.cached_commit[0] += vlean_spike::F::ONE;
    assert!(matches!(
        verify_root(
            &j2.vk,
            &r2,
            &wrong,
            &VleanPvs {
                subject: s2,
                context: imports
            }
        ),
        Err(RootError::KeyMismatch(_))
    ));
    let bad_st = VleanPvs {
        subject: s2,
        context: imports,
    };
    assert!(matches!(
        verify_root(&j2.vk, &r1, &expected, &bad_st),
        Err(RootError::Statement)
    ));

    // A join whose children have different contexts is rejected.
    let other = {
        let engine = Engine::new(kernel_params());
        let kc = KernelCircuit::new(0);
        let (pk, vk) = kc.keygen(&engine);
        let mut b = examples::beta_only(1);
        let extra = b.cnst(2);
        b.import(3, extra);
        assert_ne!(b.imports_digest(), imports);
        let (traces, left) = b.build_traces(&kc, &vk, |_| {});
        assert!(left.is_empty());
        let p = circuit::prove(&engine, &pk, &traces).unwrap();
        link.prove(&[p], ChildKind::Kernel).unwrap()
    };
    let mixed = [l[0].clone(), other];
    let debug = quiet(|| j1.debug(&mixed, ChildKind::Standard));
    assert!(debug.is_err(), "join of different contexts passed debug");
    let proved = quiet(|| j1.prove(&mixed, ChildKind::Standard));
    match proved {
        Ok(Ok(p)) => assert!(
            j1.engine.verify(&j1.vk, &p).is_err(),
            "join of different contexts verified"
        ),
        _ => println!("join of different contexts: prover refused"),
    }
}

fn quiet<R>(f: impl FnOnce() -> R) -> std::thread::Result<R> {
    let hook = std::panic::take_hook();
    std::panic::set_hook(Box::new(|_| {}));
    let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(f));
    std::panic::set_hook(hook);
    r
}

use p3_field::PrimeCharacteristicRing;
