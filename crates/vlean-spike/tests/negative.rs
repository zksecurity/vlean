//! Negative tests of ROADMAP step 1. Each tampered derivation must be rejected by `engine.debug`
//! and by a real proof (the prover fails, or the proof does not verify).

use std::{
    borrow::BorrowMut,
    panic::{catch_unwind, AssertUnwindSafe},
};

use openvm_stark_backend::{test_utils::test_system_params_small, StarkEngine};
use p3_field::PrimeCharacteristicRing;
use vlean_spike::{
    interactions::Traces,
    kernel::{
        air_id,
        airs::ImportCols,
        circuit::{self, KernelCircuit},
        examples::{self, base, omega, Terms},
        witness::{Builder, Node, RedFact},
    },
    Engine, F,
};

fn engine() -> Engine {
    Engine::new(test_system_params_small(2, 10, 3))
}

#[derive(Debug, PartialEq)]
enum Outcome {
    Accepted,
    ProverFailed,
    VerifierRejected(String),
}

fn quiet<R>(f: impl FnOnce() -> R) -> std::thread::Result<R> {
    let hook = std::panic::take_hook();
    std::panic::set_hook(Box::new(|_| {}));
    let r = catch_unwind(AssertUnwindSafe(f));
    std::panic::set_hook(hook);
    r
}

/// Returns (debug accepted?, real-proof outcome).
fn run(kc: &KernelCircuit, b: &Builder, hook: impl FnOnce(&mut Traces)) -> (bool, Outcome) {
    run_in(&engine(), kc, b, hook)
}

fn run_in(
    engine: &Engine,
    kc: &KernelCircuit,
    b: &Builder,
    hook: impl FnOnce(&mut Traces),
) -> (bool, Outcome) {
    let (pk, vk) = kc.keygen(engine);
    let (traces, _unprovided) = b.build_traces(kc, &vk, hook);
    let debug_ok = quiet(|| circuit::debug(engine, kc, &traces)).is_ok();
    let outcome = match quiet(|| circuit::prove(engine, &pk, &traces)) {
        Err(p) => {
            println!(
                "  prover panicked: {:?}",
                p.downcast_ref::<String>()
                    .map(|s| s.as_str())
                    .or(p.downcast_ref::<&str>().copied())
            );
            Outcome::ProverFailed
        }
        Ok(Err(e)) => {
            println!("  prover error: {e}");
            Outcome::ProverFailed
        }
        Ok(Ok(proof)) => match engine.verify(&vk, &proof) {
            Ok(()) => Outcome::Accepted,
            Err(e) => Outcome::VerifierRejected(format!("{e:?}")),
        },
    };
    (debug_ok, outcome)
}

fn assert_rejected(name: &str, kc: &KernelCircuit, b: &Builder, hook: impl FnOnce(&mut Traces)) {
    let (debug_ok, outcome) = run(kc, b, hook);
    println!("{name}: debug_ok={debug_ok} proof={outcome:?}");
    assert!(!debug_ok, "{name}: engine.debug accepted");
    assert_ne!(outcome, Outcome::Accepted, "{name}: real proof accepted");
}

/// Sanity check of the harness: the honest witness is accepted.
#[test]
fn harness_accepts_honest() {
    let (debug_ok, outcome) = run(&KernelCircuit::new(0), &examples::full(), |_| {});
    assert!(debug_ok);
    assert_eq!(outcome, Outcome::Accepted);
}

/// Two `red-trans` rows that justify the same false fact `Red(omega, z)` through each other, at
/// ranks 5 and 6. Without the rank check the bus balances and the false fact is proven.
fn circular() -> Builder {
    let mut b = Builder::new();
    let Terms { t, .. } = base(&mut b);
    let (om, refl) = omega(&mut b, t);
    let z = b.cnst(5);
    let p = RedFact {
        e: om,
        out: z,
        rank: 5,
    };
    let q = RedFact {
        e: om,
        out: z,
        rank: 6,
    };
    b.trans_raw(p, om, refl.rank, q.rank);
    b.trans_raw(q, om, refl.rank, p.rank);
    b.export(p);
    b
}

#[test]
fn circular_pair_of_facts() {
    assert_rejected("circular", &KernelCircuit::new(0), &circular(), |_| {});
}

#[test]
fn circular_pair_is_accepted_without_rank_check() {
    let mut kc = KernelCircuit::new(0);
    kc.check_ranks = false;
    let (debug_ok, outcome) = run(&kc, &circular(), |_| {});
    assert!(debug_ok, "the broken circuit should accept the cycle");
    assert_eq!(outcome, Outcome::Accepted);
}

#[test]
fn lookup_of_unprovided_fact() {
    let mut b = Builder::new();
    let Terms { y, c0, .. } = base(&mut b);
    b.export(RedFact {
        e: c0,
        out: y,
        rank: 3,
    });
    assert_rejected("unprovided export", &KernelCircuit::new(0), &b, |_| {});

    // The same through a rule premise: trans from an unprovided first premise.
    let mut b = examples::beta_only(1);
    let good = b.exports[0];
    let fake = RedFact {
        e: good.out,
        out: good.e,
        rank: 1,
    };
    let bad = RedFact {
        e: good.out,
        out: good.out,
        rank: 2,
    };
    b.trans_raw(bad, good.e, fake.rank, good.rank);
    b.export(bad);
    assert_rejected("unprovided premise", &KernelCircuit::new(0), &b, |_| {});
}

#[test]
fn nonzero_multiplicity_on_invalid_row() {
    let mut b = Builder::new();
    let Terms { c0, .. } = base(&mut b);
    let z = b.cnst(5);
    let bogus = RedFact {
        e: c0,
        out: z,
        rank: 1,
    };
    b.beta_raw(false, bogus);
    b.export(bogus);
    assert_rejected("invalid row provides", &KernelCircuit::new(0), &b, |_| {});
}

#[test]
fn duplicated_identifier() {
    let mut b = examples::beta_only(1);
    // A second leaf with the sequence number (hence identifier) of the last leaf, other content.
    let last = *b.leaf.last().unwrap();
    let id = b.store_raw(last.seq, Node::Const(7));
    let y = b.cnst(1);
    assert_ne!(id, y, "precondition: the duplicate is not the argument");
    assert_rejected("duplicate id", &KernelCircuit::new(0), &b, |_| {});
}

/// Tampers with the only import row so that it still provides its constant fact but is not
/// absorbed into the `imports` chain, which then claims the empty import list.
#[test]
fn import_row_left_out_of_chain() {
    let b = examples::full();
    assert_eq!(b.imports.len(), 1);
    for variant in ["valid row not absorbed", "row marked invalid"] {
        assert_rejected(variant, &KernelCircuit::new(0), &b, |traces| {
            let t = traces[air_id::IMPORT].as_mut().unwrap();
            let w = t.matrix.width;
            let c: &mut ImportCols<F> = t.matrix.values[..w].borrow_mut();
            if variant == "row marked invalid" {
                c.valid = F::ZERO;
            }
            c.acc = c.prev;
            t.public_values = c.acc.to_vec();
            assert!(t.public_values.iter().all(|x| *x == F::ZERO));
        });
    }
}

/// `Red(omega, omega)` at rank 1025, from two copies of the beta fact at rank 1: every rank gap is
/// in range, but the rank itself is not. The width check is what stops ranks from wrapping around
/// the field; [`rank_wraparound_cycle`] builds the cycle it stops.
fn rank_above_width() -> Builder {
    let mut b = Builder::new();
    let Terms { t, .. } = base(&mut b);
    let (om, refl) = omega(&mut b, t);
    let high = RedFact {
        e: om,
        out: om,
        rank: 1 << 10 | 1,
    };
    b.trans_raw(high, om, refl.rank, refl.rank);
    b.export(high);
    b
}

/// The false fact `Red(omega, z)` through a cycle whose rank gaps sum to p. Cycle row i concludes
/// `Red(omega, z)` at rank `2 + 1024 i` from the previous cycle fact and from `Red(omega, omega)`
/// one rank lower; after ceil(p / 1024) rows the rank wraps around to the first row's premise. The
/// `Red(omega, omega)` facts are true: a chain of `red-trans` rows from the beta fact at rank 1,
/// each 1024 ranks above the last. Every gap is in range, so only the width check rejects it.
fn rank_wraparound_cycle() -> Builder {
    use p3_field::PrimeField32;
    let p = u64::from(F::ORDER_U32);
    let step = 1u64 << vlean_spike::kernel::RANGE_BITS;
    let rank = |r: u64| (r % p) as u32;
    let mut b = Builder::new();
    let Terms { t, .. } = base(&mut b);
    let (om, refl) = omega(&mut b, t);
    assert_eq!(refl.rank, 1);
    let z = b.cnst(5);
    let n = p.div_ceil(step);
    let loop_fact = |i: u64| RedFact {
        e: om,
        out: z,
        rank: rank(2 + step * i),
    };
    let chain_fact = |i: u64| RedFact {
        e: om,
        out: om,
        rank: rank(1 + step * i),
    };
    for i in 1..n {
        let below = chain_fact(i - 1).rank;
        b.trans_raw(chain_fact(i), om, below, below);
    }
    b.trans_raw(loop_fact(0), om, refl.rank, loop_fact(n - 1).rank);
    for i in 1..n {
        b.trans_raw(loop_fact(i), om, chain_fact(i).rank, loop_fact(i - 1).rank);
    }
    b.export(loop_fact(0));
    b
}

/// About 3.9 million `red-trans` rows: about 90 s and 14 GB with `--ignored`.
#[test]
#[ignore = "builds and proves a cycle of about 2 * p / 1024 rows"]
fn rank_wraparound_cycle_needs_the_width_check() {
    // Stacked height 2^22 holds the 2^22-row `red-trans` trace.
    let engine = Engine::new(test_system_params_small(2, 20, 3));
    let b = rank_wraparound_cycle();
    let (debug_ok, outcome) = run_in(&engine, &KernelCircuit::new(0), &b, |_| {});
    println!("rank wraparound: debug_ok={debug_ok} proof={outcome:?}");
    assert!(!debug_ok, "rank wraparound: engine.debug accepted");
    assert_ne!(
        outcome,
        Outcome::Accepted,
        "rank wraparound: real proof accepted"
    );
    let mut kc = KernelCircuit::new(0);
    kc.check_rank_width = false;
    let (debug_ok, outcome) = run_in(&engine, &kc, &b, |_| {});
    assert!(
        debug_ok,
        "without the width check the wrapping cycle is accepted"
    );
    assert_eq!(outcome, Outcome::Accepted);
}

#[test]
fn rank_above_range_width() {
    assert_rejected(
        "rank above width",
        &KernelCircuit::new(0),
        &rank_above_width(),
        |_| {},
    );
    let mut kc = KernelCircuit::new(0);
    kc.check_rank_width = false;
    let (debug_ok, outcome) = run(&kc, &rank_above_width(), |_| {});
    assert!(
        debug_ok,
        "without the width check the out-of-range rank is accepted"
    );
    assert_eq!(outcome, Outcome::Accepted);
}
