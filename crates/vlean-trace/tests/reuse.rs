//! Certificates emitted with a worker's cache, compared with independent emissions.
use std::io::Cursor;
use vlean_cert::Certificate;
use vlean_trace::{
    certificate::{emit_batch, emit_batch_cached, Boundary, DerivationCache},
    env::{self, ConstInfo, Declaration, Env},
};

const FIXTURES: [&str; 5] = [
    include_str!("../../../tests/lean/FoldedProjection.ndjson"),
    include_str!("../../../tests/lean/NatGuards.ndjson"),
    include_str!("../../../tests/lean/TheoremUniverses.ndjson"),
    include_str!("../../../tests/lean/QuotientCases.ndjson"),
    include_str!("../../../tests/lean/VectorAttach.ndjson"),
];

fn load(input: &str) -> (Env, Vec<Declaration>, Boundary) {
    let (mut env, units, mut source) = env::load_with_import(Cursor::new(input)).unwrap();
    let boundary = Boundary::from_export(&env, &units, &mut source).unwrap();
    env.store.separate_input_index();
    (env, units, boundary)
}

fn members(d: &Declaration) -> Vec<&ConstInfo> {
    match d {
        Declaration::Simple(c) => vec![c],
        Declaration::Inductive { types, ctors, recs } => {
            types.iter().chain(ctors).chain(recs).collect()
        }
    }
}

fn remove(env: &mut Env, d: &Declaration) {
    for c in members(d) {
        env.consts.remove(&c.name);
    }
    env.quot_initialized = env.quot_package_present();
}

fn add(env: &mut Env, d: &Declaration) {
    for c in members(d) {
        env.add(c.clone());
    }
}

/// Emit every unit of an export with one cache, in order.
fn pass(
    env: &mut Env,
    units: &[Declaration],
    boundary: &mut Boundary,
    cache: &mut DerivationCache,
    mut visit: impl FnMut(&mut Env, &mut Boundary, &Declaration, Option<Certificate>),
) {
    for d in units {
        remove(env, d);
    }
    for d in units {
        remove(env, d);
        let cert = emit_batch_cached(env, boundary, [d], None, None, cache).ok();
        remove(env, d);
        visit(env, boundary, d, cert);
        remove(env, d);
        add(env, d);
    }
}

#[test]
fn cached_certificates_replay_and_keep_their_boundary() {
    // One cache serves unrelated exports, whose handles coincide.
    let mut cache = DerivationCache::default();
    for input in FIXTURES {
        let (mut env, units, mut boundary) = load(input);
        for _ in 0..2 {
            pass(
                &mut env,
                &units,
                &mut boundary,
                &mut cache,
                |env, boundary, d, cached| {
                    let plain = emit_batch(env, boundary, [d], None, None).ok();
                    assert_eq!(cached.is_some(), plain.is_some());
                    let (Some(cached), Some(plain)) = (cached, plain) else {
                        return;
                    };
                    assert_eq!(cached, plain);
                    vlean_refcheck::check(&cached).unwrap();
                },
            );
        }
    }
}
