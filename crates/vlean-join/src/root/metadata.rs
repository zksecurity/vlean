//! Public root checks shared by the native verifier and the Lean differential test.
use super::ExpectedKeys;
use eyre::{ensure, Result};
use openvm_stark_backend::proof::TraceVData;
use p3_field::{PrimeCharacteristicRing, PrimeField32};
use vlean_circuit::SC;
use vlean_hash::{Digest, F};

pub(super) enum Key {
    First,
    Recursive,
}

pub(super) fn check(
    public_values: &[Vec<F>],
    trace_vdata: &[Option<TraceVData<SC>>],
    pins: &ExpectedKeys,
    accepted: Digest,
    expected: Digest,
) -> Result<Key> {
    ensure!(
        public_values.len() == 45
            && public_values[0].len() == 66
            && public_values[1].len() == 16
            && public_values[2..].iter().all(Vec::is_empty),
        "root PV layout"
    );
    let meta = &public_values[0];
    let depth = meta[49].as_canonical_u32();
    let (key, actual) = match (meta[0].as_canonical_u32(), depth) {
        (1, 0) => (Key::First, pins.link),
        (2, 1) => (Key::Recursive, pins.join_for_link),
        (2, 2) => (Key::Recursive, pins.join_recursive),
        _ => eyre::bail!("root flag or depth"),
    };
    ensure!(
        trace_vdata.len() == 45
            && trace_vdata.iter().enumerate().all(|(i, t)| if i == 3 {
                t.as_ref()
                    .is_some_and(|t| t.cached_commitments.as_slice() == [actual.cached_commit])
            } else {
                t.as_ref().is_none_or(|t| t.cached_commitments.is_empty())
            }),
        "root cached commitment or layout"
    );
    for (offset, pin, set) in [
        (1, pins.kernel, true),
        (17, pins.link, true),
        (33, pins.join_for_link, depth >= 1),
        (50, pins.join_recursive, depth >= 2),
    ] {
        if set {
            ensure!(
                meta[offset..offset + 8] == pin.cached_commit
                    && meta[offset + 8..offset + 16] == pin.vk_pre_hash,
                "root key pair at {offset}"
            );
        } else {
            ensure!(
                meta[offset..offset + 16] == [F::ZERO; 16],
                "unused root key at {offset}"
            );
        }
    }
    ensure!(
        public_values[1][..8] == accepted && public_values[1][8..] == expected,
        "before or after root"
    );
    Ok(key)
}
