//! Exercise the same metadata classifier as the native root verifier.
#[path = "../../src/root/metadata.rs"]
mod metadata;

use eyre::Result;
use openvm_stark_backend::proof::TraceVData;
use p3_field::PrimeCharacteristicRing;
use vlean_circuit::SC;
use vlean_hash::{to_u32s, F};
use vlean_join::ExpectedKeys;

pub(super) fn export(pins: &ExpectedKeys) -> Result<()> {
    let before = vlean_hash::empty();
    let after = vlean_hash::node(&before, &before);
    let mut cases = Vec::new();
    let mut sample = |pvs: &[Vec<F>], traces: &[Option<TraceVData<SC>>]| {
        let key = match metadata::check(pvs, traces, pins, before, after) {
            Ok(metadata::Key::First) => 1,
            Ok(metadata::Key::Recursive) => 2,
            Err(_) => 0,
        };
        let caches: Vec<Vec<_>> = traces
            .iter()
            .map(|t| {
                t.iter()
                    .flat_map(|t| t.cached_commitments.iter().map(to_u32s))
                    .collect()
            })
            .collect();
        let values: Vec<Vec<_>> = pvs
            .iter()
            .map(|row| {
                row.iter()
                    .map(|x| p3_field::PrimeField32::as_canonical_u32(x))
                    .collect()
            })
            .collect();
        cases.push(serde_json::json!({"key": key, "caches": caches, "values": values}));
    };
    for (depth, child) in [pins.link, pins.join_for_link, pins.join_recursive]
        .iter()
        .enumerate()
    {
        let mut pvs = vec![vec![]; 45];
        let mut profile = vec![F::ZERO; 66];
        profile[0] = F::from_usize(if depth == 0 { 1 } else { 2 });
        profile[49] = F::from_usize(depth);
        for (start, pin) in [
            (1, pins.kernel),
            (17, pins.link),
            (33, pins.join_for_link),
            (50, pins.join_recursive),
        ]
        .into_iter()
        .take(2 + depth)
        {
            profile[start..start + 8].copy_from_slice(&pin.cached_commit);
            profile[start + 8..start + 16].copy_from_slice(&pin.vk_pre_hash);
        }
        pvs[0] = profile;
        pvs[1] = [before, after].concat();
        let mut traces = vec![None; 45];
        traces[3] = Some(TraceVData::<SC> {
            log_height: 0,
            cached_commitments: vec![child.cached_commit],
        });
        sample(&pvs, &traces);
        for air in [0, 1] {
            for i in 0..pvs[air].len() {
                pvs[air][i] += F::ONE;
                sample(&pvs, &traces);
                pvs[air][i] -= F::ONE;
            }
        }
        for i in 0..8 {
            let mut changed = traces.clone();
            changed[3].as_mut().unwrap().cached_commitments[0][i] += F::ONE;
            sample(&pvs, &changed);
        }
        sample(&pvs[..44], &traces);
        sample(&pvs, &traces[..44]);
        for air in [0, 1, 44] {
            let mut changed = pvs.clone();
            changed[air].push(F::ZERO);
            sample(&changed, &traces);
        }
        for air in [0, 3, 44] {
            let mut changed = traces.clone();
            changed[air]
                .get_or_insert_with(Default::default)
                .cached_commitments
                .push(child.cached_commit);
            sample(&pvs, &changed);
        }
        traces[3] = None;
        sample(&pvs, &traces);
    }
    let output = serde_json::json!({
        "before": to_u32s(&before), "after": to_u32s(&after), "cases": cases
    });
    println!("{output}");
    Ok(())
}
