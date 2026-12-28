//! The Poseidon2 table as a list of requests, for a device that computes the permutations itself.
//!
//! The table has 301 columns, all determined by the hash input and one multiplicity. A request
//! holds these and the output the other tables claim, so a device can reject a wrong claim, which
//! the CPU path reports as a lookup without a provider.
use eyre::{ensure, eyre, Result};
use openvm_stark_backend::{keygen::types::MultiStarkVerifyingKey, p3_maybe_rayon::prelude::*};
use p3_field::{PrimeCharacteristicRing, PrimeField32};
use vlean_circuit::{air::Bus, KernelCircuit, SC};
use vlean_hash::F;

use super::{
    interactions::{LookupCounts, Trace, Traces},
    witness,
};

/// One distinct input of the table. Device code reads this layout.
#[repr(C)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PoseidonRequest {
    pub input: [F; 16],
    /// Claimed first half of the permuted input. Only meaningful when `mult` is non-zero.
    pub output: [F; 8],
    pub mult: F,
}

/// The requests in row order: distinct inputs, sorted by their canonical limbs. The remaining
/// rows up to the height permute the zero input with multiplicity zero.
#[derive(Clone, Debug)]
pub struct PoseidonRequests {
    rows: Vec<PoseidonRequest>,
    air: usize,
    width: usize,
}

/// Kernel traces with the Poseidon2 table, the last AIR, left as requests.
#[derive(Clone, Debug)]
pub struct CompactTraces {
    /// One entry per AIR. Device-generated tables have no host matrix.
    pub traces: Traces,
    /// `None` when nothing is hashed, in which case the AIR is absent from the proof.
    pub poseidon: Option<PoseidonRequests>,
}

impl PoseidonRequests {
    /// Move every compression request out of `counts`.
    pub fn take(
        vk: &MultiStarkVerifyingKey<SC>,
        counts: &mut LookupCounts,
    ) -> Result<Option<Self>> {
        let mut rows = Vec::new();
        counts.retain(|(bus, message), mult| {
            if *bus != Bus::Compress.index() {
                return true;
            }
            let (input, output) = message.split_at(16);
            rows.push(PoseidonRequest {
                input: input.try_into().unwrap(),
                output: output.try_into().unwrap(),
                mult: *mult,
            });
            false
        });
        Self::from_rows(vk, rows)
    }

    /// Aggregate equal messages before checking for conflicting live outputs.
    /// Keep a row even for an input whose multiplicities cancel.
    pub fn from_rows(
        vk: &MultiStarkVerifyingKey<SC>,
        mut rows: Vec<PoseidonRequest>,
    ) -> Result<Option<Self>> {
        rows.par_sort_unstable_by(|a, b| {
            let limbs = |r: &PoseidonRequest| r.input.map(|limb| limb.as_canonical_u32());
            limbs(a).cmp(&limbs(b)).then_with(|| {
                let output = |r: &PoseidonRequest| r.output.map(|limb| limb.as_canonical_u32());
                output(a).cmp(&output(b))
            })
        });
        rows.dedup_by(|next, kept| {
            if next.input != kept.input || next.output != kept.output {
                return false;
            }
            kept.mult += next.mult;
            true
        });
        let mut conflicts = 0;
        rows.dedup_by(|next, kept| {
            if next.input != kept.input {
                return false;
            }
            if kept.mult == F::ZERO {
                *kept = *next;
            } else if next.mult != F::ZERO {
                conflicts += 1;
            }
            true
        });
        ensure!(
            conflicts == 0,
            "{conflicts} Poseidon2 lookup messages contradict another on the same input"
        );
        let air = vk.inner.per_air.len() - 1;
        Ok((!rows.is_empty()).then(|| Self {
            rows,
            air,
            width: vk.inner.per_air[air].params.width.common_main,
        }))
    }

    pub fn rows(&self) -> &[PoseidonRequest] {
        &self.rows
    }

    /// Index of the Poseidon2 AIR in the verifying key.
    pub fn air(&self) -> usize {
        self.air
    }

    pub fn width(&self) -> usize {
        self.width
    }

    /// Padded height of the table.
    pub fn height(&self) -> usize {
        witness::height(self.rows.len())
    }

    /// The table as the CPU path builds it: the reference for device output. Fails when a claimed
    /// output is wrong.
    pub fn trace(&self, circuit: &KernelCircuit, vk: &MultiStarkVerifyingKey<SC>) -> Result<Trace> {
        let mut counts: LookupCounts = self
            .rows
            .iter()
            .map(|r| {
                let message = r.input.iter().chain(&r.output).copied().collect();
                ((Bus::Compress.index(), message), r.mult)
            })
            .collect();
        let mut traces: Traces = vec![None; vk.inner.per_air.len()];
        traces[self.air] = witness::poseidon_trace(circuit, &counts);
        witness::assign_multiplicities(circuit, vk, &mut traces, &mut counts);
        let wrong = counts.values().filter(|mult| **mult != F::ZERO).count();
        ensure!(
            wrong == 0,
            "{wrong} Poseidon2 requests claim a wrong output"
        );
        traces[self.air]
            .take()
            .ok_or_else(|| eyre!("empty Poseidon2 table"))
    }
}

impl CompactTraces {
    /// `(air, height, width)` of every table in the proof, in AIR order.
    pub fn dimensions(&self) -> impl Iterator<Item = (usize, usize, usize)> + '_ {
        self.traces
            .iter()
            .enumerate()
            .filter_map(|(air, trace)| {
                // The two fixed-height ranges are present even when built entirely on device.
                if trace.is_none() {
                    match air {
                        vlean_circuit::RANGE16_AIR => return Some((air, 1 << 16, 2)),
                        vlean_circuit::RANGE12_AIR => return Some((air, 1 << 12, 2)),
                        _ => return None,
                    }
                }
                let matrix = &trace.as_ref()?.matrix;
                Some((air, matrix.values.len() / matrix.width, matrix.width))
            })
            .chain(
                self.poseidon
                    .iter()
                    .map(|p| (p.air(), p.height(), p.width())),
            )
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::KernelTraces;
    use openvm_stark_backend::{test_utils::test_system_params_small, StarkEngine};
    use vlean_cert::{Certificate, Store, Stores};
    use vlean_circuit::Engine;

    fn store<T>() -> Store<T> {
        Store {
            providers: 1,
            rows: vec![],
        }
    }

    fn message(input: u32, output: [F; 8]) -> (u16, Vec<F>) {
        let mut message = vec![F::from_u32(input); 16];
        message.extend(output);
        (Bus::Compress.index(), message)
    }

    fn permuted(input: u32) -> [F; 8] {
        vlean_hash::permute([F::from_u32(input); 16])[..8]
            .try_into()
            .unwrap()
    }

    #[test]
    fn requests_reproduce_the_cpu_table() {
        let circuit = KernelCircuit::new();
        let (_, vk) = circuit.keygen(&Engine::new(test_system_params_small(3, 5, 3)));
        let last = vk.inner.per_air.len() - 1;

        // Requests on an input beyond half the field, a cancelled request with a wrong output,
        // one alone and one that shares its input with a live request.
        let mut counts = LookupCounts::default();
        for (input, output, mult) in [
            (F::ORDER_U32 - 1, permuted(F::ORDER_U32 - 1), F::TWO),
            (0, permuted(0), F::ONE),
            (3, [F::ONE; 8], F::ZERO),
            (5, [F::ONE; 8], F::ZERO),
            (5, permuted(5), -F::ONE),
            (7, permuted(7), F::ONE),
        ] {
            counts.insert(message(input, output), mult);
        }
        let other = (Bus::Range.index(), vec![F::ONE]);
        counts.insert(other.clone(), F::ONE);
        let mut expected: Traces = vec![None; last + 1];
        expected[last] = witness::poseidon_trace(&circuit, &counts);
        witness::assign_multiplicities(&circuit, &vk, &mut expected, &mut counts.clone());
        let expected = expected[last].take().unwrap();

        let requests = PoseidonRequests::take(&vk, &mut counts).unwrap().unwrap();
        assert_eq!(counts.into_keys().collect::<Vec<_>>(), [other]);
        assert_eq!((requests.air(), requests.rows().len()), (last, 5));
        assert_eq!(
            (requests.height(), requests.width()),
            (8, expected.matrix.width)
        );
        let trace = requests.trace(&circuit, &vk).unwrap();
        assert!(trace.matrix == expected.matrix);

        let mut wrong = requests.clone();
        wrong.rows[0].output[7] += F::ONE;
        assert!(wrong.trace(&circuit, &vk).is_err());
        let row = PoseidonRequest {
            input: [F::from_u32(5); 16],
            output: permuted(5),
            mult: F::ONE,
        };
        let other = PoseidonRequest {
            output: [F::ONE; 8],
            ..row
        };
        let split = PoseidonRequests::from_rows(
            &vk,
            vec![
                row,
                other,
                row,
                PoseidonRequest {
                    mult: -F::ONE,
                    ..other
                },
            ],
        )
        .unwrap()
        .unwrap();
        assert_eq!(
            split.rows(),
            &[PoseidonRequest {
                mult: F::TWO,
                ..row
            }]
        );
        let cancelled = PoseidonRequests::from_rows(
            &vk,
            vec![
                row,
                PoseidonRequest {
                    mult: -F::ONE,
                    ..row
                },
            ],
        )
        .unwrap()
        .unwrap();
        assert_eq!(cancelled.rows()[0].mult, F::ZERO);
        assert!(PoseidonRequests::from_rows(&vk, vec![row, other]).is_err());
        let mut conflict = LookupCounts::default();
        conflict.insert(message(5, permuted(5)), F::ONE);
        conflict.insert(message(5, [F::ONE; 8]), F::ONE);
        assert!(PoseidonRequests::take(&vk, &mut conflict).is_err());
        assert!(PoseidonRequests::take(&vk, &mut LookupCounts::default())
            .unwrap()
            .is_none());
    }

    #[test]
    fn compact_traces_expand_to_the_cpu_traces() {
        let circuit = KernelCircuit::new();
        let (_, vk) = circuit.keygen(&Engine::new(test_system_params_small(3, 5, 3)));
        let certificate = Certificate {
            stores: Stores {
                expressions: store(),
                levels: store(),
                expression_arrays: store(),
                level_arrays: store(),
                axiom_sets: vec![],
            },
            slots: store(),
            imports: vec![],
            exports: vec![],
            rules: vec![],
            boundary: None,
        };
        let expected = circuit.traces(&certificate, &vk).unwrap();
        let compact = circuit.compact_traces_owned(certificate, &vk).unwrap();
        let dimensions: Vec<_> = compact.dimensions().collect();
        let mut actual = compact.traces;
        let requests = compact.poseidon.unwrap();
        assert!(actual[requests.air()].is_none());
        actual[requests.air()] = Some(requests.trace(&circuit, &vk).unwrap());
        assert_eq!(actual.len(), expected.len());
        let mut active = dimensions.into_iter();
        for (air, (actual, expected)) in actual.iter().zip(&expected).enumerate() {
            let (Some(actual), Some(expected)) = (actual, expected) else {
                assert!(actual.is_none() && expected.is_none(), "AIR {air}");
                continue;
            };
            assert!(actual.matrix == expected.matrix, "AIR {air}");
            assert_eq!(actual.public_values, expected.public_values, "AIR {air}");
            let width = expected.matrix.width;
            let height = expected.matrix.values.len() / width;
            assert_eq!(active.next(), Some((air, height, width)));
        }
        assert_eq!(active.next(), None);
    }
}
