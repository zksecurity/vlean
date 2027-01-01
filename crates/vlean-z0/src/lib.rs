//! Z0, the circuit that a zero-knowledge proof system proves for a claim.
//!
//! Its public values are two roots, `before` and `after`. It verifies a proof of the recursive join
//! from `before` to some root, and shows that `after` is that root with wider axiom sets at some of
//! its theorems. An unchanged root is a case of this, so that Z0 also lifts a join proof as it is.
//!
//! All tables are always present and have fixed heights. A proof therefore shows nothing by its
//! shape. This crate holds the constraints only, and `vlean-prove` builds the witness.
pub mod air;

use air::{BranchAir, Buses, CopyAir, EntryAir, KeyAir, StatementAir, AXIOMS, CHILD_KEYS};
use eyre::{ensure, Result};
use openvm_continuations::circuit::inner::bus::PvsAirConsistencyBus;
use openvm_cpu_backend::CpuBackend;
use openvm_recursion_circuit::system::{AggregationSubCircuit, VerifierConfig, VerifierTraceGen};
use openvm_stark_backend::{
    interaction::PermutationCheckBus,
    prover::{CommittedTraceData, MatrixDimensions, ProvingContext},
    AirRef, StarkEngine,
};
use p3_matrix::dense::RowMajorMatrix;
use serde::{de::DeserializeOwned, Serialize};
use std::sync::Arc;
use vlean_circuit::{Engine as JoinEngine, SC};
use vlean_hash::{Digest, F};
use vlean_join::{JoinKey, Vk};
use vlean_link::SubCircuit;

pub type Backend = CpuBackend<SC>;

/// The height of each of the three tables of theorems, copies and branches. A claim has at most
/// this many statements.
pub const LOG_ENTRIES: usize = 6;
/// The heights of the tables of the stock verifier, in the order of its AIRs.
pub const VERIFIER_LOG_HEIGHTS: [usize; 39] = [
    15, 6, 4, 7, 5, 14, 2, 2, 2, 8, 13, 12, 3, 12, 14, 13, 6, 7, 8, 0, 5, 8, 0, 11, 3, 5, 9, 2, 12,
    2, 4, 7, 13, 10, 11, 8, 14, 5, 13,
];

/// Lean's standard axioms, in the order that the bits of an entry have.
pub type StandardAxioms = [Digest; AXIOMS];

/// What a proof system needs to know about a circuit.
pub struct Circuit {
    pub airs: Vec<AirRef<SC>>,
    /// Every table is present at this height.
    pub log_heights: Vec<usize>,
    /// Columns that are the same in every proof, by the AIR that they belong to. The verifying key
    /// has to fix them.
    pub cached: Vec<(usize, RowMajorMatrix<F>)>,
}

pub struct Z0 {
    pub circuit: Circuit,
    pub sub: Arc<SubCircuit>,
    /// The key of the recursive join, which is the cached table of [`JOIN_AIR`].
    pub join: CommittedTraceData<Backend>,
    pub join_vk: Arc<Vk>,
    /// The first public values of the child.
    pub child: [F; CHILD_KEYS],
    /// The digests of all sets of standard axioms by their bits.
    pub axiom_sets: [Digest; 1 << AXIOMS],
}

/// The index of the AIR whose cached table is [`Z0::join`].
pub const JOIN_AIR: usize = 3;
/// The index of the AIR with the public values, which are `before` and `after`.
pub const STATEMENT_AIR: usize = 1;

/// A proof system that proves tables of a fixed shape. It knows nothing about vlean.
pub trait Engine {
    type ProvingKey;
    type VerifyingKey: Serialize + DeserializeOwned;

    fn keygen(circuit: &Circuit) -> Result<(Self::ProvingKey, Self::VerifyingKey)>;

    /// A new proof each time. Hiding takes randomness from the operating system.
    fn prove(key: &Self::ProvingKey, tables: ProvingContext<Backend>) -> Result<Vec<u8>>;

    /// `public_values` are those of each AIR.
    fn verify(key: &Self::VerifyingKey, public_values: &[Vec<F>], proof: &[u8]) -> Result<()>;
}

/// The index of the first AIR after those of the stock verifier.
pub const fn first_table() -> usize {
    3 + VERIFIER_LOG_HEIGHTS.len()
}

fn generator(sub: &SubCircuit) -> &impl VerifierTraceGen<Backend, SC, ()> {
    sub
}

impl Z0 {
    pub fn new(first: &JoinKey, recursive: &JoinKey, axioms: StandardAxioms) -> Result<Self> {
        let pins = vlean_join::generated_pins(first, recursive)?;
        let mut child = [F::default(); CHILD_KEYS];
        let two = F::new(2);
        (child[0], child[49]) = (two, two);
        for (at, pin) in [
            (1, pins.kernel),
            (17, pins.link),
            (33, pins.join_for_link),
            (50, pins.join_recursive),
        ] {
            child[at..at + 8].copy_from_slice(&pin.cached_commit);
            child[at + 8..at + 16].copy_from_slice(&pin.vk_pre_hash);
        }

        let join_vk = Arc::new(recursive.child_vk(2)?.clone());
        let config = VerifierConfig {
            continuations_enabled: true,
            ..Default::default()
        };
        let sub = Arc::new(SubCircuit::new_with_options(join_vk.clone(), config));
        let engine = JoinEngine::new(recursive.proving_key().params.clone());
        let join = generator(&sub).commit_child_vk(&engine, &join_vk);
        ensure!(
            join.commitment == pins.join_recursive.cached_commit,
            "unexpected commitment to the join key"
        );

        let base = sub.next_bus_idx();
        let buses = Buses {
            stock: sub.bus_inventory().clone(),
            consistency: PvsAirConsistencyBus::new(base),
            pair: PermutationCheckBus::new(base + 1),
        };
        let mut axiom_sets = [Digest::default(); 1 << AXIOMS];
        for (bits, digest) in axiom_sets.iter_mut().enumerate() {
            let set: Vec<_> = (0..AXIOMS)
                .filter(|k| bits >> k & 1 == 1)
                .map(|k| axioms[k])
                .collect();
            *digest = vlean_hash::axiom_set(&set)?;
        }
        let mut airs = vlean_link::layer_airs(
            &sub,
            Arc::new(KeyAir {
                buses: buses.clone(),
                child,
            }),
            Arc::new(StatementAir(buses.clone())),
        );
        ensure!(airs.len() == first_table(), "unexpected verifier AIRs");
        airs.extend([
            Arc::new(BranchAir(buses.clone())) as AirRef<SC>,
            Arc::new(EntryAir {
                buses: buses.clone(),
                axiom_sets,
            }),
            Arc::new(CopyAir(buses)),
        ]);
        let log_heights = [0; 3]
            .into_iter()
            .chain(VERIFIER_LOG_HEIGHTS)
            .chain([LOG_ENTRIES; 3])
            .collect();
        Ok(Self {
            circuit: Circuit {
                airs,
                log_heights,
                cached: vec![(JOIN_AIR, join.trace.clone())],
            },
            sub,
            join,
            join_vk,
            child,
            axiom_sets,
        })
    }

    /// The public values of all AIRs for these roots.
    pub fn public_values(&self, before: Digest, after: Digest) -> Vec<Vec<F>> {
        let mut values = vec![Vec::new(); self.circuit.airs.len()];
        values[STATEMENT_AIR] = [before, after].concat();
        values
    }

    /// Whether the tables have the circuit's shape. A proof of others would show their heights.
    pub fn check_shape(&self, tables: &ProvingContext<Backend>) -> Result<()> {
        let heights = &self.circuit.log_heights;
        ensure!(
            tables.per_trace.len() == heights.len(),
            "a table is missing"
        );
        for ((i, table), (expected, &log)) in
            tables.per_trace.iter().zip(heights.iter().enumerate())
        {
            ensure!(
                *i == expected && table.common_main.height() == 1 << log,
                "table {i} has the height {}",
                table.common_main.height()
            );
        }
        Ok(())
    }
}
