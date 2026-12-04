//! The kernel circuit. A proof states that the exported cores are valid conditional on the
//! imported cores.
mod air;
mod axiom;
mod base_airs;
mod boundary;
mod groups;
mod hash_air;
mod hash_witness;
pub mod interactions;
mod interface;
mod judgment;
mod literal;
mod lookup_eval;
mod names;
mod normalize;
mod proving;
mod rule;
mod store;
mod witness;

#[cfg(test)]
mod tests;

use std::{borrow::Cow, sync::Arc};

use openvm_poseidon2_air::{Poseidon2Config, Poseidon2SubChip};
use openvm_stark_backend::{
    keygen::{
        types::{MultiStarkProvingKey, MultiStarkVerifyingKey},
        MultiStarkKeygenBuilder,
    },
    AirRef, StarkEngine,
};
use vlean_hash::F;

pub use base_airs::RangeAir;
pub use openvm_stark_sdk::config::baby_bear_poseidon2::BabyBearPoseidon2Config as SC;
pub use proving::{prove, prove_owned, proving_ctx};

/// The CPU engine of [`SC`] with the duplex-sponge transcript.
pub type Engine = openvm_stark_sdk::config::baby_bear_poseidon2::BabyBearPoseidon2CpuEngine<
    openvm_stark_sdk::config::baby_bear_poseidon2::DuplexSponge,
>;

use air::{Bus, Group, Spec};

pub const RANGE16_AIR: usize = 0;
pub const RANGE12_AIR: usize = 1;

/// Index of each required public-value AIR in the verifying key.
pub const IMPORTS_AIR: usize = 2;
pub const EXPORTS_AIR: usize = 3;

/// Exclusive bound on IDs, ranks and the natural fields of the native circuit.
pub use vlean_cert::width::INTEGER_LIMIT;

#[derive(Clone)]
pub(crate) enum Table {
    Single(Arc<Spec>),
    Group(Arc<Group>),
}

impl Table {
    pub(crate) fn name(&self) -> &str {
        match self {
            Table::Single(spec) => &spec.name,
            Table::Group(group) => &group.name,
        }
    }

    fn air(&self) -> AirRef<SC> {
        match self {
            Table::Single(spec) => spec.clone(),
            Table::Group(group) => group.clone(),
        }
    }
}

pub struct KernelCircuit {
    tables: Vec<Table>,
    poseidon: Poseidon2SubChip<F, 1>,
}

impl Default for KernelCircuit {
    fn default() -> Self {
        Self::new()
    }
}

impl KernelCircuit {
    pub fn new() -> Self {
        Self::with_groups(groups::GROUPS)
    }

    pub(crate) fn with_groups(groups: &[(&str, &[&str])]) -> Self {
        use store::*;
        let mut specs = vec![
            boundary::imports_air(),
            boundary::exports_air(),
            boundary::export_leaf(),
            boundary::export_node(),
            boundary::powers(),
            boundary::recursor_chain(),
            level_air(),
            array_air(false),
            array_air(true),
            slot_air(),
            public_slot_names(),
            names::component(false, false),
            names::component(true, false),
            names::component(false, true),
            names::component(true, true),
            names::selected_prefix(false),
            names::selected_prefix(true),
            rule::abstraction_scope_air(),
            axiom::set_air(),
            axiom::prefix_air(),
            axiom::singleton_air(),
            axiom::union_air(),
            axiom::subset_air(),
            hash_air::level_list(),
            hash_air::digest_claim("digest", Bus::ExprHash),
            hash_air::digest_claim("ldigest", Bus::LevelHash),
            hash_air::digest_claim("ladigest", Bus::LevelsHash),
        ];
        specs.extend(
            [BVAR, FVAR, SORT, CONST, APP, LAM, PI, LET, PROJ, NAT, STR].map(judgment::open_hash),
        );
        for kind in 1..=5 {
            specs.push(judgment::opening(true, kind));
            specs.push(judgment::opening(false, kind));
        }
        specs.extend((0..4).map(expression_air));
        specs.extend((AXIOM..=QUOT_IND).map(boundary::import_opening));
        specs.extend([BVAR, SORT, CONST, APP, LAM, PI, LET, PROJ].map(hash_air::expression_hash));
        specs.extend([ZERO, PARAM, SUCC, MAX, IMAX].map(hash_air::level_hash));
        specs.extend(hash_air::block_hash_airs());
        specs.extend(interface::airs());
        specs.extend([literal::literal_hash(), literal::literal_chunk()]);
        specs.extend(
            vlean_cert::schema::catalog()
                .rules
                .iter()
                .filter(|schema| !schema.reference_only)
                .filter_map(rule::build),
        );
        specs.extend(rule::admission_airs());
        specs.push(rule::admission_spans());
        specs.push(hash_air::block_spec_prefix());
        Self {
            tables: groups::tables(specs, groups),
            poseidon: Poseidon2SubChip::new(Poseidon2Config::default().constants),
        }
    }

    pub fn airs(&self) -> Vec<AirRef<SC>> {
        let mut airs: Vec<AirRef<SC>> = vec![
            Arc::new(RangeAir {
                bits: 16,
                bus: Bus::Range.index(),
            }),
            Arc::new(RangeAir {
                bits: 12,
                bus: Bus::Range12.index(),
            }),
        ];
        airs.extend(self.tables.iter().map(Table::air));
        airs.push(Arc::new(base_airs::poseidon2_air(
            self.poseidon.air.clone(),
        )));
        airs
    }

    pub fn air_name(&self, index: usize) -> Option<&str> {
        match index {
            RANGE16_AIR => Some("range16"),
            RANGE12_AIR => Some("range12"),
            index if index == self.tables.len() + 2 => Some("poseidon2"),
            index => self.tables.get(index - 2).map(Table::name),
        }
    }

    pub fn group_members(&self, index: usize) -> Option<Vec<&str>> {
        match self.tables.get(index.checked_sub(2)?)? {
            Table::Single(_) => None,
            Table::Group(group) => Some(group.members().iter().map(|m| m.name.as_str()).collect()),
        }
    }

    /// The AIR index implementing `name`, with the selector index when `name` is a group member.
    pub fn locate(&self, name: &str) -> Option<(usize, Option<usize>)> {
        self.tables
            .iter()
            .enumerate()
            .find_map(|(index, table)| match table {
                Table::Single(spec) => (spec.name == name).then_some((index + 2, None)),
                Table::Group(group) => group
                    .members()
                    .iter()
                    .position(|m| m.name == name)
                    .map(|member| (index + 2, Some(member))),
            })
    }

    /// Building traces does not validate the certificate: the AIR constraints do.
    pub fn traces(
        &self,
        certificate: &vlean_cert::Certificate,
        vk: &MultiStarkVerifyingKey<SC>,
    ) -> eyre::Result<interactions::Traces> {
        self.traces_from(Cow::Borrowed(certificate), vk)
    }

    pub fn traces_owned(
        &self,
        certificate: vlean_cert::Certificate,
        vk: &MultiStarkVerifyingKey<SC>,
    ) -> eyre::Result<interactions::Traces> {
        self.traces_from(Cow::Owned(certificate), vk)
    }

    /// Return the exact padded main-trace cell count and the number of GKR leaves.
    /// Only evaluate lookup buses that determine generated table sizes. This does not
    /// validate the certificate or require the remaining lookup messages to balance.
    pub fn measure_shape_owned(
        &self,
        certificate: vlean_cert::Certificate,
        vk: &MultiStarkVerifyingKey<SC>,
    ) -> eyre::Result<(u64, u64)> {
        Self::check_certificate(&certificate)?;
        witness::measure_shape(self, certificate, vk)
    }

    fn check_certificate(certificate: &vlean_cert::Certificate) -> eyre::Result<()> {
        certificate.validate_widths()?;
        // A rule the schema marks `reference_only` has no AIR.
        if let Some(row) = certificate.rules.iter().find(|row| {
            vlean_cert::schema::catalog()
                .rule(&row.rule)
                .is_some_and(|schema| schema.reference_only)
        }) {
            eyre::bail!(
                "certificate rule {} requires the reference checker",
                row.rule
            );
        }
        Ok(())
    }

    fn traces_from(
        &self,
        certificate: Cow<'_, vlean_cert::Certificate>,
        vk: &MultiStarkVerifyingKey<SC>,
    ) -> eyre::Result<interactions::Traces> {
        Self::check_certificate(&certificate)?;
        let (traces, missing) =
            witness::build_with_owned(self, certificate.into_owned(), vk, |_, _, _| ())?;
        eyre::ensure!(
            missing.is_empty(),
            "{} lookup messages are missing a provider; first missing bus {:?}",
            missing.len(),
            missing.keys().map(|(bus, _)| *bus).min(),
        );
        Ok(traces)
    }

    pub fn keygen(
        &self,
        engine: &Engine,
    ) -> (MultiStarkProvingKey<SC>, MultiStarkVerifyingKey<SC>) {
        let mut builder = MultiStarkKeygenBuilder::new(engine.config().clone());
        for (index, air) in self.airs().into_iter().enumerate() {
            if matches!(index, RANGE16_AIR | RANGE12_AIR | IMPORTS_AIR | EXPORTS_AIR) {
                builder.add_required_air(air);
            } else {
                builder.add_air(air);
            }
        }
        let pk = builder.generate_pk().expect("kernel AIR constraints");
        let vk = pk.get_vk();
        (pk, vk)
    }
}

/// Repack a restricted certificate into dense local stores, updating every occurrence.
pub fn repack_stores(
    certificate: vlean_cert::Certificate,
) -> eyre::Result<vlean_cert::Certificate> {
    normalize::certificate(certificate)
}
