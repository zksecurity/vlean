//! Traces of the kernel circuit for a certificate.
mod eval;
pub mod hash_witness;
pub mod interactions;
pub mod lookup_eval;
pub mod normalize;
pub mod poseidon;

pub mod witness;

use std::borrow::Cow;

use openvm_stark_backend::keygen::types::MultiStarkVerifyingKey;
use vlean_circuit::{KernelCircuit, SC};

pub use eval::{GroupWitness, Inputs, Records, SpecWitness};
use interactions::{LookupCounts, Traces};
use poseidon::CompactTraces;

pub trait KernelTraces {
    /// Building traces does not validate the certificate: the AIR constraints do.
    fn traces(
        &self,
        certificate: &vlean_cert::Certificate,
        vk: &MultiStarkVerifyingKey<SC>,
    ) -> eyre::Result<Traces>;

    fn traces_owned(
        &self,
        certificate: vlean_cert::Certificate,
        vk: &MultiStarkVerifyingKey<SC>,
    ) -> eyre::Result<Traces>;

    /// As `traces_owned`, but the Poseidon2 table is left for a device to fill in.
    fn compact_traces_owned(
        &self,
        certificate: vlean_cert::Certificate,
        vk: &MultiStarkVerifyingKey<SC>,
    ) -> eyre::Result<CompactTraces>;

    /// Return the exact padded main-trace cell count, the number of GKR leaves and the LogUp
    /// interaction slots: every AIR's interaction count times its height raised to `2^l_skip`,
    /// the sum the verifying key's trace-height constraint bounds.
    /// Only evaluate lookup buses that determine generated table sizes. This does not
    /// validate the certificate or require the remaining lookup messages to balance.
    fn measure_shape_owned(
        &self,
        certificate: vlean_cert::Certificate,
        vk: &MultiStarkVerifyingKey<SC>,
    ) -> eyre::Result<(u64, u64, u64)>;
}

impl KernelTraces for KernelCircuit {
    fn traces(
        &self,
        certificate: &vlean_cert::Certificate,
        vk: &MultiStarkVerifyingKey<SC>,
    ) -> eyre::Result<Traces> {
        traces_from(self, Cow::Borrowed(certificate), vk)
    }

    fn traces_owned(
        &self,
        certificate: vlean_cert::Certificate,
        vk: &MultiStarkVerifyingKey<SC>,
    ) -> eyre::Result<Traces> {
        traces_from(self, Cow::Owned(certificate), vk)
    }

    fn compact_traces_owned(
        &self,
        certificate: vlean_cert::Certificate,
        vk: &MultiStarkVerifyingKey<SC>,
    ) -> eyre::Result<CompactTraces> {
        check_certificate(&certificate)?;
        let (traces, missing) = witness::build_compact(self, certificate, vk)?;
        check_providers(&missing)?;
        Ok(traces)
    }

    fn measure_shape_owned(
        &self,
        certificate: vlean_cert::Certificate,
        vk: &MultiStarkVerifyingKey<SC>,
    ) -> eyre::Result<(u64, u64, u64)> {
        check_certificate(&certificate)?;
        witness::measure_shape(self, certificate, vk)
    }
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
    circuit: &KernelCircuit,
    certificate: Cow<'_, vlean_cert::Certificate>,
    vk: &MultiStarkVerifyingKey<SC>,
) -> eyre::Result<Traces> {
    check_certificate(&certificate)?;
    let (traces, missing) =
        witness::build_with_owned(circuit, certificate.into_owned(), vk, |_, _, _| ())?;
    check_providers(&missing)?;
    Ok(traces)
}

fn check_providers(missing: &LookupCounts) -> eyre::Result<()> {
    eyre::ensure!(
        missing.is_empty(),
        "{} lookup messages are missing a provider; first missing bus {:?}",
        missing.len(),
        missing.keys().map(|(bus, _)| *bus).min(),
    );
    Ok(())
}

/// Repack a restricted certificate into dense local stores, updating every occurrence.
pub fn repack_stores(
    certificate: vlean_cert::Certificate,
) -> eyre::Result<vlean_cert::Certificate> {
    normalize::certificate(certificate)
}
