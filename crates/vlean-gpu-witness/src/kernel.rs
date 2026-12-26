//! Traces of the kernel circuit for a certificate.
mod eval;
pub mod hash_witness;
mod interface_stores;
pub mod interactions;
pub mod lookup_eval;
pub mod normalize;
pub mod poseidon;

pub mod witness;

use std::borrow::Cow;

use openvm_stark_backend::{keygen::types::MultiStarkVerifyingKey, p3_maybe_rayon::prelude::*};
use vlean_circuit::{KernelCircuit, SC};

pub use eval::{GroupWitness, Inputs, Records, SpecWitness};
use interactions::{LookupCounts, Traces};
use poseidon::CompactTraces;

/// Rules in one task of a parallel pass over a certificate.
const RULE_CHUNK: usize = 1 << 13;

/// In device mode the host skips both the range requests and their provider tables.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum RangeTables {
    Host,
    Device,
}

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
    ) -> eyre::Result<CompactTraces> {
        self.compact_traces_profiled(certificate, vk, RangeTables::Host, |_| ())
    }

    /// Calls `mark` as each host stage completes. The device stage runs during upload.
    fn compact_traces_profiled(
        &self,
        certificate: vlean_cert::Certificate,
        vk: &MultiStarkVerifyingKey<SC>,
        ranges: RangeTables,
        mark: impl FnMut(&'static str),
    ) -> eyre::Result<CompactTraces>;

    /// Return the AIR index, height and width for every active trace, including
    /// generated tables. Shape planning only evaluates size-dependent lookups.
    fn measure_dimensions_owned(
        &self,
        certificate: vlean_cert::Certificate,
        vk: &MultiStarkVerifyingKey<SC>,
    ) -> eyre::Result<Vec<(usize, usize, usize)>>;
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

    fn compact_traces_profiled(
        &self,
        certificate: vlean_cert::Certificate,
        vk: &MultiStarkVerifyingKey<SC>,
        ranges: RangeTables,
        mut mark: impl FnMut(&'static str),
    ) -> eyre::Result<CompactTraces> {
        check_certificate(&certificate)?;
        mark("validate");
        let (traces, missing) = witness::build_compact(self, certificate, vk, ranges, &mut mark)?;
        check_providers(&missing)?;
        Ok(traces)
    }

    fn measure_dimensions_owned(
        &self,
        certificate: vlean_cert::Certificate,
        vk: &MultiStarkVerifyingKey<SC>,
    ) -> eyre::Result<Vec<(usize, usize, usize)>> {
        witness::measure_dimensions(self, certificate, vk)
    }
}

fn check_certificate(certificate: &vlean_cert::Certificate) -> eyre::Result<()> {
    // A rule the schema marks `reference_only` has no AIR.
    let reference_only = || {
        let rules = certificate.rules.par_iter().with_min_len(RULE_CHUNK);
        rules.find_first(|row| {
            vlean_cert::schema::catalog()
                .rule(&row.rule)
                .is_some_and(|schema| schema.reference_only)
        })
    };
    let (widths, reference_only) = join(|| certificate.validate_widths(), reference_only);
    widths?;
    if let Some(row) = reference_only {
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
