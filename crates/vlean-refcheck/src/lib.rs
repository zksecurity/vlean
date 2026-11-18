//! Native replay of the kernel certificate catalog.
//!
//! Success establishes the conditional batch statement given by the returned
//! commitments. Callers must authenticate the imports and the primitives digest.
mod boundary;
mod digest;
mod direct;
mod ranked;
mod stores;
mod structural;

use std::{collections::BTreeSet, fmt};
use vlean_cert::schema::{catalog, FieldType, RuleSchema};
use vlean_cert::{Certificate, Digest, Field, Fields, RuleInstance, VERSION};
use vlean_hash as hash;

use stores::Stores;

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Error(String);

impl fmt::Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.0)
    }
}
impl std::error::Error for Error {}

impl From<hash::HashError> for Error {
    fn from(error: hash::HashError) -> Self {
        Self(error.to_string())
    }
}
impl From<vlean_cert::schema::SchemaError> for Error {
    fn from(error: vlean_cert::schema::SchemaError) -> Self {
        Self(error.to_string())
    }
}

type Result<T> = std::result::Result<T, Error>;

fn require(condition: bool, message: &str) -> Result<()> {
    if condition {
        Ok(())
    } else {
        Err(Error(message.into()))
    }
}

fn canonical(digest: Digest) -> Result<hash::Digest> {
    use p3_field::PrimeField32;
    require(
        digest.iter().all(|&limb| limb < hash::F::ORDER_U32),
        "noncanonical digest limb",
    )?;
    Ok(hash::from_u32s(digest))
}

fn number(fields: &Fields, name: &str) -> u64 {
    match fields[name] {
        Field::Integer(value) => value,
        _ => unreachable!("checked catalog field {name}"),
    }
}

fn digest_field(fields: &Fields, name: &str) -> Result<hash::Digest> {
    match fields[name] {
        Field::Digest(value) => canonical(value),
        _ => unreachable!("checked catalog field {name}"),
    }
}

fn natural(value: u64) -> Result<u64> {
    require(
        value < u64::from(hash::SMALL_LIMIT),
        "integer exceeds reference width",
    )?;
    Ok(value)
}

/// Default replay rank width. Circuit widths are a separate design parameter.
pub const DEFAULT_RANK_BITS: u32 = 30;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Core {
    pub address: Digest,
    pub info: Digest,
    pub axioms: Digest,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CheckedBatch {
    /// Cores in the certificate's import-chain order.
    pub imports: Vec<Core>,
    pub import_chain: Digest,
    /// Cores in the certificate's export-tree order.
    pub exports: Vec<Core>,
    pub export_root: Digest,
    pub prims: Digest,
}

/// Replay all rows, including rows unused by any export.
pub fn check(certificate: &Certificate) -> Result<CheckedBatch> {
    check_with_rank_bits(certificate, DEFAULT_RANK_BITS)
}

/// Replay with ranks in `[0, 2^rank_bits)`. Zero is exclusive to imports.
pub fn check_with_rank_bits(certificate: &Certificate, rank_bits: u32) -> Result<CheckedBatch> {
    require(
        certificate.version == VERSION,
        "unsupported certificate version",
    )?;
    require(
        (1..=DEFAULT_RANK_BITS).contains(&rank_bits),
        "rank width must be between 1 and 30 bits",
    )?;
    let rank_limit = 1 << rank_bits;
    let mut stores = Stores::new(certificate, rank_limit)?;
    let boundary = boundary::Boundary::new(certificate, &stores)?;
    let mut hashes = digest::Digests::new(&boundary.addresses);
    let mut structural = structural::Structural::default();
    let mut ranked = Vec::new();
    let mut unranked = Vec::new();
    let mut blocks = Vec::new();
    let mut nested = std::collections::BTreeMap::new();
    let mut facts = ranked::Facts::default();
    let mut spans = BTreeSet::new();
    for (index, row) in certificate.rules.iter().enumerate() {
        let checked = (|| {
            catalog().validate_rule_shape(row)?;
            let schema = catalog().rule(&row.rule).expect("checked rule name");
            validate_fields(row, schema, &stores)?;
            if row.rule == "admission-span" {
                let first = number(&row.fields, "first");
                let last = number(&row.fields, "last");
                require(
                    first > 0 && first < last && last < rank_limit,
                    "invalid admission span",
                )?;
                let owner = number(&row.fields, "owner");
                spans.insert((first, last, Some(owner)));
                facts.reserve_span(owner, first, last);
                return Ok(());
            }
            if let Some(rank) = row.rank {
                require(
                    rank > 0 && rank < rank_limit,
                    "conclusion rank out of range",
                )?;
                if vlean_cert::schema::is_point_admission(&row.rule) {
                    spans.insert((rank, rank, None));
                }
                if row.rule == "adm-empty" {
                    hashes.empty_block(
                        &stores,
                        number(&row.fields, "c"),
                        number(&row.fields, "r"),
                    )?;
                }
                match row.rule.as_str() {
                    "adm-family" => {
                        facts.register_family_member(row, rank)?;
                        structural.index_family_target(row, &stores)?;
                    }
                    "adm-family-block" => {
                        facts.mark_completion(row, rank)?;
                        blocks.push((rank, index, row));
                    }
                    "adm-nested-block" => facts.mark_completion(row, rank)?,
                    "nested-spec-member" | "nested-spec-root" | "nested-map-seal" => {
                        let n = |key| number(&row.fields, key);
                        let seeds: &mut ranked::Seeds = nested.entry(n("block")).or_default();
                        match row.rule.as_str() {
                            "nested-spec-member" => {
                                seeds.segments.push((n("i"), n("offset"), n("nctors")))
                            }
                            "nested-spec-root" => {
                                let u = stores.level_arrays.get(n("levels"))?.len;
                                let types = stores.expression_arrays.get(n("block"))?.len;
                                let chain = digest_field(&row.fields, "chain")?;
                                seeds.root = Some(hash::block_address_from_chain(
                                    u,
                                    n("np"),
                                    types,
                                    &chain,
                                )?);
                            }
                            _ => seeds.arrays = Some((n("public_ctors"), n("public_recs"))),
                        }
                    }
                    "adm-direct" | "adm-direct-prop" => blocks.push((rank, index, row)),
                    _ => (),
                }
                ranked.push((rank, index, row));
            } else {
                if let Some(fact) = structural::conclusion(row) {
                    structural.insert(fact);
                }
                unranked.push((index, row));
            }
            Ok(())
        })();
        checked.map_err(|error| rule_error(index, row, error))?;
    }
    let mut previous = 0;
    for (first, last, _) in spans {
        require(previous < first, "overlapping admission spans")?;
        previous = last;
    }
    blocks.sort_unstable_by_key(|&(rank, index, _)| (rank, index));
    let families = vlean_cert::inductive::Families::new(&certificate.rules)?;
    for (_, index, row) in blocks {
        let checked = match row.rule.as_str() {
            "adm-family-block" => hashes.family_block(&stores, row, &families),
            _ => hashes.direct_block(&stores, row),
        };
        checked.map_err(|error| rule_error(index, row, error))?;
    }
    // Nested member addresses are claims checked by their publication rows in replay.
    for (block, seeds) in &nested {
        ranked::seed_publication(&stores, &mut hashes, *block, seeds)?;
    }
    for (index, row) in unranked {
        structural
            .validate(row, &stores, &mut hashes)
            .map_err(|error| rule_error(index, row, error))?;
    }
    boundary.bind_imports(certificate, &stores, &mut hashes, &mut facts)?;
    // Ordinary premises use strict ranks. At the seal, replay constructors,
    // member recursors, and then the completed block.
    ranked.sort_unstable_by_key(|&(rank, index, row)| {
        let phase = match row.rule.as_str() {
            "adm-family" => 1,
            "adm-family-block" => 2,
            _ => 0,
        };
        (rank, phase, index)
    });
    for (rank, index, row) in ranked {
        facts
            .validate(row, rank, &mut stores, &structural, &mut hashes)
            .map_err(|error| rule_error(index, row, error))?;
    }
    facts.finish_links()?;
    boundary.finish(certificate, &stores, &mut hashes, &facts)
}

fn rule_error(index: usize, row: &RuleInstance, error: Error) -> Error {
    Error(format!("rule row {index} ({}): {error}", row.rule))
}

fn validate_fields(row: &RuleInstance, schema: &RuleSchema, stores: &Stores<'_>) -> Result<()> {
    for (name, kind) in &schema.fields {
        if *kind == FieldType::Digest {
            let _ = digest_field(&row.fields, name)?;
            continue;
        }
        let id = number(&row.fields, name);
        match kind {
            FieldType::Expression => {
                stores.expressions.get(id)?;
            }
            FieldType::Level => {
                stores.levels.get(id)?;
            }
            FieldType::ExpressionArray => {
                stores.expression_arrays.get(id)?;
            }
            FieldType::LevelArray => {
                stores.level_arrays.get(id)?;
            }
            FieldType::Slot => {
                stores.slots.get(id)?;
            }
            FieldType::AxiomSet => {
                stores.axioms.get(id)?;
            }
            FieldType::Natural => {
                natural(id)?;
            }
            FieldType::Digest => unreachable!(),
        }
    }
    Ok(())
}
