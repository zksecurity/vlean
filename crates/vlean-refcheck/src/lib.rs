//! Success establishes the conditional batch statement given by the returned
//! commitments. Callers must authenticate the imports.
mod boundary;
pub mod dependencies;
mod digest;
mod direct;
mod ranked;
mod stores;
mod structural;

use std::{collections::BTreeSet, fmt};
use vlean_cert::schema::{catalog, FieldType, RuleSchema};
use vlean_cert::{Certificate, Digest, Field, Fields, RuleInstance};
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

/// Widest rank accepted by the shared certificate intake.
pub const DEFAULT_RANK_BITS: u32 = vlean_cert::width::INTEGER_LIMIT.ilog2();

#[derive(Debug, Clone, Copy, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub struct Core {
    pub address: Digest,
    pub info: Digest,
    pub axioms: Digest,
}

/// Typed witness at an import-chain or export-tree index of the checked certificate.
#[derive(Debug, Clone, Copy, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub enum CheckedOpening {
    Declaration {
        slot: vlean_cert::Id,
    },
    Judgment {
        opening: vlean_cert::Judgment,
        left_digest: Digest,
        right_digest: Digest,
    },
}

#[derive(Debug, Clone, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub struct CheckedBatch {
    /// Cores in the certificate's import-chain order.
    pub imports: Vec<Core>,
    /// Same occurrence indices as `imports`.
    pub import_openings: Vec<CheckedOpening>,
    pub import_chain: Digest,
    /// Cores in the certificate's export-tree order.
    pub exports: Vec<Core>,
    /// Same occurrence indices as `exports`.
    pub export_openings: Vec<CheckedOpening>,
    pub export_root: Digest,
}

/// Replay all rows, including rows unused by any export.
pub fn check(certificate: &Certificate) -> Result<CheckedBatch> {
    check_with_rank_bits(certificate, DEFAULT_RANK_BITS)
}

/// Replay with ranks in `[0, 2^rank_bits)`. Zero is exclusive to imports.
pub fn check_with_rank_bits(certificate: &Certificate, rank_bits: u32) -> Result<CheckedBatch> {
    replay(certificate, rank_bits, &[])
}

/// Replay as `check`, with the nested public facts `assumed` given without a row. Each fact is
/// a contract bus name and its field values in contract order (digests as eight words). For
/// tests only: it states by hand the facts of rules that are not written yet, so it exists only
/// with the `assumed-facts-test-support` feature, which only dev-dependencies enable.
#[cfg(feature = "assumed-facts-test-support")]
#[doc(hidden)]
pub fn check_assuming(
    certificate: &Certificate,
    assumed: &[(&str, Vec<u64>)],
) -> Result<CheckedBatch> {
    let facts = assumed
        .iter()
        .map(|(bus, values)| {
            structural::NpFact::from_parts(bus, values)
                .ok_or_else(|| Error(format!("unknown nested public fact {bus}{values:?}")))
        })
        .collect::<Result<Vec<_>>>()?;
    replay(certificate, DEFAULT_RANK_BITS, &facts)
}

fn replay(
    certificate: &Certificate,
    rank_bits: u32,
    assumed: &[structural::NpFact],
) -> Result<CheckedBatch> {
    require(
        (1..=DEFAULT_RANK_BITS).contains(&rank_bits),
        "rank width must be between 1 and 28 bits",
    )?;
    certificate.validate_widths()?;
    let rank_limit = 1 << rank_bits;
    let mut stores = Stores::new(certificate, rank_limit)?;
    let boundary = boundary::Boundary::new(certificate, &stores)?;
    let interface_stores = vlean_cert::inductive::interfaces::Stores::new(certificate)?;
    let groups = vlean_cert::inductive::interfaces::groups(certificate, &interface_stores)?;
    let mut hashes = digest::Digests::new(&boundary.addresses, &groups);
    let mut structural = structural::Structural::default();
    for &fact in assumed {
        structural.insert(fact.into());
    }
    let mut ranked = Vec::new();
    let mut unranked = Vec::new();
    let mut blocks = Vec::new();
    let mut facts = ranked::Facts::default();
    let mut spans = BTreeSet::new();
    // A nested member's address is a claim checked by its publication row, as in the K
    // witness. Seed them first: a later family, and any row's conclusion, may hash one.
    for (index, row) in certificate.rules.iter().enumerate() {
        if row.rule.starts_with("np-seal-publish-") {
            (|| {
                catalog().validate_rule_shape(row)?;
                let schema = catalog().rule(&row.rule).expect("checked rule name");
                validate_fields(row, schema, &stores)?;
                hashes.seed_nested_publication(&stores, row)
            })()
            .map_err(|error| rule_error(index, row, error))?;
        }
    }
    for (index, row) in certificate.rules.iter().enumerate() {
        dependencies::row(index);
        structural.row = index;
        let checked = (|| {
            catalog().validate_rule_shape(row)?;
            let schema = catalog().rule(&row.rule).expect("checked rule name");
            validate_fields(row, schema, &stores)?;
            if row.rule == vlean_cert::inductive::interfaces::CLAIM {
                return Ok(());
            }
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
                    "adm-direct" | "adm-direct-prop" => blocks.push((rank, index, row)),
                    _ => (),
                }
                // A nested public row ranked at `first` also gives unranked facts.
                if structural::nested_public_family(&row.rule).is_some() {
                    for fact in structural::conclusions(row, &stores, &mut hashes)? {
                        structural.insert(fact);
                    }
                }
                ranked.push((rank, index, row));
            } else {
                for fact in structural::conclusions(row, &stores, &mut hashes)? {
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
    for (index, row) in unranked {
        dependencies::row(index);
        structural
            .validate(row, &stores, &mut hashes)
            .map_err(|error| rule_error(index, row, error))?;
    }
    let judgment_imports = boundary.bind_imports(certificate, &stores, &mut hashes, &mut facts)?;
    // Ordinary premises use strict ranks. At the seal, replay constructors,
    // member recursors, and then the completed block.
    ranked.sort_unstable_by_key(|&(rank, index, row)| {
        let phase = match row.rule.as_str() {
            "recursor-direct-rule" => 1,
            "family-ctor" | "adm-direct" | "adm-direct-prop" => 2,
            "adm-family" => 3,
            "adm-family-block" => 4,
            _ => 0,
        };
        (rank, phase, index)
    });
    for (rank, index, row) in ranked {
        dependencies::row(index);
        facts.row = index;
        facts
            .validate(row, rank, &mut stores, &structural, &mut hashes)
            .map_err(|error| rule_error(index, row, error))?;
    }
    facts.finish()?;
    structural.finish()?;
    let checked = boundary.finish(certificate, &stores, &mut hashes, &facts, judgment_imports)?;
    hashes.check_interfaces(&interface_stores, &stores)?;
    Ok(checked)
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
        if *kind == FieldType::Digests {
            // The block opening checks the length and canonicalizes every digest.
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
            FieldType::Digest | FieldType::Digests => unreachable!(),
        }
    }
    Ok(())
}

/// Digests that a hand-built certificate must carry in its own rows, computed as the replay
/// computes them. For tests only: a certificate built by hand has no recorder to fill these in.
/// The setup seeds imported addresses and the nested public publication rows' member addresses;
/// it does not open family, direct or constructor-free blocks.
#[doc(hidden)]
pub mod test_support {
    use super::*;
    use std::collections::BTreeMap;
    use vlean_cert::inductive::interfaces::{self, Stores as InterfaceStores};
    use vlean_cert::Id;

    fn with_digests<T>(
        certificate: &Certificate,
        f: impl FnOnce(
            &Stores<'_>,
            &mut digest::Digests<'_>,
            &InterfaceStores<'_>,
            &BTreeMap<u64, interfaces::Group>,
        ) -> Result<T>,
    ) -> Result<T> {
        certificate.validate_widths()?;
        let stores = Stores::new(certificate, 1 << DEFAULT_RANK_BITS)?;
        let boundary = boundary::Boundary::new(certificate, &stores)?;
        let interface_stores = InterfaceStores::new(certificate)?;
        let groups = interfaces::groups(certificate, &interface_stores)?;
        let mut hashes = digest::Digests::new(&boundary.addresses, &groups);
        for row in &certificate.rules {
            if row.rule.starts_with("np-seal-publish-") {
                hashes.seed_nested_publication(&stores, row)?;
            }
        }
        f(&stores, &mut hashes, &interface_stores, &groups)
    }

    /// The digest a `bldigest` row claims: `e` with the constants of `block` read by position.
    pub fn block_digest(certificate: &Certificate, block: Id, e: Id) -> Result<Digest> {
        with_digests(certificate, |stores, hashes, _, _| {
            Ok(hash::to_u32s(&hashes.block_expr(stores, block, e)?))
        })
    }

    /// The digest of the closed expression `e`.
    pub fn expr_digest(certificate: &Certificate, e: Id) -> Result<Digest> {
        with_digests(certificate, |stores, hashes, _, _| {
            Ok(hash::to_u32s(&hashes.expr(stores, e)?))
        })
    }

    /// The commitment an `inductive-interfaces` row at `admission` claims: the interface root of
    /// the members published at that rank (no claim row for that rank yet).
    pub fn interface_root(certificate: &Certificate, admission: u64) -> Result<Digest> {
        with_digests(certificate, |stores, hashes, interface_stores, groups| {
            let group = groups
                .get(&admission)
                .ok_or_else(|| Error(format!("no member published at rank {admission}")))?;
            Ok(hash::to_u32s(&hashes.interface_root(
                interface_stores,
                stores,
                group,
            )?))
        })
    }
}
