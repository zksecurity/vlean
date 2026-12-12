//! Untrusted witness transport; see DESIGN.md section 11.2.
//!
//! Decoding checks the wire format and size limit only. It does **not**
//! validate store integrity, digest limbs, rules, or kernel acceptance. Certificates carry no
//! version; a certificate must be replayed with the catalogue it was emitted for.
use bincode::Options;
use serde::{Deserialize, Serialize};
use std::{
    collections::BTreeMap,
    fmt,
    io::{Read, Write},
};

pub mod inductive;
pub mod schema;
pub mod width;

pub type Id = u64;
pub type Digest = [u32; 8];
pub type Fields = BTreeMap<String, Field>;

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum Field {
    Integer(u64),
    Digest(Digest),
    Digests(Vec<Digest>),
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Certificate {
    pub stores: Stores,
    pub slots: Store<Slot>,
    pub imports: Vec<Import>,
    pub exports: Vec<Id>,
    pub rules: Vec<RuleInstance>,
    /// Extended occurrence sequences. Legacy lists must be empty when present.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub boundary: Option<MixedBoundary>,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Stores {
    pub expressions: Store<Expression>,
    pub levels: Store<Level>,
    pub expression_arrays: Store<ExpressionArray>,
    pub level_arrays: Store<LevelArray>,
    pub axiom_sets: Vec<AxiomSet>,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct MixedBoundary {
    pub imports: Vec<ImportEntry>,
    pub exports: Vec<ExportEntry>,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case", deny_unknown_fields)]
pub enum ImportEntry {
    Declaration(Import),
    Judgment { opening: Judgment, core: Digest },
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case", deny_unknown_fields)]
pub enum ExportEntry {
    Declaration(Id),
    Judgment {
        opening: Judgment,
        provider_rank: u64,
    },
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Judgment {
    pub kind: JudgmentKind,
    pub left: Id,
    pub right: Id,
    pub kl: u64,
    pub kr: u64,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
#[repr(u8)]
pub enum JudgmentKind {
    Check = 1,
    Infer,
    Red,
    DefEq,
    LvlLeq,
}

/// Rows need not be globally sorted; sequence numbers increase within each tag.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Store<T> {
    pub providers: u32,
    pub rows: Vec<Row<T>>,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Row<T> {
    pub seq: u64,
    pub tag: u32,
    pub node: T,
}

impl<T> Row<T> {
    /// Compute `seq * N + tag` without wrapping. This checks only the id encoding.
    pub fn id(&self, providers: u32) -> Option<Id> {
        if providers == 0 || self.tag >= providers {
            return None;
        }
        self.seq
            .checked_mul(u64::from(providers))?
            .checked_add(u64::from(self.tag))
    }
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Expression {
    pub node: ExprNode,
    pub lbr: u64,
    pub fvb: u64,
    pub lpb: u64,
    pub ax: Id,
}
#[derive(Clone, Debug, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "snake_case", deny_unknown_fields)]
pub enum ExprNode {
    Bvar {
        index: u64,
    },
    Fvar {
        level: u64,
        ty: Id,
    },
    Sort {
        level: Id,
    },
    Const {
        slot: Id,
        levels: Id,
    },
    App {
        function: Id,
        argument: Id,
    },
    Lam {
        domain: Id,
        body: Id,
    },
    Pi {
        domain: Id,
        body: Id,
    },
    Let {
        ty: Id,
        value: Id,
        body: Id,
    },
    Proj {
        structure: Id,
        index: u64,
        target: Id,
    },
    Nat {
        digits: Vec<u32>,
    },
    Str {
        value: String,
    },
}
impl ExprNode {
    pub fn mentions_private<E>(
        &self,
        slot: impl Fn(Id) -> Result<bool, E>,
        child: impl Fn(Id) -> Result<bool, E>,
    ) -> Result<bool, E> {
        match *self {
            Self::Const { slot: id, .. } => slot(id),
            Self::Fvar { ty, .. } => child(ty),
            Self::App { function, argument } => Ok(child(function)? | child(argument)?),
            Self::Lam { domain, body } | Self::Pi { domain, body } => {
                Ok(child(domain)? | child(body)?)
            }
            Self::Let { ty, value, body } => Ok(child(ty)? | child(value)? | child(body)?),
            Self::Proj {
                structure, target, ..
            } => Ok(slot(structure)? | child(target)?),
            Self::Bvar { .. } | Self::Sort { .. } | Self::Nat { .. } | Self::Str { .. } => {
                Ok(false)
            }
        }
    }
}
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Level {
    pub node: LevelNode,
    pub lpb: u64,
}
#[derive(Clone, Debug, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "snake_case", deny_unknown_fields)]
pub enum LevelNode {
    Zero,
    Succ { level: Id },
    Max { left: Id, right: Id },
    Imax { left: Id, right: Id },
    Param { index: u64 },
}
/// The id of an array is the id of its final snoc cell.
#[derive(Clone, Debug, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "snake_case", deny_unknown_fields)]
pub enum ArrayNode {
    Nil,
    Snoc { prefix: Id, entry: Id },
}
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ExpressionArray {
    pub node: ArrayNode,
    pub len: u64,
    pub lbr: u64,
    pub fvb: u64,
}
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct LevelArray {
    pub node: ArrayNode,
    pub len: u64,
    pub lpb: u64,
}
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct AxiomSet {
    pub id: Id,
    pub digest: Digest,
    /// None keeps an imported set unopened; Some([]) opens the empty set.
    pub addresses: Option<Vec<Digest>>,
}
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum SlotKind {
    Axiom,
    Definition,
    Theorem,
    Opaque,
    Inductive,
    Constructor,
    Recursor,
    Quot,
    QuotMk,
    QuotLift,
    QuotInd,
}

impl SlotKind {
    pub fn quotient_index(&self) -> Option<usize> {
        match self {
            Self::Quot => Some(0),
            Self::QuotMk => Some(1),
            Self::QuotLift => Some(2),
            Self::QuotInd => Some(3),
            _ => None,
        }
    }
}
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case", deny_unknown_fields)]
pub enum SlotRole {
    Imported,
    Admitted { rank: u64 },
    Private { rank: u64 },
}

impl SlotRole {
    pub fn admission_rank(&self) -> Option<u64> {
        match self {
            Self::Imported => None,
            Self::Admitted { rank } | Self::Private { rank } => Some(*rank),
        }
    }

    pub fn is_private(&self) -> bool {
        matches!(self, Self::Private { .. })
    }
}
#[derive(Clone, Debug, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum NameComponent {
    Str(String),
    Num(String),
}

impl NameComponent {
    pub fn macro_scoped(&self, parent_scoped: bool) -> bool {
        match self {
            Self::Str(s) => s == "_hyg",
            Self::Num(_) => parent_scoped,
        }
    }
}

pub fn name_has_macro_scopes(parts: &[NameComponent]) -> bool {
    parts
        .iter()
        .fold(false, |scoped, part| part.macro_scoped(scoped))
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Slot {
    pub kind: SlotKind,
    pub u: u64,
    pub ty: Id,
    pub value: Option<Id>,
    pub name: Digest,
    #[serde(default)]
    pub name_components: Vec<NameComponent>,
    pub ax: Id,
    pub role: SlotRole,
}
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Import {
    pub slot: Id,
    pub address: Digest,
    pub info: Digest,
    pub axioms: Digest,
    pub info_fields: Fields,
    /// Ordered REC_RULE digests opening the INFO_REC payload; empty for other kinds.
    pub recursor_rules: Vec<Digest>,
    pub bind_type: bool,
    pub bind_value: bool,
}
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct RuleInstance {
    pub rule: String,
    pub fields: Fields,
    /// None for unranked structural/hash/boundary facts.
    pub rank: Option<u64>,
}

#[derive(Clone, Copy, Debug)]
pub enum Format {
    Json,
    Bincode,
}

#[derive(Debug)]
pub enum Error {
    Io(std::io::Error),
    BoundaryFormat,
    Json(serde_json::Error),
    Bincode(bincode::Error),
    TooLarge { limit: u64 },
}
impl fmt::Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::BoundaryFormat => write!(f, "ambiguous certificate boundary format"),
            Self::Io(e) => write!(f, "certificate I/O: {e}"),
            Self::Json(e) => write!(f, "certificate JSON: {e}"),
            Self::Bincode(e) => write!(f, "certificate bincode: {e}"),
            Self::TooLarge { limit } => write!(f, "certificate exceeds {limit} byte limit"),
        }
    }
}
impl std::error::Error for Error {
    fn source(&self) -> Option<&(dyn std::error::Error + 'static)> {
        match self {
            Self::Io(e) => Some(e),
            Self::Json(e) => Some(e),
            Self::Bincode(e) => Some(e.as_ref()),
            _ => None,
        }
    }
}
fn options() -> impl Options {
    bincode::DefaultOptions::new()
        .with_fixint_encoding()
        .with_little_endian()
        .reject_trailing_bytes()
}
// Bytes 4..12 would be an impossible legacy expression row count.
const MIXED_MAGIC: &[u8] = b"VLCJ\xff\xff\xff\xff\xff\xff\xff\xff";

impl Certificate {
    pub fn declaration_imports(&self) -> impl Iterator<Item = &Import> {
        self.imports
            .iter()
            .chain(
                self.boundary
                    .iter()
                    .flat_map(|b| &b.imports)
                    .filter_map(|entry| match entry {
                        ImportEntry::Declaration(import) => Some(import),
                        _ => None,
                    }),
            )
    }

    pub fn declaration_exports(&self) -> impl Iterator<Item = Id> + '_ {
        self.exports.iter().copied().chain(
            self.boundary
                .iter()
                .flat_map(|b| &b.exports)
                .filter_map(|entry| match entry {
                    ExportEntry::Declaration(slot) => Some(*slot),
                    _ => None,
                }),
        )
    }

    /// Read exactly one certificate. Limit counts encoded bytes, including JSON whitespace.
    pub fn read(reader: impl Read, format: Format, limit: u64) -> Result<Self, Error> {
        let mut bytes = Vec::new();
        reader
            .take(limit.saturating_add(1))
            .read_to_end(&mut bytes)
            .map_err(Error::Io)?;
        if bytes.len() as u64 > limit {
            return Err(Error::TooLarge { limit });
        }
        let cert = match format {
            Format::Json => serde_json::from_slice(&bytes).map_err(Error::Json),
            Format::Bincode => {
                if let Some(payload) = bytes.strip_prefix(MIXED_MAGIC) {
                    let extended: Self = options()
                        .with_limit(limit)
                        .deserialize(payload)
                        .map_err(Error::Bincode)?;
                    if extended.boundary.is_none() {
                        return Err(Error::BoundaryFormat);
                    }
                    Ok(extended)
                } else {
                    let (stores, slots, imports, exports, rules) = options()
                        .with_limit(limit)
                        .deserialize(&bytes)
                        .map_err(Error::Bincode)?;
                    Ok(Self {
                        stores,
                        slots,
                        imports,
                        exports,
                        rules,
                        boundary: None,
                    })
                }
            }
        }?;
        cert.check_boundary_format()?;
        Ok(cert)
    }

    fn check_boundary_format(&self) -> Result<(), Error> {
        if self.boundary.is_some() && !(self.imports.is_empty() && self.exports.is_empty()) {
            return Err(Error::BoundaryFormat);
        }
        Ok(())
    }
    /// Write one certificate. For file output, callers should use a `BufWriter`
    /// and explicitly flush it to observe any delayed I/O errors.
    pub fn write(&self, mut writer: impl Write, format: Format) -> Result<(), Error> {
        self.check_boundary_format()?;
        match format {
            Format::Json => serde_json::to_writer_pretty(writer, self).map_err(Error::Json),
            Format::Bincode => {
                if self.boundary.is_some() {
                    writer.write_all(MIXED_MAGIC).map_err(Error::Io)?;
                }
                options()
                    .serialize_into(writer, self)
                    .map_err(|error| match *error {
                        bincode::ErrorKind::Io(error) => Error::Io(error),
                        _ => Error::Bincode(error),
                    })
            }
        }
    }
}
