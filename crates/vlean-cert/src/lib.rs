//! Untrusted witness transport; see DESIGN.md section 11.2.
//!
//! Decoding checks the wire format, size limit, and version only. It does **not**
//! validate store integrity, digest limbs, rules, or kernel acceptance.
use bincode::Options;
use serde::{Deserialize, Serialize};
use std::{
    collections::BTreeMap,
    fmt,
    io::{Read, Write},
};

pub mod inductive;
pub mod schema;

/// Version 2 removed the unconsumed `tele-*` and `positive-*` rules from the inventory. Version 3
/// replaced the reference-only `nested-native-copy-*` rules by the simplifying universe
/// instantiation relations (`linsts-*`, `linstls-*`, `linstas-*`, `loffset-*`, `lmax-*`,
/// `limax-*`) and made `nested-copy-*` use them. Version 4 replaced the reference-only nested
/// publication (`adm-nested-block` with `nested-publish-member` and `nested-publish-rule`) by the
/// chained publication rules `nested-publish-type`, `-aux`, `-ctor`, and `-rule` sealed by
/// `adm-nested-block`, all with circuit implementations.
pub const VERSION: u32 = 4;
pub type Id = u64;
pub type Digest = [u32; 8];
pub type Fields = BTreeMap<String, Field>;

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum Field {
    Integer(u64),
    Digest(Digest),
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Certificate {
    pub version: u32,
    pub stores: Stores,
    pub slots: Store<Slot>,
    pub imports: Vec<Import>,
    pub exports: Vec<Id>,
    pub prims: Digest,
    pub rules: Vec<RuleInstance>,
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
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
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
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Level {
    pub node: LevelNode,
    pub lpb: u64,
}
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case", deny_unknown_fields)]
pub enum LevelNode {
    Zero,
    Succ { level: Id },
    Max { left: Id, right: Id },
    Imax { left: Id, right: Id },
    Param { index: u64 },
}
/// The id of an array is the id of its final snoc cell.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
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
}
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case", deny_unknown_fields)]
pub enum SlotRole {
    Imported,
    Admitted { rank: u64 },
}
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Slot {
    pub kind: SlotKind,
    pub u: u64,
    pub ty: Id,
    pub value: Option<Id>,
    pub name: Digest,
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
    Json(serde_json::Error),
    Bincode(bincode::Error),
    UnsupportedVersion(u32),
    TooLarge { limit: u64 },
}
impl fmt::Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Io(e) => write!(f, "certificate I/O: {e}"),
            Self::Json(e) => write!(f, "certificate JSON: {e}"),
            Self::Bincode(e) => write!(f, "certificate bincode: {e}"),
            Self::UnsupportedVersion(v) => write!(f, "unsupported certificate version {v}"),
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
impl Certificate {
    fn check_version(&self) -> Result<(), Error> {
        if self.version == VERSION {
            Ok(())
        } else {
            Err(Error::UnsupportedVersion(self.version))
        }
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
        let cert: Self = match format {
            Format::Json => serde_json::from_slice(&bytes).map_err(Error::Json)?,
            Format::Bincode => options()
                .with_limit(limit)
                .deserialize(&bytes)
                .map_err(Error::Bincode)?,
        };
        cert.check_version()?;
        Ok(cert)
    }
    /// Write one certificate. For file output, callers should use a `BufWriter`
    /// and explicitly flush it to observe any delayed I/O errors.
    pub fn write(&self, mut writer: impl Write, format: Format) -> Result<(), Error> {
        self.check_version()?;
        match format {
            Format::Json => serde_json::to_writer_pretty(writer, self).map_err(Error::Json),
            Format::Bincode => {
                let bytes = options().serialize(self).map_err(Error::Bincode)?;
                writer.write_all(&bytes).map_err(Error::Io)
            }
        }
    }
}
