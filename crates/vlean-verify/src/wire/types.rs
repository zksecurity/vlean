//! The scalar and record encodings shared by all three file kinds.
use super::*;
use serde::{Deserialize, Serialize};
use std::{fmt, str::FromStr};

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug, Serialize, Deserialize)]
#[serde(try_from = "String", into = "String")]
pub struct Hex(h::Digest);
impl Hex {
    pub fn digest(self) -> h::Digest {
        self.0
    }
    pub fn empty() -> Self {
        Self(h::empty())
    }
}
impl From<h::Digest> for Hex {
    fn from(d: h::Digest) -> Self {
        Self(d)
    }
}
impl From<Hex> for String {
    fn from(d: Hex) -> Self {
        d.to_string()
    }
}
impl fmt::Display for Hex {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        for w in h::to_u32s(&self.0) {
            write!(f, "{w:08x}")?;
        }
        Ok(())
    }
}
impl TryFrom<String> for Hex {
    type Error = eyre::Report;
    fn try_from(s: String) -> Result<Self> {
        s.parse()
    }
}
impl FromStr for Hex {
    type Err = eyre::Report;
    fn from_str(s: &str) -> Result<Self> {
        ensure!(
            s.len() == 64
                && s.bytes()
                    .all(|c| c.is_ascii_digit() || (b'a'..=b'f').contains(&c)),
            "expected 64 lowercase hex digits"
        );
        let mut words = [0; 8];
        for (i, w) in words.iter_mut().enumerate() {
            *w = u32::from_str_radix(&s[8 * i..8 * i + 8], 16)?;
        }
        Ok(Self(crate::digest(words)?))
    }
}

#[derive(Clone, Debug, Serialize, Deserialize, PartialEq, Eq)]
pub struct Preimage(pub u32, pub Vec<u64>, pub Vec<Hex>);
pub type Declaration = [Preimage; 2];
impl Preimage {
    pub(crate) fn new(tag: u32, fields: &[u64], payload: &[h::Digest]) -> Self {
        Self(
            tag,
            fields.to_vec(),
            payload.iter().copied().map(Hex::from).collect(),
        )
    }
    pub(crate) fn hash(&self) -> Result<Hex> {
        Ok(h::hash_tagged(
            self.0,
            &self.1,
            &self.2.iter().map(|x| x.0).collect::<Vec<_>>(),
        )?
        .into())
    }
}
pub(crate) fn interface([a, i]: &Declaration) -> Result<(Hex, Hex)> {
    let valid = match (a.0, i.0, a.1.as_slice(), i.1.as_slice()) {
        (48, 64, [u], [v]) | (49, 65, [u], [v]) | (50, 66, [u], [v]) => {
            let value = a.0 == 49;
            u == v
                && a.2.len() == 2 + usize::from(value)
                && i.2.len() == 1 + usize::from(a.0 == 49)
                && a.2[1..1 + i.2.len()] == i.2
        }
        (51, 67, [u], [v]) => u == v && a.2.len() == 3 && i.2 == a.2[..2],
        (54, 68, [0, _, 0], [_, _, _, _, b]) => *b <= 1 && a.2.len() == 1 && i.2.len() == 2,
        (54, 69, [1, _, _], [_, _, _]) => a.2.len() == 1 && i.2.len() == 2,
        (54, 70, [2, _, 0], [_, _, _, _, _, b, n]) => {
            *b <= 1 && a.2.len() == 1 && i.2.len().checked_sub(2).map(|v| v as u64) == Some(*n)
        }
        (56, 72, [k], [u]) => {
            *k < 4
                && *u == h::quotient::package().members[*k as usize].universes
                && a.2.len() == 1
                && i.2.len() == 1
        }
        _ => false,
    };
    ensure!(valid, "invalid declaration preimage pair");
    Ok((a.hash()?, i.hash()?))
}

/// Recover the name committed by a validated declaration preimage.
/// The digest of the name in a declaration's preimages.
pub fn declaration_name([address, info]: &Declaration) -> h::Digest {
    match address.0 {
        h::tag::ADDR_MEMBER => info.2[0].digest(),
        h::tag::ADDR_QUOT => h::quotient::package().members[address.1[0] as usize].name,
        _ => address.2[0].digest(),
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "lowercase")]
pub enum Kind {
    Publication,
    Claim,
    List,
}
impl Kind {
    /// The version of the wire format for this kind of file.
    pub(crate) fn version(self) -> u32 {
        match self {
            Self::Claim => 2,
            Self::Publication | Self::List => 1,
        }
    }
}
impl std::fmt::Display for Kind {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(match self {
            Self::Publication => "publication",
            Self::Claim => "claim",
            Self::List => "list",
        })
    }
}
pub type PathStep = (u8, Hex);
#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(tag = "k", rename_all = "lowercase", deny_unknown_fields)]
pub enum Record {
    Header {
        format: String,
        version: u32,
        hash_version: u32,
        kind: Kind,
        before: Hex,
        after: Hex,
    },
    Set {
        id: usize,
        axioms: Vec<Hex>,
    },
    Leaf {
        name: String,
        address: Hex,
        info: Hex,
        decl: Declaration,
        set: usize,
    },
    Empty {},
    Base {
        root: Hex,
    },
    Node {},
    Opening {
        /// The declaration's name in its shortest `ExportName` spelling.
        name: String,
        address: Hex,
        info: Hex,
        decl: Declaration,
        set: usize,
        path: Vec<PathStep>,
    },
    Proof {
        codec: String,
        data: String,
    },
}
impl Record {
    pub fn header(kind: Kind, before: Hex, after: Hex) -> Self {
        Self::Header {
            format: "vlean".into(),
            version: kind.version(),
            hash_version: h::HASH_VERSION,
            kind,
            before,
            after,
        }
    }
    /// The bytes of a proof record.
    pub fn proof_bytes(&self) -> Result<Vec<u8>> {
        let Self::Proof { codec, data } = self else {
            bail!("expected a proof record");
        };
        ensure!(codec == CODEC, "unknown proof codec");
        Ok(STANDARD.decode(data)?)
    }
    pub fn proof(bytes: &[u8]) -> Self {
        Self::Proof {
            codec: CODEC.into(),
            data: STANDARD.encode(bytes),
        }
    }
}
