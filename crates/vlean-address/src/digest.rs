use crate::{Error, ErrorKind};
use std::{fmt, str::FromStr};
use vlean_hash as h;

/// The BabyBear prime. Every limb of a digest is below it.
const MODULUS: u32 = 2_013_265_921;

/// A raw hash value: eight field elements, each below 2,013,265,921.
///
/// A digest carries no label. It is what names, terms and the entries of a
/// [`Preimage`](crate::Preimage) hash to. Its text form is 64 lowercase hex digits, eight
/// per limb, limb zero first. Digests order by their limbs, limb zero first.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Digest([u32; 8]);

impl Digest {
    /// The eight limbs, limb zero first.
    pub fn to_words(self) -> [u32; 8] {
        self.0
    }

    pub(crate) fn from_field(digest: h::Digest) -> Self {
        Self(h::to_u32s(&digest))
    }
}

impl TryFrom<[u32; 8]> for Digest {
    type Error = Error;

    /// Fails with [`ErrorKind::InvalidDigest`] when a limb is 2,013,265,921 or more.
    fn try_from(words: [u32; 8]) -> Result<Self, Error> {
        if words.iter().any(|&word| word >= MODULUS) {
            return Err(Error::new(
                ErrorKind::InvalidDigest,
                "a digest limb is not below 2013265921",
            ));
        }
        Ok(Self(words))
    }
}

impl fmt::Display for Digest {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        for word in self.0 {
            write!(f, "{word:08x}")?;
        }
        Ok(())
    }
}

impl fmt::Debug for Digest {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "Digest({self})")
    }
}

impl FromStr for Digest {
    type Err = Error;

    fn from_str(text: &str) -> Result<Self, Error> {
        let hex = |c: u8| c.is_ascii_digit() || (b'a'..=b'f').contains(&c);
        if text.len() != 64 || !text.bytes().all(hex) {
            return Err(Error::new(
                ErrorKind::InvalidDigest,
                "expected 64 lowercase hex digits",
            ));
        }
        let mut words = [0; 8];
        for (i, word) in words.iter_mut().enumerate() {
            // Eight hex digits always fit.
            *word = u32::from_str_radix(&text[8 * i..8 * i + 8], 16).unwrap_or(u32::MAX);
        }
        Self::try_from(words)
    }
}

/// The digest of what a dependent declaration can use from a declaration.
///
/// An address identifies a declaration; its info digest commits to the part of it that
/// other declarations see. An opaque value, for example, enters the address and stays out
/// of the info. The text form is the bare 64 hex digits of the digest.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct InfoDigest(Digest);

impl InfoDigest {
    /// The raw digest.
    pub fn digest(self) -> Digest {
        self.0
    }

    /// The eight limbs, limb zero first.
    pub fn to_words(self) -> [u32; 8] {
        self.0.to_words()
    }

    pub(crate) fn new(digest: Digest) -> Self {
        Self(digest)
    }
}

impl TryFrom<[u32; 8]> for InfoDigest {
    type Error = Error;

    /// Fails with [`ErrorKind::InvalidDigest`] when a limb is 2,013,265,921 or more.
    fn try_from(words: [u32; 8]) -> Result<Self, Error> {
        Digest::try_from(words).map(Self)
    }
}

impl fmt::Display for InfoDigest {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.0.fmt(f)
    }
}

impl fmt::Debug for InfoDigest {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "InfoDigest({})", self.0)
    }
}

impl FromStr for InfoDigest {
    type Err = Error;

    fn from_str(text: &str) -> Result<Self, Error> {
        text.parse().map(Self)
    }
}

/// The identifier of a named Lean declaration.
///
/// An address is a digest together with the scope, the version of the address scheme and
/// the Lean release, all three of which are hashed into the digest. This crate supports
/// one such triple, so every `Address` value has the same label and two addresses are
/// equal exactly when their digests are.
///
/// The text form is the complete key to store and compare:
///
/// ```text
/// vleanaddr:v1:lean-4.36.0:2a3d5bec1dde274222c5018607d2fb025e3d44ca2b9a623b4b91f0dc576d0fe3
/// ```
///
/// Parsing checks the label and the shape of the digest. It cannot tell whether the
/// digest is the address of any declaration; only a [`Resolver`](crate::Resolver) produces
/// addresses that are. For that reason there is no conversion from a [`Digest`] or from
/// raw words.
///
/// ```
/// use vlean_address::{Address, ErrorKind};
///
/// let text = format!("vleanaddr:v1:lean-4.36.0:{}", "0".repeat(64));
/// let address: Address = text.parse()?;
/// assert_eq!(address.to_string(), text);
/// assert_eq!((address.scope(), address.version()), ("vleanaddr", 1));
/// assert_eq!(address.lean_version(), "4.36.0");
///
/// let other = text.replace("lean-4.36.0", "lean-4.37.0");
/// let error = other.parse::<Address>().unwrap_err();
/// assert_eq!(error.kind(), ErrorKind::UnsupportedLean);
/// # Ok::<(), vlean_address::Error>(())
/// ```
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Address(Digest);

impl Address {
    /// The family of identifiers, `vleanaddr`.
    pub fn scope(self) -> &'static str {
        h::ADDRESS_SCOPE
    }

    /// The version of the address scheme.
    pub fn version(self) -> u32 {
        h::ADDRESS_VERSION
    }

    /// The Lean release whose declarations this address identifies, such as `4.36.0`.
    pub fn lean_version(self) -> &'static str {
        h::LEAN_VERSION
    }

    /// The digest without its label.
    pub fn digest(self) -> Digest {
        self.0
    }

    pub(crate) fn new(digest: Digest) -> Self {
        Self(digest)
    }
}

impl fmt::Display for Address {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}{}", h::ADDRESS_PREFIX, self.0)
    }
}

impl fmt::Debug for Address {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "Address({self})")
    }
}

/// Whether `text` is a decimal numeral without a sign or a leading zero.
fn canonical(text: &str) -> bool {
    text == "0" || (!text.is_empty() && !text.starts_with('0') && digits(text))
}

fn digits(text: &str) -> bool {
    text.bytes().all(|c| c.is_ascii_digit())
}

impl FromStr for Address {
    type Err = Error;

    fn from_str(text: &str) -> Result<Self, Error> {
        let invalid = |message: &str| Error::new(ErrorKind::InvalidAddress, message);
        let expected = || invalid("expected vleanaddr:v<version>:lean-<release>:<64 hex digits>");
        let mut fields = text.split(':');
        let (Some(scope), Some(version), Some(lean), Some(digest), None) = (
            fields.next(),
            fields.next(),
            fields.next(),
            fields.next(),
            fields.next(),
        ) else {
            return Err(expected());
        };
        if scope != h::ADDRESS_SCOPE {
            return Err(Error::new(
                ErrorKind::UnsupportedScope,
                format!("unsupported address scope {scope:?}"),
            ));
        }
        let version = version.strip_prefix('v').filter(|v| canonical(v));
        let version = version.ok_or_else(expected)?;
        if version != h::ADDRESS_VERSION.to_string() {
            return Err(Error::new(
                ErrorKind::UnsupportedAddressVersion,
                format!("unsupported address version {version}"),
            ));
        }
        let release = lean.strip_prefix("lean-").ok_or_else(expected)?;
        let parts: Vec<_> = release.split('.').collect();
        if parts.len() != 3 || !parts.iter().all(|part| canonical(part)) {
            return Err(expected());
        }
        if release != h::LEAN_VERSION {
            return Err(Error::new(
                ErrorKind::UnsupportedLean,
                format!(
                    "the address is for Lean {release}; this library addresses Lean {}",
                    h::LEAN_VERSION
                ),
            ));
        }
        let digest = digest
            .parse()
            .map_err(|e: Error| invalid(&format!("invalid address digest: {e}")))?;
        Ok(Self(digest))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn the_limb_bound_is_the_field_modulus() {
        let top = h::from_u32s([MODULUS - 1; 8]);
        assert_eq!(Digest::from_field(top).to_words(), [MODULUS - 1; 8]);
        assert!(std::panic::catch_unwind(|| h::from_u32s([MODULUS; 8])).is_err());
    }

    #[test]
    fn the_label_is_the_hashed_prefix() {
        let label = format!(
            "{}:v{}:lean-{}:",
            h::ADDRESS_SCOPE,
            h::ADDRESS_VERSION,
            h::LEAN_VERSION
        );
        assert_eq!(label, h::ADDRESS_PREFIX);
        // The scope is hashed as three big-endian triples of its bytes, then one word
        // packs the version and the release.
        let scope: Vec<u8> = h::ADDRESS_FIELDS[..3]
            .iter()
            .flat_map(|word| word.to_be_bytes()[5..].to_vec())
            .collect();
        assert_eq!(scope, h::ADDRESS_SCOPE.as_bytes());
        let [version, major, minor, patch] = (h::ADDRESS_FIELDS[3] as u32).to_be_bytes();
        assert_eq!(u32::from(version), h::ADDRESS_VERSION);
        assert_eq!(format!("{major}.{minor}.{patch}"), h::LEAN_VERSION);
    }
}
