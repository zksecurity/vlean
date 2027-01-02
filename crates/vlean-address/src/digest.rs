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
/// An opaque value, for example, enters the address and stays out of the info.
/// The text form is 64 hex digits. It carries no scope or version, so an info
/// digest can be the same across Lean releases. Use [`Address`] as the key.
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

/// The content address of a named Lean declaration.
///
/// The resolver hashes the [scope](crate::ADDRESS_SCOPE), [address scheme
/// version](crate::ADDRESS_VERSION) and [Lean release](crate::LEAN_VERSION)
/// into each declaration address. Store the resulting 64 lowercase hex digits.
///
/// Parsing text or converting words checks only the [digest encoding](Digest).
/// A digest alone cannot tell you which scheme produced it or whether it names
/// a declaration. Compare it with the result of [`Resolver::address`](crate::Resolver::address)
/// on a trusted export or verify a VLean opening.
///
/// ```
/// use vlean_address::{Address, ErrorKind};
///
/// let text = "2a3d5bec1dde274222c5018607d2fb025e3d44ca2b9a623b4b91f0dc576d0fe3";
/// let address: Address = text.parse()?;
/// assert_eq!(address.to_string(), text);
/// assert_eq!(Address::try_from(address.to_words())?, address);
/// let error = text.to_uppercase().parse::<Address>().unwrap_err();
/// assert_eq!(error.kind(), ErrorKind::InvalidAddress);
/// # Ok::<(), vlean_address::Error>(())
/// ```
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Address(Digest);

impl Address {
    /// Recompute an address from the outer hash inputs of a declaration.
    ///
    /// Use the first preimage in a VLean opening (`decl[0]`). Compare the result
    /// with the expected address. This checks the declaration domain, tag, fields
    /// and payload length. The payload digests stay opaque. It does not check the
    /// declaration's dependencies, its info digest, tree membership or a proof.
    ///
    /// # Errors
    ///
    /// Returns [`ErrorKind::InvalidPreimage`] for an unsupported domain or a
    /// noncanonical declaration preimage, including explicit header padding.
    ///
    /// ```
    /// use vlean_address::{Address, Digest};
    ///
    /// // The opening for the axiom baseP in PhaseA.
    /// let fields = [7760997, 6385249, 6579314, 17048576, 0];
    /// let payload: [Digest; 2] = [
    ///     "5b0728d3189fe71116f9d4bf6d6430a5007a0e50384f25375abbb14a0f44bbb2".parse()?,
    ///     "0d48f2454c058b8e6242906b3b0e4422529e3d960fa50ddd6769a3204abbca50".parse()?,
    /// ];
    /// let expected: Address =
    ///     "38aad0986b4421151f7e76412d73ab3d1420293c025f41b4682edd2f10168c60".parse()?;
    /// assert_eq!(Address::from_preimage(48, &fields, &payload)?, expected);
    /// # Ok::<(), vlean_address::Error>(())
    /// ```
    pub fn from_preimage(tag: u32, fields: &[u64], payload: &[Digest]) -> Result<Self, Error> {
        vlean_export::consumer::address_parameters(tag, fields, payload.len())
            .map_err(|e| Error::new(ErrorKind::InvalidPreimage, e.to_string()))?;
        let payload: Vec<_> = payload.iter().copied().map(crate::field).collect();
        let digest = h::hash_tagged(tag, fields, &payload)
            .map_err(|e| Error::new(ErrorKind::InvalidPreimage, e.to_string()))?;
        Ok(Self(Digest::from_field(digest)))
    }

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

impl TryFrom<[u32; 8]> for Address {
    type Error = Error;

    /// Fails with [`ErrorKind::InvalidAddress`] when a limb is 2,013,265,921 or more.
    fn try_from(words: [u32; 8]) -> Result<Self, Error> {
        Digest::try_from(words).map(Self).map_err(invalid_address)
    }
}

impl fmt::Display for Address {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.0.fmt(f)
    }
}

impl fmt::Debug for Address {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "Address({})", self.0)
    }
}

impl FromStr for Address {
    type Err = Error;

    fn from_str(text: &str) -> Result<Self, Error> {
        text.parse().map(Self).map_err(invalid_address)
    }
}

fn invalid_address(error: Error) -> Error {
    Error::new(
        ErrorKind::InvalidAddress,
        format!("invalid address: {error}"),
    )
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
}
