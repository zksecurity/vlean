use crate::{Digest, Error, ErrorKind};
use std::{cmp::Ordering, fmt, hash, str::FromStr};
use vlean_export::consumer;
use vlean_hash::{self as h, NamePart};

/// A natural number of any size, as a numeric name component holds one.
///
/// ```
/// use vlean_address::Nat;
///
/// let big: Nat = "18446744073709551617".parse()?;
/// assert!(big > Nat::from(u64::MAX));
/// assert_eq!(big.to_string(), "18446744073709551617");
/// assert!("007".parse::<Nat>().is_err());
/// # Ok::<(), vlean_address::Error>(())
/// ```
#[derive(Clone, PartialEq, Eq, Hash)]
pub struct Nat(Box<str>);

impl Nat {
    /// The decimal digits, without a leading zero.
    pub fn as_str(&self) -> &str {
        &self.0
    }
}

impl From<u64> for Nat {
    fn from(value: u64) -> Self {
        Self(value.to_string().into())
    }
}

impl FromStr for Nat {
    type Err = Error;

    /// Reads decimal digits. A sign, a leading zero or an empty string is an error.
    fn from_str(text: &str) -> Result<Self, Error> {
        let digits = !text.is_empty() && text.bytes().all(|c| c.is_ascii_digit());
        if !digits || (text != "0" && text.starts_with('0')) {
            return Err(Error::new(
                ErrorKind::InvalidName,
                format!("{text:?} is not a natural number in canonical decimal"),
            ));
        }
        Ok(Self(text.into()))
    }
}

impl fmt::Display for Nat {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.0)
    }
}

impl fmt::Debug for Nat {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.0)
    }
}

impl Ord for Nat {
    fn cmp(&self, other: &Self) -> Ordering {
        // Canonical numerals compare by length, then digit by digit.
        (self.0.len(), &self.0).cmp(&(other.0.len(), &other.0))
    }
}

impl PartialOrd for Nat {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

/// One component of a [`Name`]: a string or a number.
///
/// The string `"1"` and the number `1` are different components.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Component {
    /// Any string, including the empty one and strings that contain dots.
    Str(String),
    /// A natural number of any size.
    Num(Nat),
}

impl From<&str> for Component {
    fn from(text: &str) -> Self {
        Self::Str(text.to_owned())
    }
}

impl From<String> for Component {
    fn from(text: String) -> Self {
        Self::Str(text)
    }
}

impl From<Nat> for Component {
    fn from(number: Nat) -> Self {
        Self::Num(number)
    }
}

impl From<u64> for Component {
    fn from(number: u64) -> Self {
        Self::Num(number.into())
    }
}

impl Component {
    fn part(&self) -> NamePart {
        match self {
            Self::Str(text) => NamePart::Str(text.clone()),
            Self::Num(number) => NamePart::Num(number.as_str().to_owned()),
        }
    }
}

/// The name of a Lean declaration: a sequence of string and number components.
///
/// Lean names are structural. `Nat.add` has the two string components `Nat` and `add`,
/// and a single component can itself contain a dot. Declarations are looked up by this
/// structure, never by their dotted spelling, because different names can be spelled alike:
///
/// ```
/// use vlean_address::{Component, Name};
///
/// let numeric: Name = "A.1".parse()?;
/// let text: Name = "A.«1»".parse()?;
/// let single = Name::from_components([Component::from("A.1")])?;
/// assert_eq!(numeric.components(), [Component::from("A"), Component::from(1)]);
/// assert_ne!(numeric, text);
/// assert_ne!(text, single);
/// assert_ne!(numeric, single);
/// for name in [&numeric, &text, &single] {
///     assert_eq!(name.dotted(), "A.1");
/// }
/// # Ok::<(), vlean_address::Error>(())
/// ```
///
/// # Text form
///
/// [`FromStr`] reads components separated by dots. A component in `«»` is a string and
/// may contain dots; a bare run of digits is a number; any other bare component is a
/// string. Numbers have no leading zero. [`Display`](fmt::Display) writes the same form
/// and quotes only the strings that need it, so a displayed name parses back to itself.
///
/// Two kinds of names have no text form: the anonymous name, which has no components,
/// and names with a string that contains `»`. Build those with
/// [`from_components`](Self::from_components). They display as `[anonymous]` and with the
/// string quoted as it is.
///
/// Equality, ordering and hashing follow the components.
#[derive(Clone)]
pub struct Name {
    components: Vec<Component>,
    digest: Digest,
}

impl Name {
    /// The name with these components, outermost first: `Nat.add` is `["Nat", "add"]`.
    ///
    /// Every sequence of components is a name, including the empty sequence. The only
    /// failure is [`ErrorKind::InvalidName`] for a component too long to encode, which
    /// takes a string of more than a billion characters.
    ///
    /// ```
    /// use vlean_address::{Component, Name};
    ///
    /// let name = Name::from_components(["Nat".into(), "add".into()])?;
    /// assert_eq!(name, "Nat.add".parse()?);
    /// let anonymous = Name::from_components(Vec::<Component>::new())?;
    /// assert!(anonymous.components().is_empty());
    /// # Ok::<(), vlean_address::Error>(())
    /// ```
    pub fn from_components(components: impl IntoIterator<Item = Component>) -> Result<Self, Error> {
        let components: Vec<_> = components.into_iter().collect();
        let mut digest = h::name_anon();
        for component in &components {
            let next = match component {
                Component::Str(text) => h::name_str(&digest, text),
                Component::Num(number) => h::name_num(&digest, number.as_str()),
            };
            digest = next.map_err(|_| {
                Error::new(
                    ErrorKind::InvalidName,
                    "a name component is too long to encode",
                )
            })?;
        }
        Ok(Self {
            components,
            digest: Digest::from_field(digest),
        })
    }

    pub(crate) fn from_parts(parts: &[NamePart]) -> Result<Self, Error> {
        Self::from_components(parts.iter().map(component))
    }

    /// A name whose digest is already known.
    pub(crate) fn known(parts: &[NamePart], digest: h::Digest) -> Self {
        Self {
            components: parts.iter().map(component).collect(),
            digest: Digest::from_field(digest),
        }
    }

    /// The components, outermost first.
    pub fn components(&self) -> &[Component] {
        &self.components
    }

    /// The hash of the name, as it enters the address of the declaration.
    pub fn digest(&self) -> Digest {
        self.digest
    }

    /// The components joined by dots, without quotes.
    ///
    /// This is the spelling that VLean publications show next to an address. It is a hint
    /// for readers: distinct names can share it, so it does not identify a declaration.
    pub fn dotted(&self) -> String {
        consumer::dotted(&self.parts())
    }

    fn parts(&self) -> Vec<NamePart> {
        self.components.iter().map(Component::part).collect()
    }
}

/// A component from an export or from the name grammar. Its numerals are canonical.
fn component(part: &NamePart) -> Component {
    match part {
        NamePart::Str(text) => Component::Str(text.clone()),
        NamePart::Num(digits) => Component::Num(Nat(digits.as_str().into())),
    }
}

impl FromStr for Name {
    type Err = Error;

    fn from_str(text: &str) -> Result<Self, Error> {
        let parts = consumer::parse_name(text)
            .map_err(|e| Error::new(ErrorKind::InvalidName, format!("{e} in {text:?}")))?;
        Self::from_parts(&parts)
    }
}

impl fmt::Display for Name {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&consumer::spell(&self.parts()))
    }
}

impl fmt::Debug for Name {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "Name({self})")
    }
}

impl PartialEq for Name {
    fn eq(&self, other: &Self) -> bool {
        self.components == other.components
    }
}

impl Eq for Name {}

impl hash::Hash for Name {
    fn hash<H: hash::Hasher>(&self, state: &mut H) {
        self.components.hash(state)
    }
}

impl Ord for Name {
    fn cmp(&self, other: &Self) -> Ordering {
        self.components.cmp(&other.components)
    }
}

impl PartialOrd for Name {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}
