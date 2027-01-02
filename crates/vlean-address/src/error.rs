use crate::Name;
use std::fmt;
use vlean_export::consumer;

/// The reason an operation failed. Match on this instead of the message.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
#[non_exhaustive]
pub enum ErrorKind {
    /// The reader failed. [`Error::source`](std::error::Error::source) is the I/O error.
    Io,
    /// A row is not a well-formed export record.
    Syntax,
    /// The input is not a lean4export stream of the supported format.
    UnsupportedFormat,
    /// The export was made by another Lean release than the one this crate addresses,
    /// or an address names another release.
    UnsupportedLean,
    /// The rows are well formed but do not fit together: a dangling reference, a
    /// duplicate, misplaced metadata, or a statement that no Lean environment contains.
    InvalidExport,
    /// The text is not a name, or the name cannot be encoded.
    InvalidName,
    /// The text or words are not a digest.
    InvalidDigest,
    /// The text is not an address.
    InvalidAddress,
    /// The address belongs to another family of identifiers.
    UnsupportedScope,
    /// The address uses another version of the address scheme.
    UnsupportedAddressVersion,
    /// The export has no declaration with the requested name.
    UnknownName,
    /// The declaration is unsafe or partial. Such declarations have no address.
    Unaddressable,
    /// The statement of the declaration depends on a declaration that the export lacks.
    MissingStatementDependency,
    /// A quotient declaration was reached and the export's `Eq` or quotient signature
    /// differs from the pinned Lean release.
    QuotientPinMismatch,
    /// The statement of the declaration depends on itself.
    Cycle,
    /// A count or index is too large for the hash encoding.
    OutOfRange,
}

/// An error from reading an export, resolving a declaration or parsing a value.
#[derive(Debug)]
pub struct Error(Box<Details>);

#[derive(Debug)]
struct Details {
    kind: ErrorKind,
    message: String,
    line: Option<u64>,
    column: Option<u64>,
    name: Option<Name>,
    source: Option<std::io::Error>,
}

impl Error {
    pub(crate) fn new(kind: ErrorKind, message: impl Into<String>) -> Self {
        Self(Box::new(Details {
            kind,
            message: message.into(),
            line: None,
            column: None,
            name: None,
            source: None,
        }))
    }

    pub(crate) fn unknown(name: &Name) -> Self {
        let mut error = Self::new(
            ErrorKind::UnknownName,
            format!("the export has no declaration named {name}"),
        );
        error.0.name = Some(name.clone());
        error
    }

    /// Why the operation failed.
    pub fn kind(&self) -> ErrorKind {
        self.0.kind
    }

    /// The one-based line of the export that the error is on, when it has one. For an
    /// error from a query this is the line of the declaration that could not be resolved,
    /// which can be a dependency of the requested one.
    pub fn line(&self) -> Option<u64> {
        self.0.line
    }

    /// The one-based column of a JSON error in its line.
    pub fn column(&self) -> Option<u64> {
        self.0.column
    }

    /// The declaration that the error is about: the unknown name, the missing dependency,
    /// the unaddressable declaration, or the declaration whose statement is invalid.
    pub fn name(&self) -> Option<&Name> {
        self.0.name.as_ref()
    }
}

impl fmt::Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.0.message)
    }
}

impl std::error::Error for Error {
    fn source(&self) -> Option<&(dyn std::error::Error + 'static)> {
        self.0.source.as_ref().map(|e| e as _)
    }
}

impl From<consumer::Error> for Error {
    fn from(error: consumer::Error) -> Self {
        use consumer::ErrorKind as K;
        let kind = match error.kind() {
            K::Io => ErrorKind::Io,
            K::Syntax => ErrorKind::Syntax,
            K::Format => ErrorKind::UnsupportedFormat,
            K::Lean => ErrorKind::UnsupportedLean,
            K::Invalid => ErrorKind::InvalidExport,
            K::Missing => ErrorKind::MissingStatementDependency,
            K::Unaddressable => ErrorKind::Unaddressable,
            K::Cycle => ErrorKind::Cycle,
            K::QuotientPin => ErrorKind::QuotientPinMismatch,
            K::OutOfRange => ErrorKind::OutOfRange,
        };
        let name = error.name().and_then(|parts| Name::from_parts(parts).ok());
        let mut message = error.to_string();
        if let Some(name) = &name {
            message = match kind {
                ErrorKind::MissingStatementDependency => {
                    format!("the statement depends on {name}, which the export does not contain")
                }
                ErrorKind::Cycle => format!("the statement of {name} depends on itself"),
                _ => format!("{message} ({name})"),
            };
        }
        Self(Box::new(Details {
            kind,
            message,
            line: error.line().map(|line| line as u64),
            column: error.column().map(|column| column as u64),
            name,
            source: error.into_io_error(),
        }))
    }
}
