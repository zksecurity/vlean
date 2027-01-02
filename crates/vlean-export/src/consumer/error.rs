//! Typed failures of intake and statement resolution.
use std::fmt;
use vlean_hash::{HashError, NamePart};

/// What went wrong, independent of the diagnostic text.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum ErrorKind {
    /// The reader failed.
    Io,
    /// A row is not a well-formed export record.
    Syntax,
    /// The stream is not lean4export format 3.1.0.
    Format,
    /// The export comes from another Lean release than the pinned one.
    Lean,
    /// The rows are well formed but do not describe a valid export.
    Invalid,
    /// A statement refers to a declaration that the export does not contain.
    Missing,
    /// The declaration is unsafe or partial, so it has no address.
    Unaddressable,
    /// A statement depends on itself.
    Cycle,
    /// A quotient declaration or `Eq` differs from the pinned Lean release.
    QuotientPin,
    /// A count or index does not fit a hash field.
    OutOfRange,
}

#[derive(Debug)]
pub struct Error {
    kind: ErrorKind,
    message: String,
    line: Option<usize>,
    column: Option<usize>,
    resolving: bool,
    name: Option<Vec<NamePart>>,
    io: Option<std::io::Error>,
}

impl Error {
    pub(super) fn new(kind: ErrorKind, message: impl Into<String>) -> Self {
        Self {
            kind,
            message: message.into(),
            line: None,
            column: None,
            resolving: false,
            name: None,
            io: None,
        }
    }
    pub(super) fn invalid(message: impl Into<String>) -> Self {
        Self::new(ErrorKind::Invalid, message)
    }
    pub(super) fn io(error: std::io::Error) -> Self {
        let mut e = Self::new(ErrorKind::Io, error.to_string());
        e.io = Some(error);
        e
    }
    /// Place an intake error on its input line, unless it already has a position.
    pub(super) fn on_line(mut self, line: usize) -> Self {
        self.line.get_or_insert(line);
        self
    }
    pub(super) fn at_column(mut self, column: usize) -> Self {
        self.column = Some(column);
        self
    }
    /// Place a resolution error on the declaration it was found in, unless a dependency
    /// already claimed it.
    pub(super) fn in_declaration(mut self, line: usize) -> Self {
        if self.line.is_none() {
            self.line = Some(line);
            self.resolving = true;
        }
        self
    }
    pub(super) fn about(mut self, name: Vec<NamePart>) -> Self {
        self.name.get_or_insert(name);
        self
    }

    pub fn kind(&self) -> ErrorKind {
        self.kind
    }
    /// The cause, without its position.
    pub fn message(&self) -> &str {
        &self.message
    }
    /// One-based input line: of the row for an intake error, of the declaration otherwise.
    pub fn line(&self) -> Option<usize> {
        self.line
    }
    /// One-based column in the row of a JSON error.
    pub fn column(&self) -> Option<usize> {
        self.column
    }
    /// Whether `line` is the line of a declaration reached during resolution.
    pub fn in_resolution(&self) -> bool {
        self.resolving
    }
    /// The declaration the error is about, outermost component first.
    pub fn name(&self) -> Option<&[NamePart]> {
        self.name.as_deref()
    }
    pub fn io_error(&self) -> Option<&std::io::Error> {
        self.io.as_ref()
    }
    pub fn into_io_error(self) -> Option<std::io::Error> {
        self.io
    }
}

impl fmt::Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match (self.line, self.resolving) {
            (Some(line), true) => write!(f, "declaration on export line {line}: ")?,
            (Some(line), false) => write!(f, "line {line}: ")?,
            (None, _) => {}
        }
        f.write_str(&self.message)?;
        if let Some(column) = self.column {
            write!(f, " (column {column})")?;
        }
        Ok(())
    }
}

impl std::error::Error for Error {
    fn source(&self) -> Option<&(dyn std::error::Error + 'static)> {
        self.io.as_ref().map(|e| e as _)
    }
}

impl From<HashError> for Error {
    fn from(error: HashError) -> Self {
        let kind = match error {
            HashError::SmallFieldTooLarge(_) => ErrorKind::OutOfRange,
            _ => ErrorKind::Invalid,
        };
        Self::new(kind, error.to_string())
    }
}

pub(super) type Result<T> = std::result::Result<T, Error>;
