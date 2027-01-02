//! Content addresses of Lean declarations.
//!
//! An [`Address`] identifies one named declaration of Lean: its name, its statement and,
//! for a definition, its value, together with everything those refer to. Two exports that
//! contain the same declaration give it the same address, whatever else they contain, and
//! the address is the one that [VLean](https://github.com/zksecurity/vlean) proofs
//! certify. Use it as a key for an index of declarations.
//!
//! The input is a file written by
//! [lean4export](https://github.com/leanprover/lean4export) (format 3.1.0). Nothing else
//! is needed: no Lean installation, no proof system.
//!
//! ```
//! use vlean_address::{Export, Name};
//!
//! # fn main() -> Result<(), Box<dyn std::error::Error>> {
//! # let file = std::io::Cursor::new(include_str!("../examples/PhaseA.ndjson"));
//! // let file = std::io::BufReader::new(std::fs::File::open("PhaseA.ndjson")?);
//! let export = Export::read(file)?;
//! let mut resolver = export.resolver();
//!
//! let theorem: Name = "useAxiom".parse()?;
//! let address = resolver.address(&theorem)?;
//! assert_eq!(
//!     address.to_string(),
//!     "2a3d5bec1dde274222c5018607d2fb025e3d44ca2b9a623b4b91f0dc576d0fe3",
//! );
//! # Ok(())
//! # }
//! ```
//!
//! # What an address covers
//!
//! The address of a declaration commits to its name and to its statement: the type, and
//! the value of a definition or an opaque constant. It commits to the address of every
//! declaration the statement mentions, so changing a dependency changes the address.
//!
//! It does not cover the proof of a theorem. Two proofs of one statement, even from
//! different axioms, give the theorem one address. An address therefore says *which
//! declaration* is meant and nothing about whether it was checked: computing one neither
//! type-checks the declaration nor shows that a proof exists. Proofs, and the axioms they
//! rest on, are what VLean certifies about an address.
//!
//! The resolver hashes the [scope](ADDRESS_SCOPE), [scheme version](ADDRESS_VERSION)
//! and [Lean release](LEAN_VERSION) into every declaration address. Parsing the
//! 64 hex digits checks only the encoding. Use [`Address::from_preimage`] to check
//! the domain and recompute an address from the outer hash inputs.
//!
//! This crate reads exports that declare Lean 4.36.0 and its [pinned Git revision](LEAN_GITHASH).
//! The export header cannot establish which Lean executable wrote the file.
//!
//! # Looking closer
//!
//! [`Resolver::resolve`] returns the address with the rest of what was hashed: the
//! [`Kind`] of the declaration, its [`InfoDigest`], and the inputs of both hashes as
//! [`Preimage`] values. [`Export::declarations`] lists what an export declares without
//! computing any address.
//!
//! ```
//! use vlean_address::{Export, Kind};
//!
//! # fn main() -> Result<(), Box<dyn std::error::Error>> {
//! # let file = std::io::Cursor::new(include_str!("../examples/PhaseA.ndjson"));
//! let export = Export::read(file)?;
//! let mut resolver = export.resolver();
//! for declaration in export.declarations() {
//!     let resolved = resolver.resolve(declaration.name())?;
//!     assert_eq!(resolved.kind(), declaration.kind());
//!     assert_eq!(resolved.address().digest(), resolved.address_preimage().digest());
//!     println!("{} {}", resolved.address(), declaration.name());
//! }
//! let kinds: Vec<Kind> = export.declarations().map(|d| d.kind()).collect();
//! assert_eq!(kinds.iter().filter(|kind| **kind == Kind::Theorem).count(), 2);
//! # Ok(())
//! # }
//! ```
//!
//! # Resource use
//!
//! An [`Export`] holds the whole file in memory. Work happens in two places:
//!
//! * [`Export::read`] validates every row and hashes every name, one component at a time.
//!   It hashes no term and computes no address.
//! * A query then hashes the statement of the requested declaration and of what it
//!   depends on, skipping theorem proofs. A [`Resolver`] keeps these results for its
//!   later queries.
//!
//! All walks are iterative, so deeply nested terms and long dependency chains do not
//! overflow the stack.
//!
//! The reader places no limit on the length of a line, and converting a decimal numeral
//! to its hashed form takes time quadratic in its length. Put your own limits on input
//! size and running time before reading exports you do not trust.
#![forbid(unsafe_code)]
#![warn(missing_docs)]

mod digest;
mod error;
mod name;

pub use digest::{Address, Digest, InfoDigest};
pub use error::{Error, ErrorKind};
pub use name::{Component, Name, Nat};
pub use vlean_hash::{ADDRESS_SCOPE, ADDRESS_VERSION, LEAN_GITHASH, LEAN_VERSION};

use std::io::BufRead;
use vlean_export::consumer;

/// A validated lean4export file, held in memory.
///
/// An export is immutable and is `Send + Sync`. Share one between threads and give each
/// thread its own [`Resolver`].
pub struct Export {
    inner: consumer::Export,
}

impl Export {
    /// Reads and validates a whole export.
    ///
    /// Every row is checked before this returns: its syntax, the references between
    /// rows, duplicates and the placement of metadata. The export must be in lean4export
    /// format 3.1.0 and its header must declare the Lean release that this crate
    /// addresses; see [`lean_version`](Self::lean_version). Names are hashed as they are
    /// read. Terms and addresses are left to the [`Resolver`].
    ///
    /// A theorem may omit its `value`. Such a statement-only export gives the same
    /// addresses as the full one. The checks are otherwise stricter than Lean in places:
    /// a `let` with `nondep = true`, for example, is rejected.
    ///
    /// # Errors
    ///
    /// [`ErrorKind::Io`] when the reader fails, [`ErrorKind::Syntax`] for a row that is
    /// not an export record, [`ErrorKind::UnsupportedFormat`] and
    /// [`ErrorKind::UnsupportedLean`] for an export of another format or Lean release,
    /// and [`ErrorKind::InvalidExport`] for rows that do not fit together. Errors in a
    /// row carry its [`line`](Error::line).
    ///
    /// ```
    /// use vlean_address::{ErrorKind, Export};
    ///
    /// let error = Export::read("{\"meta\":".as_bytes()).err().unwrap();
    /// assert_eq!((error.kind(), error.line()), (ErrorKind::Syntax, Some(1)));
    /// ```
    pub fn read(reader: impl BufRead) -> Result<Self, Error> {
        Ok(Self {
            inner: consumer::Export::read(reader)?,
        })
    }

    /// The Lean release that the export declares in its header, such as `4.36.0`.
    ///
    /// The reader requires [`LEAN_VERSION`] and [`LEAN_GITHASH`] in every export.
    /// This checks the exporter's declaration. It cannot establish which Lean
    /// executable produced the file.
    pub fn lean_version(&self) -> &'static str {
        self.inner.lean_version()
    }

    /// The declarations of the export, in the order of the file.
    ///
    /// An inductive type is exported as one block with its constructors and recursors.
    /// The members of a block come in a fixed order: the types, then the constructors of
    /// each type, then the recursors. Unsafe and partial declarations are listed too,
    /// although they have no address.
    pub fn declarations(&self) -> impl Iterator<Item = Declaration> + '_ {
        let export = &self.inner;
        export
            .declared()
            .map(move |id| Declaration::new(export, id))
    }

    /// The declaration with this name, if the export has one.
    pub fn get(&self, name: &Name) -> Option<Declaration> {
        let id = self.inner.lookup(&field(name.digest()))?;
        Some(Declaration::new(&self.inner, id))
    }

    /// A resolver over this export, with empty caches.
    pub fn resolver(&self) -> Resolver<'_> {
        Resolver {
            inner: consumer::Resolver::new(&self.inner),
        }
    }
}

impl std::fmt::Debug for Export {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("Export")
            .field("lean_version", &self.lean_version())
            .field("declarations", &self.inner.declared().count())
            .finish()
    }
}

fn field(digest: Digest) -> vlean_hash::Digest {
    // The limbs of a `Digest` are below the modulus.
    vlean_hash::from_u32s(digest.to_words())
}

/// What a name declares.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
#[non_exhaustive]
pub enum Kind {
    /// An axiom.
    Axiom,
    /// A definition. Its value is part of its address and of its info.
    Definition,
    /// A theorem. Its proof is part of neither.
    Theorem,
    /// An opaque constant. Its value is part of its address and hidden from its info.
    Opaque,
    /// An inductive type.
    Inductive,
    /// A constructor of an inductive type.
    Constructor,
    /// A recursor of an inductive type.
    Recursor,
    /// One of the four quotient primitives `Quot`, `Quot.mk`, `Quot.lift` and `Quot.ind`.
    Quotient,
}

impl From<consumer::Kind> for Kind {
    fn from(kind: consumer::Kind) -> Self {
        match kind {
            consumer::Kind::Axiom => Self::Axiom,
            consumer::Kind::Definition => Self::Definition,
            consumer::Kind::Theorem => Self::Theorem,
            consumer::Kind::Opaque => Self::Opaque,
            consumer::Kind::Inductive => Self::Inductive,
            consumer::Kind::Constructor => Self::Constructor,
            consumer::Kind::Recursor => Self::Recursor,
            consumer::Kind::Quotient => Self::Quotient,
        }
    }
}

/// The place of an inductive type, a constructor or a recursor in its block.
///
/// Mutually inductive types are exported, and hashed, as one block. All positions count
/// from zero.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum MemberPosition {
    /// The type at this position among the types of the block.
    Inductive(u64),
    /// The constructor of the type at the first position, at the second position among
    /// that type's constructors.
    Constructor(u64, u64),
    /// The recursor at this position. The recursor of each type has the position of its
    /// type; the auxiliary recursors of a nested inductive follow.
    Recursor(u64),
}

/// One declaration of an [`Export`]: its name and what the name declares.
///
/// Listing declarations computes no address. Pass the name to a [`Resolver`] for that.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Declaration {
    name: Name,
    kind: Kind,
    member: Option<MemberPosition>,
}

impl Declaration {
    fn new(export: &consumer::Export, id: consumer::NameId) -> Self {
        let digest = export.name(id).expect("a declared name has a row");
        let member = export.member(id).map(|member| match member.role {
            vlean_hash::role::INDUCTIVE => MemberPosition::Inductive(member.i),
            vlean_hash::role::CONSTRUCTOR => MemberPosition::Constructor(member.i, member.j),
            _ => MemberPosition::Recursor(member.i),
        });
        Self {
            name: Name::known(&export.parts(id), digest),
            kind: export.kind(id).expect("a declared name has a kind").into(),
            member,
        }
    }

    /// The name of the declaration.
    pub fn name(&self) -> &Name {
        &self.name
    }

    /// What the name declares.
    pub fn kind(&self) -> Kind {
        self.kind
    }

    /// The position in its block, for an inductive type, a constructor or a recursor.
    pub fn member(&self) -> Option<MemberPosition> {
        self.member
    }
}

/// Computes addresses from one [`Export`].
///
/// A resolver caches the addresses and term hashes it has computed, so later queries
/// that share dependencies are faster. A failed query leaves nothing behind: asking again
/// gives the same error, and other declarations stay available. Dropping the resolver
/// frees the caches.
pub struct Resolver<'a> {
    inner: consumer::Resolver<'a>,
}

impl Resolver<'_> {
    /// The address of the declaration with this name.
    ///
    /// This is [`resolve`](Self::resolve) followed by
    /// [`ResolvedDeclaration::address`]. The two succeed or fail together.
    pub fn address(&mut self, name: &Name) -> Result<Address, Error> {
        self.resolve(name).map(|declaration| declaration.address())
    }

    /// The address of the declaration with this name, with its info digest and the
    /// inputs of both hashes.
    ///
    /// The query hashes the statement of the declaration and of everything the statement
    /// depends on. It never follows the proof of a theorem, so the result is the same
    /// whether proofs are present, omitted or refer to declarations the export lacks.
    ///
    /// # Errors
    ///
    /// * [`ErrorKind::UnknownName`]: the export has no such declaration.
    /// * [`ErrorKind::MissingStatementDependency`]: the statement, or the statement of
    ///   something it depends on, mentions a declaration that the export lacks.
    ///   [`Error::name`] is the missing name.
    /// * [`ErrorKind::Unaddressable`]: the declaration or one of its dependencies is
    ///   unsafe or partial.
    /// * [`ErrorKind::Cycle`]: a statement depends on itself.
    /// * [`ErrorKind::QuotientPinMismatch`]: the query reached a quotient primitive and
    ///   the export's `Eq` or the primitive's type is not that of the pinned release.
    /// * [`ErrorKind::InvalidExport`], [`ErrorKind::OutOfRange`]: a statement passed
    ///   the checks of [`Export::read`] and still cannot be hashed, for example because
    ///   it uses a universe parameter that its declaration does not bind.
    ///
    /// ```
    /// use vlean_address::{ErrorKind, Export, Kind, Name};
    ///
    /// # fn main() -> Result<(), Box<dyn std::error::Error>> {
    /// # let file = std::io::Cursor::new(include_str!("../examples/PhaseA.ndjson"));
    /// let export = Export::read(file)?;
    /// let mut resolver = export.resolver();
    ///
    /// let name: Name = "polyId".parse()?;
    /// let declaration = resolver.resolve(&name)?;
    /// assert_eq!(declaration.kind(), Kind::Definition);
    /// // The address hashes the name, the type and the value; the info omits the name.
    /// assert_eq!(declaration.address_preimage().payload().len(), 3);
    /// assert_eq!(declaration.info_preimage().payload().len(), 2);
    /// assert_eq!(declaration.address_preimage().payload()[0], name.digest());
    ///
    /// let absent: Name = "noSuchDeclaration".parse()?;
    /// let error = resolver.resolve(&absent).unwrap_err();
    /// assert_eq!(error.kind(), ErrorKind::UnknownName);
    /// # Ok(())
    /// # }
    /// ```
    pub fn resolve(&mut self, name: &Name) -> Result<ResolvedDeclaration, Error> {
        let export = self.inner.export();
        let id = export
            .lookup(&field(name.digest()))
            .ok_or_else(|| Error::unknown(name))?;
        let [address, info] = self.inner.preimages(id)?;
        Ok(ResolvedDeclaration {
            kind: export.kind(id).expect("a declared name has a kind").into(),
            address: Preimage::new(address),
            info: Preimage::new(info),
        })
    }
}

impl std::fmt::Debug for Resolver<'_> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("Resolver").finish_non_exhaustive()
    }
}

/// The result of [`Resolver::resolve`]: what was hashed for one declaration.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ResolvedDeclaration {
    kind: Kind,
    address: Preimage,
    info: Preimage,
}

impl ResolvedDeclaration {
    /// What the name declares.
    pub fn kind(&self) -> Kind {
        self.kind
    }

    /// The address of the declaration.
    pub fn address(&self) -> Address {
        Address::new(self.address.digest)
    }

    /// The digest of what dependent declarations can use from this one.
    pub fn info_digest(&self) -> InfoDigest {
        InfoDigest::new(self.info.digest)
    }

    /// The inputs of the hash that gives the address.
    ///
    /// Its fields start with the four words that encode the scope `vleanaddr`, the
    /// version of the address scheme and the Lean release. For a member of an inductive
    /// block the payload is the digest of the whole block. To recompute the address
    /// from these inputs, use [`Address::from_preimage`].
    pub fn address_preimage(&self) -> &Preimage {
        &self.address
    }

    /// The inputs of the hash that gives the info digest.
    pub fn info_preimage(&self) -> &Preimage {
        &self.info
    }
}

/// The inputs of one hash, as VLean's object hash takes them: a tag, a few small
/// fields and a list of digests.
///
/// The tag and the fields form the header of the hash, and the payload digests are
/// absorbed after it. Hashing them again gives [`digest`](Self::digest). The encoding is
/// specified in VLean's `docs/hashing.md`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Preimage {
    tag: u32,
    fields: Vec<u64>,
    payload: Vec<Digest>,
    digest: Digest,
}

impl Preimage {
    fn new(preimage: consumer::Preimage) -> Self {
        Self {
            digest: Digest::from_field(preimage.digest()),
            tag: preimage.tag,
            fields: preimage.fields,
            payload: preimage
                .payload
                .into_iter()
                .map(Digest::from_field)
                .collect(),
        }
    }

    /// The tag that tells the kinds of hashed objects apart.
    pub fn tag(&self) -> u32 {
        self.tag
    }

    /// The small fields that follow the tag in the header.
    pub fn fields(&self) -> &[u64] {
        &self.fields
    }

    /// The digests hashed after the header, in order.
    pub fn payload(&self) -> &[Digest] {
        &self.payload
    }

    /// The hash of these inputs.
    pub fn digest(&self) -> Digest {
        self.digest
    }
}

/// The README example compiles.
#[cfg(doctest)]
#[doc = include_str!("../README.md")]
struct Readme;

const _: () = {
    const fn shared<T: Send + Sync>() {}
    const fn sendable<T: Send>() {}
    shared::<Export>();
    shared::<Error>();
    sendable::<Resolver<'_>>();
};
