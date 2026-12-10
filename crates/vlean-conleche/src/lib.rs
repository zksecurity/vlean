//! Rust mirrors of the con-leche pure functions that the Lean nested rule mentions.
//!
//! The Lean rule (`fv/Spec/Rules/Families/NestedPublicRelaxedCertificate.lean` and its imports)
//! states its premises with con-leche functions. Each function here computes exactly what its
//! con-leche counterpart computes, failure cases and case order included, and names the con-leche
//! file and definition it mirrors in the comment above it. Paths in those comments are relative to
//! con-leche's `ConLeche/` directory, at the revision pinned in `fv/lake-manifest.json`.
//!
//! Representation, fixed by the nested design: a constant name is its slot, a level parameter
//! name is its position, and con-leche's `Nat` is `u64` (values never come near `2^64`; an
//! overflow panics under the test profile). A `Default` impl gives the value of con-leche's
//! `Inhabited` instance, which `getD … default` reads off the end of a list.

pub mod classes;
pub mod env;
pub mod expr;
pub mod generator;
pub mod install;
pub mod iota;
pub mod level;
pub mod positivity;

/// A con-leche `Name`: a constant's slot or a level parameter's position.
pub type Name = u64;

/// A con-leche `Nat`.
pub type Nat = u64;

/// con-leche's `Name.anonymous`, the default name. The encoding sends every constant and level
/// parameter to a `num` name, so no slot or position is anonymous; this value is reserved for it.
pub const ANONYMOUS: Name = u64::MAX;

/// `Kernel/Error.lean` `CheckError`. A message that interpolates a name shows the slot.
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum CheckError {
    NotImplemented(String),
    Invalid(String),
    Internal(String),
}
