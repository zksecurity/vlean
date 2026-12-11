//! Rust mirrors of the con-leche pure functions that the Lean nested rule mentions.
//!
//! The Lean rule (`fv/Spec/Rules/Families/NestedPublicRelaxedCertificate.lean` and its imports)
//! states its premises with con-leche functions. Each function here computes exactly what its
//! con-leche counterpart computes, failure cases and case order included, and names the con-leche
//! file and definition it mirrors in the comment above it. Paths in those comments are relative to
//! con-leche's `ConLeche/` directory, at the revision pinned in `fv/lake-manifest.json`.
//!
//! Representation, fixed by the nested design: a constant name is its slot, a level parameter
//! name is its position, and con-leche's `Nat` and `Int` are `u64` and `i64`. Additions go
//! through `add` and `int_add`, which refuse (panic with `OUT_OF_RANGE`) in every build profile
//! rather than compute a result con-leche would not; subtraction is con-leche's truncated `Nat`
//! subtraction (`sub`, or `saturating_sub` directly); lengths and positions convert through
//! `len`, `pos` and `count`, except three direct `as usize` casts of a `Nat`, exact where `usize`
//! has 64 bits. At `check::check_relaxed`'s entry, `valid::validate` refuses `ANONYMOUS` as a slot
//! or level position of the witness, and `valid::validate_vlean` refuses vlean-side slots at or
//! above `MOTIVE` and arities above it. A `Default` impl gives the value of con-leche's
//! `Inhabited` instance, which `getD … default` reads off the end of a list.
//!
//! `check::check_relaxed` checks the nested arm; its caller's obligations are:
//! - `before`, `h.constants`, `h.groups` and `h.annotations` are trusted to be what the history
//!   computes (a wrong annotations map accepts annotation equalities the Lean rule rejects);
//! - `publication` is computed: `Ok(after)` is the arm's `after`, and a claimed `after` must be
//!   compared with it by the caller;
//! - `MOTIVE` (`u64::MAX - 1`) stands for `motiveName` and `ANONYMOUS` (`u64::MAX`) for
//!   `.anonymous`: no slot or arity may reach them, and `Level::Param(MOTIVE)` is the motive universe.

pub mod arm;
pub mod block;
pub mod cert;
pub mod check;
pub mod classes;
pub mod context;
pub mod env;
pub mod expr;
pub mod generator;
pub mod install;
pub mod iota;
pub mod judgment;
pub mod layout;
pub mod level;
pub mod positivity;
pub mod premise;
pub mod search;
pub mod sources;
pub mod valid;
pub mod vlean;

/// A con-leche `Name`: a constant's slot or a level parameter's position.
pub type Name = u64;

/// A con-leche `Nat`.
pub type Nat = u64;

/// con-leche's `Name.anonymous`, the default name. The encoding sends every constant and level
/// parameter to a `num` name, so no slot or position is anonymous; this value is reserved for it.
pub const ANONYMOUS: Name = u64::MAX;

/// The nested rule's `motiveName` (`.str .anonymous "motive"`), the large recursors' first
/// universe name. No slot or formal position may equal it either.
pub const MOTIVE: Name = u64::MAX - 1;

/// `Kernel/Error.lean` `CheckError`. A message that interpolates a name shows the slot.
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum CheckError {
    NotImplemented(String),
    Invalid(String),
    Internal(String),
}

/// The panic message of every arithmetic refusal: a value con-leche computes as an unbounded
/// `Nat` or `Int` does not fit the mirror's `u64`/`i64`, so the mirror refuses the input rather
/// than compute a different result.
pub const OUT_OF_RANGE: &str = "vlean-conleche: a Nat or Int value is out of the mirror's range";

/// Lean's `a + b` on `Nat`.
pub fn add(a: Nat, b: Nat) -> Nat {
    a.checked_add(b).expect(OUT_OF_RANGE)
}

/// Lean's truncated `a - b` on `Nat`.
pub fn sub(a: Nat, b: Nat) -> Nat {
    a.saturating_sub(b)
}

/// Lean's `a + b` on `Int`.
pub fn int_add(a: i64, b: i64) -> i64 {
    a.checked_add(b).expect(OUT_OF_RANGE)
}

/// A list length as a `Nat`.
pub fn len(n: usize) -> Nat {
    Nat::try_from(n).expect(OUT_OF_RANGE)
}

/// The list position `n`, or `None` when no list can be that long (Lean's `xs[n]?` is then
/// `none`).
pub fn pos(n: Nat) -> Option<usize> {
    usize::try_from(n).ok()
}

/// A count for `take`/`drop`: past `usize::MAX` it means the whole list, as in Lean.
pub fn count(n: Nat) -> usize {
    usize::try_from(n).unwrap_or(usize::MAX)
}

/// Lean's `xs[n]?`.
pub fn get<T>(xs: &[T], n: Nat) -> Option<&T> {
    pos(n).and_then(|i| xs.get(i))
}
