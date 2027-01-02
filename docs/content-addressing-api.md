# A standalone Rust API for Lean declaration addresses

[`vlean-address`](../crates/vlean-address/) computes VLean declaration addresses
from an existing Lean export. The crate runs without a Lean installation,
proof system or GPU runtime.

The resolver binds the [scope, scheme version and Lean release](scoped-addresses.md)
to every address. Callers can compare addresses across projects without agreeing
on a local namespace.

| Goal | Call | Returns |
|---|---|---|
| Get a key for a declaration index | `resolver.address(&name)?` | `Address` |
| Inspect what was hashed | `resolver.resolve(&name)?` | `ResolvedDeclaration` with kind, address, info digest and both outer hash inputs |

Both calls answer the same question at different levels of detail. An address
identifies the named declaration. The info digest commits to what a dependent
declaration can use. For example, an opaque value contributes to its address
but is hidden from its info.

Two proofs of the same named theorem can use different axioms and still give
identical results from both calls. **Proof dependencies, axiom sets and
accumulator cores stay in VLean.** Computing an address neither type-checks
the declaration nor establishes that a proof exists.

## Using the crate

From a Rust project alongside a checkout of this repository, add the crate
by path.

```sh
cargo add --path ../vlean/crates/vlean-address
```

Read the file once and reuse a resolver across queries.

```rust
use std::{fs::File, io::BufReader};
use vlean_address::{Export, Name};

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let export = Export::read(BufReader::new(File::open("PhaseA.ndjson")?))?;
    let mut resolver = export.resolver();

    let theorem: Name = "useAxiom".parse()?;
    println!("{}", resolver.address(&theorem)?);

    let definition: Name = "polyId".parse()?;
    let decl = resolver.resolve(&definition)?;
    println!("{:?} {} {}", decl.kind(), decl.address(), decl.info_digest());
    Ok(())
}
```

With [PhaseA.ndjson](../tests/lean/PhaseA.ndjson), the first line is
`2a3d5bec1dde274222c5018607d2fb025e3d44ca2b9a623b4b91f0dc576d0fe3`.
Use those 64 hex digits as a persistent key. If you also need the info
digest or hash inputs, call `resolve` once and read the address from its result.

## Public contract

Both queries return owned values. You can keep a result while resolving the
next name or after dropping the export. `address` is a projection of `resolve`.
The two methods succeed or fail together, including for block members. An
address cached while processing a block can exist before a member's ordinary
info has been computed. The convenience method still validates that info.

**Inspect without resolving.** `declarations()` enumerates declarations in
export order. Within a block it uses canonical order by role and indices,
including auxiliary recursors. `get` checks presence. Unsafe and partial declarations can
be present and yield `Unaddressable` on resolution. `Kind` covers axiom,
definition, theorem, opaque, inductive, constructor, recursor and quotient.
`MemberPosition` has variants `Inductive(i)`, `Constructor(i, j)` and
`Recursor(i)`. Only block members have positions.

**Inspect the two outer preimages.** Each is a read-only record of the inputs
to one hash, with `tag() -> u32`, `fields() -> &[u64]`, `payload() -> &[Digest]`
and `digest() -> Digest`. Address fields include the four words for
`vleanaddr`, version 1 and Lean 4.36.0. Replaying the preimage gives the raw digest,
so `decl.address_preimage().digest() == decl.address().digest()`.
Info fields keep their own layout. A member's address
preimage contains the block digest. It does not expand the block or supply
a Merkle proof.

### Checking an address from an opening

The first entry of a VLean opening's `decl` pair is the address preimage.
Given the three parts of that entry and an independently chosen address,
you can check the outer hash without an export.

```rust
use vlean_address::{Address, Digest, Error};

fn matches_address(
    expected: Address,
    tag: u32,
    fields: &[u64],
    payload: &[Digest],
) -> Result<bool, Error> {
    Ok(Address::from_preimage(tag, fields, payload)? == expected)
}
```

The constructor checks the kind tag, domain, parameters and payload length
before hashing. Success establishes that the inputs have the expected shape.
Compare the returned digest with the intended address. The payload entries
remain opaque. Use VLean verification to check the info, membership path
and proof. The CLI's `hash --json` gives a summary. For the preimages use
`resolve` or read an opening from `vlean open`.

## What a successful query means

`Export::read` validates the entire lean4export 3.1.0 NDJSON input, including
the pinned Lean 4.36.0 release and revision, table references, duplicates
and metadata placement. The consumer also accepts
a statement-only extension in which a theorem omits `value`. A present null,
wrong type or dangling proof expression ID is an intake error, even in an
unrelated theorem. The producer still requires proofs. VLean's
[intake rules](hashing.md#4-levels-expressions-names) are conservative. For
example, they reject some metadata placements and `let` expressions with
`nondep = true` that Lean can accept.

After intake, queries visit only what the requested declaration commits to.
They follow definition and opaque values, and skip theorem proofs throughout
the dependency graph. Neither query reveals whether a proof was supplied.
The resolver uses [relative references inside blocks](hashing.md#52-inductive-blocks)
and [checks the quotient primitives](hashing.md#53-quotients).
A mismatch between the exported
`Eq` address and the [pinned address](../crates/vlean-hash/src/quotient.rs)
causes `QuotientPinMismatch` when a query reaches a quotient declaration.
It leaves unrelated declarations available.

For `useAxiom` in the example, the statement mentions `baseP` and the proof
mentions `baseProof`. Apply each change independently.

| Change to the export | `Export::read` | `address` and `resolve` for `useAxiom` |
|---|---|---|
| Omit the theorem's `value` | Succeeds | Unchanged |
| Remove only the declaration row for `baseProof` | Succeeds | Unchanged |
| Use expression 2 as the proof, with a universe unbound in this theorem | Succeeds | Unchanged |
| Remove only the declaration row for `baseP` | Succeeds | Both fail with `MissingStatementDependency` |
| Set the theorem's `value` to an undefined expression ID | Fails | No export to query |

## Names and digests

Use structural names for lookup. These three distinct names share the dotted
display hint `A.1`.

```rust
use vlean_address::{Component, Name};

fn names() -> Result<(), vlean_address::Error> {
    let numeric: Name = "A.1".parse()?;
    let text: Name = "A.«1»".parse()?;
    let single = Name::from_components([Component::Str("A.1".into())])?;
    assert_ne!(numeric, text);
    assert_ne!(text, single);
    assert_ne!(numeric, single);
    Ok(())
}
```

- `Name::from_components(impl IntoIterator<Item = Component>)` is lossless,
  including the anonymous name (zero components), empty strings and strings
  containing `»`. `Component` is `Str(String)` or `Num(Nat)`. `Nat` parses
  canonical unsigned decimal of arbitrary precision. It rejects signs and leading
  zeroes except the number zero. Construction checks encodability.
  `components()` exposes the parts and `digest()` is infallible. Equality and
  hashing follow the components. For instance, `A.18446744073709551617`
  must survive a round trip without passing through a machine integer.
- `FromStr` accepts the [CLI grammar](../DESIGN.md#hashing-and-comparison-with-a-challenge).
  It covers only a subset of structural names. Use `Display` for quoted
  diagnostics and `dotted()` for the lossy publication hint. Preserve original
  command-line input and handle unspellable names in the CLI adapter.
- `Address`, `InfoDigest` and `Digest` are distinct opaque values. All three
  implement `Copy`, `Eq`, `Hash`, `Ord`, `Debug`, `Display` and `FromStr`.
  `Digest` also represents name hashes and raw preimage data.
- All three implement `TryFrom<[u32; 8]>` and expose `to_words() -> [u32; 8]`.
  Their text form is exactly 64 lowercase hex digits, eight per limb, limb zero
  first. Parsing rejects prefixes and limbs at or above 2,013,265,921. Ordering
  compares canonical limbs. `address.digest()` and `info.digest()` return the
  underlying `Digest`. An info digest can be identical across Lean releases.
- `ADDRESS_SCOPE`, `ADDRESS_VERSION`, `LEAN_VERSION` and `LEAN_GITHASH` describe
  the resolver. A parsed `Address` could come from a different release, an older
  scheme or even an info digest. Compare it with the address computed from
  a trusted export or check an authenticated opening. Store the scheme and
  release separately if your index needs to report them without an opening.

## Errors and resource use

Use `Error::kind()` to match on the non-exhaustive [error kinds](../crates/vlean-address/src/error.rs).
Malformed address text or words give `InvalidAddress`. Malformed raw and info
digests give `InvalidDigest`. A malformed address preimage or wrong domain gives
`InvalidPreimage`. `UnsupportedLean` concerns the export header.
An unknown target differs from a missing declaration referenced by a known
target. Errors preserve underlying I/O errors, one-based source positions
when known and relevant structural names.

An immutable `Export` can be shared across threads. Each worker borrows its
own mutable resolver. It caches completed addresses, block digests and reusable
term hashes. Dropping it releases those caches. The export stays in memory.
The reader accepts unbounded lines, and decimal conversion can take quadratic
time. Applications accepting untrusted input should impose resource limits.

## How VLean uses the same resolver

Applications depend on `vlean-address`. Three packages ship together.

| Package | Responsibility |
|---|---|
| `vlean-hash` | [Hash encodings](hashing.md), primitive pins and toolchain constants |
| `vlean-export` | Validated export tables and the [statement resolver](../crates/vlean-export/src/consumer.rs) |
| `vlean-address` | Stable Rust API with its own public types |

The [verifier](../crates/vlean-verify/src/export.rs) uses the consumer module
directly. Its proof traversal needs the original expressions and proof
omission markers. It checks proof dependencies and computes axiom sets
and cores for `vlean hash`. A missing proof or missing proof-only declaration
yields JSON `null` for both axioms and core. A known empty set gives `[]` and
a core. An unbound universe in a visited proof still fails the CLI, even
though the library can resolve the statement.

The [importer](../crates/vlean-import/src/lib.rs) shares parsing, validation
and primitive hashing. It resolves declarations independently. This gives
the library a second implementation to compare against across all eight
declaration kinds.
