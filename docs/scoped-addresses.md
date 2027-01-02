# Versioned VLean declaration addresses

A declaration address is a digest written as 64 lowercase hex digits. For
example, `useAxiom` in [PhaseA.ndjson](../tests/lean/PhaseA.ndjson) has this
address.

```text
2a3d5bec1dde274222c5018607d2fb025e3d44ca2b9a623b4b91f0dc576d0fe3
```

Store and compare the digest directly. The [library](../crates/vlean-address/)
and circuit hash the same domain into each declaration address. It is fixed
across projects and requires no configuration.

## Version policy

| Hash input | Meaning | When it changes |
|---|---|---|
| `vleanaddr` | Domain for named VLean declarations | Fixed for this family of identifiers |
| `1` | Declaration address scheme | A rule change can alter the address of the same declaration under the same Lean release |
| `4.36.0` | Pinned Lean release | A different release always gets a different address space |

The scheme covers transitive inputs including name and term encoding,
block rules, the permutation and primitive pins. An info change that
affects a bound block changes addresses. A proof backend change, a new
verification key or a Cargo release can keep the address scheme unchanged.
VLean's overall hash version 7 fixes all four domain words below. Changing
any of them, including the Lean release, requires a new overall hash version.
Changes to other object hashes can bump that version alone. The wire version
describes the record format and stays at 1.

For each release the scheme pins exactly one Lean Git revision. For
`4.36.0` it is `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`. Intake
requires both `meta.lean.version` and `meta.lean.githash` to match, even for
a statement-only export. Missing metadata, release candidates and nightly
builds are rejected. Changing the pin for an existing release requires
a new address scheme. The header records the declared release. It cannot
establish which executable produced the export.

## What gets hashed

The [object header](hashing.md#3-tags) has room for the original kind tag,
three big-endian ASCII triples for `vleanaddr`, one packed word and up to
three declaration fields. The packed word is the four bytes
`[address version, major, minor, patch]` in big-endian order. For this
release the bytes are `[1, 4, 36, 0]`, giving `0x01042400`. The current
layout reserves 6 bits for the scheme and 8 bits per release component
under the native small-field limit. A release outside this range needs
a new encoding. Never truncate a version to make it fit.

```text
                   "vle"    "ana"    "ddr"    version    parameters
theorem header = [50, 7760997, 6385249, 6579314, 17048576, u,    0, 0]
member header  = [54, 7760997, 6385249, 6579314, 17048576, role, i, j]
```

K uses constants for the four new fields. No extra permutation, public input
or digest word is needed. The serialized address preimage omits trailing
padding. A simple declaration or quotient has five fields, and a member
has seven. The verifier checks the prefix and exact field count before
interpreting the remaining parameters.

Only declaration address tags 48–51, 54 and 56 take this prefix. Ordinary
references carry the resulting eight words. Local member references stay
relative to their block. In the example, `baseP : Prop` has a new address
and unchanged info. The type of `useAxiom : baseP` contains that new
address, so both its address and its info change. Replacing only the
theorem proof leaves both unchanged.

## What one opening checks

A verifier checks the four domain words in the opened declaration and
recomputes its address. In the example, opening `useAxiom` alone lets the
verifier check its domain. Its type digest commits to the address of `baseP`,
which has its own domain in its own header. The top-level opening leaves that
dependency opaque. Checking the dependency separately requires its own opening
or a proof that covers it.

The standalone [`Address::from_preimage`](content-addressing-api.md#checking-an-address-from-an-opening)
checks and hashes the address half of an opening. Compare the result with
the expected digest.

Parsing a digest checks its spelling and field bounds only. Compare against
an independently computed address from a trusted export or check a verified
opening. If you need to report the scheme or release from an index, store
that metadata separately.

## Compatibility

Readers check the pair of file versions on line one.

| Wire version | Hash version | Handling |
|---|---|---|
| 1 | 7 | Current format. Addresses are bare digests. |
| 1 | 6 | Archived format. Recompute addresses and proofs. |
| 2 | 7 | Earlier draft with prefixed address text. Re-encode the records. |

An individual hash version 6 address still parses as hex. It will fail to
match a current opening. A stale allowlist entry can go unused or leave an
axiom outside the allowlist. Re-index from the original exports, rebuild
initial lists and bases, regenerate and sort axiom sets, and replace allowlists
from reviewed declarations. Re-prove with matching K, Link and Join keys in
fresh work directories.
Keep old proofs with their old verifier. Use commit `0a94f8e85` for the
archived Mathlib and Riemann examples.

For files from the earlier **hash version 7 draft** only, check the exact
prefix `vleanaddr:v1:lean-4.36.0:` on each leaf address, opening address and axiom-set entry.
Remove it from those fields and set the file's wire version to 1. Leave
preimages, roots, proof bytes and hash version unchanged. Verify the
converted file against the expected addresses. The reader rejects prefixed
addresses.
