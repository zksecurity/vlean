# Versioned VLean declaration addresses

A complete address identifies the hashing scheme, the Lean release and the
declaration. For example, `useAxiom` in [PhaseA.ndjson](../tests/lean/PhaseA.ndjson)
has this address.

```text
vleanaddr:v1:lean-4.36.0:2a3d5bec1dde274222c5018607d2fb025e3d44ca2b9a623b4b91f0dc576d0fe3
```

Use the entire string as a persistent key. The scope `vleanaddr` means
**VLean declaration address**. Everyone uses the same scope across projects.
The [library](../crates/vlean-address/) and circuit fix these values. The
resolver needs no configuration.

## Version policy

| Part | Meaning | When it changes |
|---|---|---|
| `vleanaddr` | Domain for named VLean declarations | Fixed for this family of identifiers |
| `v1` | Declaration address scheme | A rule change can alter the address of the same declaration under the same Lean release |
| `lean-4.36.0` | Pinned Lean release | A different release always gets a different address space |
| Last 64 digits | Eight canonical digest words | The declaration or content it depends on changes |

The scheme covers transitive inputs including name and term encoding,
block rules, the permutation and primitive pins. An info change that
affects a bound block changes addresses. A proof backend change, a new
verification key or a Cargo release can keep the address scheme unchanged.
VLean's overall hash version is 7. The publication, claim and list format
is version 2. Neither number is the declaration address version.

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

## Moving from hash version 6

1. Re-index from the original exports. The digest alone cannot be upgraded.
   A string parser checks representation. Recompute the declaration from a
   trusted export or check an authenticated opening to validate the binding.
2. Replace axiom allowlists from reviewed declarations. Rebuild initial lists
   and bases, re-sort axiom sets by digest words and use fresh work directories.
3. Re-prove publications with the matching K, Link and Join keys. A proof tree
   uses a single toolchain and key set. Preserve old proofs with their old
   verifier. The shipped Mathlib and Riemann examples use commit `0a94f8e85`.
