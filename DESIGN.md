# vlean: succinct proofs of Lean 4 kernel checking

This document is the single source of truth for the design of vlean and is written to be read
without access to the sessions that produced it. The normative hashing encoding is in
`docs/hashing.md` and the base rule catalog in `docs/rules.md`.

How to read it:

- Appendix A lists the decisions, who made each, and the alternatives that were not chosen. Do not
  reopen a row marked "User" without asking the user.
- Appendix C is a glossary. Several words ("level", "core", "leaf", "trace", "K") have a fixed
  meaning here.
- Appendix D lists the stack APIs and limits that were read from the pinned sources.
- Appendix E lists what is deliberately not specified yet. If something you need is neither in
  the text nor in Appendix E, treat it as a gap in this document and raise it. Do not guess.
- Numbers quoted from other projects were collected in a research pass and have not been
  re-measured here; they are marked "reported".

## 1. Summary

vlean produces a succinct proof that a set of Lean 4 declarations is accepted by the Lean kernel.

- The kernel is expressed as a purpose-built circuit: a set of AIRs connected by LogUp interaction
  buses, on the OpenVM `stark-backend` (SWIRL proof system). There is no zkVM and no guest program.
- The circuit does not re-run the kernel's algorithm. The prover supplies a typing derivation as
  structured witness tables (expressions, substitutions, reductions, equalities, typings), and the
  circuit checks each row against one inference rule. Premises are fetched from other rows through
  buses, and the bus-balancing argument ties the derivation together.
- Declarations are addressed by their Lean name and their content. Checked declarations are
  leaves of a Merkle tree of free shape. A proof has a before root and an after root and
  states "if every entry under the before root is valid, so is every entry under the after
  root" (section 7).
- Proofs compose by replacing a subtree: a proof from A to B can be applied inside any tree
  that has A as a subtree. A library proved by someone else is appended this way, without
  agreeing on where it sits. Building on an already proven library such as Mathlib costs the
  new library's own proofs and one join.

## 2. Goals and non-goals

Goals

1. A succinct proof that every declaration in a committed set is accepted by a faithful formulation
   of the Lean 4 kernel rules, including inductive types, recursors, quotients, and literal
   extensions.
2. Reuse without re-proving: extend, merge, and re-root proven sets at recursion cost only.
3. All checking logic in custom AIRs. OpenVM is used only for the proof system and for its
   recursive verifier circuit.
4. Parallel proving: the final environment is fixed up front, batches are proven independently and
   aggregated as a tree.
5. Per-declaration axiom sets, so a verifier learns exactly which axioms a theorem depends on.

Non-goals

- Zero knowledge. The backend has no hiding and none is wanted. Succinctness is the only goal.
- Anything above the kernel: elaboration, tactics, type-class resolution.
- `unsafe` and `partial` declarations. They are outside the logic. The importer drops them and no
  rule admits them (section 5.5).
- On-chain verification. The first verifier is native Rust; an EVM wrapper is a later option.
- Reproducing the C++ kernel's search strategy. Only its rules are reproduced (section 5.5).

## 3. Background

### 3.1 The stack at the pinned versions

Read from `openvm-org/stark-backend` at `a6b4761` (v2.1.0) and `openvm-org/openvm` at `df4e8c5`
(v2.1.0).

| Fact | Consequence for vlean |
|---|---|
| Proof system is SWIRL: multilinear, sumcheck-based, WHIR as PCS. The FRI code is gone. | No quotient polynomials, no extension-field trace columns. |
| Interactions are proven with a GKR fractional sumcheck over all AIRs at once and add no committed columns. | A rule with many premises pays per interaction, not per column. This is what makes derivation checking cheap. |
| Bus semantics: for each bus, the total multiplicity of every distinct message is zero in the field F. | Lookups and permutation checks are conventions on top; their soundness conditions are ours to meet (section 8.2). |
| Constraints see the current and next row only. Max degree is 3 in the app preset and 4 in the recursion presets, counting interaction message and count expressions. | Rules must be local to a row; everything else goes through buses. |
| A message has at most 127 fields. | Not binding: our widest messages carry a few digests. |
| No verifier challenges are available inside AIR constraints. | Anything randomised must be expressed as a bus. |
| Every interaction carries a constant `count_weight`. Per bus, the verifier checks that the sum over AIRs of (total `count_weight` on that bus) times height stays below p (BabyBear, about 2^31). Over all AIRs, it checks that interactions per row times height stays below `max_interaction_count`, which is p in the production presets. | Caps the size of one proof. This, not cell count, is the binding budget (section 8.12). |
| The recursive verifier enforces only the second bound on its child, and refuses at construction any child key with a height constraint that the bound does not imply. | Every `count_weight` in K must be 0 or 1 (sections 8.2 and 10). This is sufficient; the exact criterion is in section 10.3, item 5. |
| The leaf and internal aggregation presets assume at most 50 AIRs, 100 interactions and 1,000 constraints per AIR, 2,000 columns, and heights up to 2^21 (leaf) or 2^19 (internal). | The link and join circuits must fit these or carry their own soundness calculation (section 10). |
| One proof covers many AIRs with independent power-of-two heights. An AIR can be absent from a proof unless registered with `add_required_air`. | Rule AIRs that a batch does not use cost nothing. Obligations must never live only in an optional AIR (section 12). |
| App preset assumptions for 100-bit security: at most 100 AIRs, 30,000 columns, 2^24 rows per AIR, 2048 x 2^24 stacked cells. | The kernel inventory (224 AIRs, section 8.13) exceeds the AIR count assumption (section 11.10). The production parameter budget is open. |
| No zero knowledge anywhere in the backend. | Matches the non-goal. |
| `openvm-recursion-circuit` provides `VerifierSubCircuit`, a set of 39 AIRs that verifies stark-backend proofs for any child verifying key. Its tests verify non-VM fixture AIRs. | We can verify kernel-circuit proofs recursively without touching the VM. |
| The aggregation layer around it (`openvm-continuations`, `VmPvsAir`) is VM-specific. | We write our own aggregation AIRs (section 10). |
| `openvm-circuit-primitives` (range checkers, bitwise lookup, comparison sub-AIRs) and `openvm-poseidon2-air` depend only on stark-backend. | Reusable as they are. |
| stark-backend has a `lean` feature that extracts AIR constraints and interactions to Lean 4. | A path to formally verifying the rule AIRs later. |

### 3.2 Prior art

- **zkPi** (Laufer, Ozdemir, Boneh; ePrint 2024/267). Checks a supplied derivation in R1CS. Targets
  Lean 3, has no delta rule (definitions are inlined), no universe polymorphism, no quotients, and
  no reuse across proofs. Reported coverage: 14.1% of sampled Mathlib theorems. It validates the
  derivation-checking idea and shows what a non-compositional design costs.
- **Ix** (Argument Computer). A Lean 4 kernel in-circuit with content-addressed constants, on
  Plonky3 with FRI. It re-runs the kernel's `infer`/`whnf`/`defeq` as memoised functions in a DSL
  (Aiur). Reported: all of Mathlib proven in 78 shards. It is the closest existing system.
- **Independent kernels**: `lean4lean` (Lean, with a formal typing judgment), `nanoda_lib` (Rust),
  and the `lean-kernel-arena` test suite. These are the references for rules and for testing.

How vlean differs: it checks a certificate instead of re-running the algorithm, so only the
successful derivation is proven and none of the kernel's failed heuristics; it runs on the audited
OpenVM stack with its recursion circuit; and its accumulator makes proven sets composable.

### 3.3 Lean kernel facts that shape the design

- The kernel generates recursors; they are not supplied. Admitting an inductive type is the most
  complex part of the kernel, especially nested and mutual inductives.
- The input is lean4export's NDJSON, format version 3.1.0 (read at `df81913`, toolchain
  v4.36.0-rc1). The export includes the declarations the kernel generates itself (recursors, the
  quotient constants) and informational fields. Each definition carries a safety field: `safe`,
  `unsafe` or `partial`.
- The kernel refuses a safe declaration that mentions an `unsafe` or `partial` constant
  (`type_checker.cpp`, `infer_constant`).
- The kernel checks that every new name is fresh. vlean binds the name into the address but does not
  check freshness across a tree (section 5.5).
- Whether theorem bodies can be unfolded is in flux. The C++ kernel still unfolds them as a last
  resort; Lean PR #14896 (open) makes them opaque. vlean treats them as opaque.
- Accelerated `Nat` operations on literals (reported at lean4 `cc15f31`): `succ, add, sub, mul,
  pow, gcd, mod, div, beq, ble, land, lor, xor, shiftLeft, shiftRight`. String literals expand to
  `String.ofList` of characters.
- Reported scale for Mathlib: about 670,000 to 770,000 kernel constants, about 272 million stored
  expression nodes, three axioms in use (`propext`, `Classical.choice`, `Quot.sound`). The official
  checker needs about 10^13 instructions; the fastest independent checker about 4.5 x 10^11.

## 4. Architecture overview

```
 Lean project
     |  lean4export (NDJSON)
     v
 [importer]      strip names and metadata, compute content addresses          (untrusted)
     v
 [planner]       split into batches, order them, compute every root           (untrusted)
     v
 [tracer]        run a kernel search, keep the successful derivation          (untrusted)
     |  certificate: a list of rule instances
     v
 [kernel circuit K]   one STARK per batch:  imports |- exports                (trusted rules)
     v
 [link circuit]       verify K proof; open imports in P; hang exports to get Q
     v                                 statement  P -> Q
 [join circuit]       verify one or two proofs; replace a subtree, or rearrange
     v                                 statement  C -> F
 final proof  E -> R      --->   [native verifier]
```

Components:

| Crate | Role | Trusted |
|---|---|---|
| `vlean-rules`, `vlean-dsl` (planned, section 9) | The rule catalog in the rule DSL, and its compiler to AIRs, trace generators, a reference checker and docs. | Yes: this is the kernel. |
| `vlean-circuit` | Kernel circuit K: rule AIRs plus hand-written stores and hashing. | Yes. |
| `vlean-link`, `vlean-join` | Link and join circuits on top of `openvm-recursion-circuit`. | Yes. |
| `vlean-hash` | The hashing spec in plain Rust: digests, addresses, info digests, cores, leaves, tree nodes. | Yes: the verifier uses it. |
| `vlean-verify` | Hashes a consumer’s kernel statement and verifies a theorem opening against an authenticated root (sections 5.2 and 7.6). | Yes. |
| `vlean-import` | Reads lean4export output; computes addresses, info digests and axiom sets with `vlean-hash`. | No. |
| `vlean-plan` | Batch selection and ordering, roots, paths, manifest and scoped proving pipeline (section 7.8). | No. |
| `vlean-trace` | Tracing kernel that emits certificates. | No. |

## 5. Statement and trust model

### 5.1 Definitions

- **Address**: an 8-element BabyBear digest that identifies a declaration by its Lean name and its
  content, including the addresses of every declaration it mentions (section 6; decision 2).
- **Interface info**: the data a dependent may observe about a declaration: its type, and
  kind-specific data such as a definition's value or a recursor's rules.
- **Axiom set**: the set of addresses of axioms a declaration depends on, transitively.
- **Core**: the triple (address, interface info digest, axiom set digest), hashed.
- **Entry**: a core in the accumulator tree. Its **leaf** is the core hashed with the leaf tag
  (section 7.1). Leaves are what the Merkle tree stores.
- **Valid declaration core**: all three of the following hold.
  1. The declaration at that address, together with everything its address transitively refers
     to, forms an environment that the reference theory accepts (section 5.5 names the reference).
     For a theorem this is existential: some proof term of the statement is accepted. The address
     does not say which.
  2. The interface info is sound for it: every typing or reduction fact a dependent can draw from
     the info is justified by the kernel's rules for that declaration. For kinds whose info has the
     same fields as the address this is automatic. For block members it is a real condition
     (section 8.9). It does not require the info to be the most general one (open question 10).
  3. The axiom set is an upper bound: the declaration, and for a theorem the proof that was
     checked, depends on no axiom outside the set. A superset is still valid. An honest prover
     produces the exact set of section 6.4.

A **valid judgment core** has the typed opening of section 8.14. Its judgment
has a finite derivation in the rule catalog of this tree's kernel key
(decisions 82 and 95). Every rank-zero leaf is a constant fact of a valid
declaration in the common interpretation of section 5.2. This basis includes
the interfaces of blocks, recursors, quotient packages and pinned primitives
used anywhere in checking. Each reached constant and projection owner,
including through carried types, denotes its authenticated public declaration.
Read variables by structural level and carried type (decision 94).

The abstract derivation has well-founded premise edges and local witnesses for
each rule. It has no global store, rank width or total-size limit. Equal typed
openings identify represented judgments in the same interpretation, preserving
the positional universe parameters. Section 8.14.3 explains the junction.

The semantic consequences follow from the catalog argument. In any supported
well-formed telescope at a symbolic parameter count, Check gives typing, Infer
gives typing conditional on a typed subject, Red preserves the type and gives
conversion on a typed subject, and DefEq on typed subjects gives equality at
one common type. LvlLeq gives its offset inequality at every numeric
assignment. Check, Infer and Red preserve transitive structural support even
when a typing antecedent fails. The same derivations have these consequences
in well-formed extensions preserving the checking closure. A judgment import
assumes the derivation and supplies its exact conclusion as a premise.
Publication removes every judgment entry (sections 7.8 and 8.14).

A valid core is either of these two tagged cases. Read the exhibited triples
in sections 5.2–5.3 and 7.2–7.4 in this extended sense for a judgment-capable key.

### 5.2 What the final proof asserts

Under the computational interpretation of decision 77 and the
four pinned key commitments, no efficient party can exhibit an accepted proof
of `E` → R, a typed declaration or judgment triple failing section 5.1,
and a typed opening of its leaf to R, except with negligible probability under the
assumptions below. For an arbitrary before root P, such evidence at the after root
reduces to an invalid triple opened at P or a violation of an assumption (section 7.2).
Section 7.6 binds the user's theorem and axiom list to the opened leaf.

Read “the declaration at that address” in section 5.1 in a concrete kernel environment.
Keep one interpretation of the dependencies throughout a derivation. Its objects are
the addressed declarations and their referenced terms, interfaces and axiom lists,
closed under the references used in checking. Use the verifier's exhibited objects for
the challenge and for assumptions it discharges. Extend these with the export data
of the reached admissions. At a common digest compare the encoded fields wherever
both sides open them. Conflicting openings give section 7.4(c) evidence. A theorem's
proof may come from its admission even when its statement comes from the verifier.
In particular, read items 1 and 3 of section 5.1 together: the checking environment
contains the address closure *and* the dependencies of the chosen proof. For example,
a theorem of type `False` proved using an imported axiom `a : False` is valid relative
to that assumption with axiom set {`a`}. Its statement-only address omits `a`.
The set bounds the axioms actually used in the derivation.

At an arbitrary P the premises are interface assertions about the supplied addresses
in that environment. The reduction returns the address, interface record and axiom set
and the opening for each candidate. K's import witness supplies the address as a digest
and opens the interface fields as in section 8.11. It need not supply the declaration
behind an assumed address. Until the verifier interprets the before-root assumptions,
the conclusion is conditional.

### 5.3 Soundness argument in three layers

1. **Proof system.** Assume recursive knowledge soundness at any depth. From an efficient
   party producing an accepted final proof one can efficiently extract the tree of verified
   child proofs and their public values, and the private witnesses of every link and join
   (occurrences, openings, paths and items). Use knowledge soundness of K for its batch
   witnesses, including the import interfaces and the encoded export preimages
   and derivations held by the admission and store rows. This is the usual knowledge
   assumption for recursive STARK composition. It rests on knowledge soundness of the
   underlying STARK with its commitments and Fiat–Shamir transcript, correct in-circuit
   verification under authenticated keys with the presence, public-value, cache, pre-hash and
   consistency guarantees of section 10.16, and efficient composition of the extractors
   with controlled knowledge error over the whole tree. For unbounded depth the composition
   property is assumed, not proved here (decision 74, question 23). Instantiating the
   transcript with concrete Poseidon2 is heuristic. An extraction bound polynomial in
   the producing party's resources must cover the size of its output. The extracted
   tree may reference the same verified subproof and its witness more than once. Its
   representation must be well-founded and permit enumeration of every distinct proof,
   its children, public values and witness. Expanding repeated references is unnecessary.
2. **Inside a batch.** Sound kernel rules and the well-founded premise relation of section
   8.3 give the batch implication in the same environment by induction: given the
   imported interface assertions, extend the environment by the witnessed admissions.
   The resulting exported triples satisfy section 5.1. This includes imports used only
   in a theorem proof. They are authenticated through the import rows.
3. **Across batches.** The extracted witnesses and the binding assumptions of section 7.4
   let one trace an invalid triple opened at the after root back to the before root
   through Link, Replace and Rearrange. At `E` such evidence gives a constructor collision.

### 5.4 Trusted base

The trusted base includes the rule catalog and its DSL compiler, the hand-written store and
hashing AIRs, the link and join AIRs, stark-backend's verifier, OpenVM's recursion circuit
and Poseidon2. L uses the continuations crate’s `VerifierPvsAir`. L, J0 and J use its
`UnsetPvsAir`. The native verifier trusts `vlean-verify` and `vlean-hash`, which bind
the exported kernel statement, its axiom bound and the accepted before tree
to the authenticated public roots. Local verifier key generation relies on the circuit
definitions in `vlean-circuit`, `vlean-link` and `vlean-join`.

The recursion trust boundary includes the five bus properties in section 10.16.
The trusted base includes the knowledge and composition assumptions of layer 1 at unbounded
depth and the constructor, cross-construction, K-boundary and declaration-binding
assumptions of section 7.4. Extraction and semantic correctness of K's rules are
premises of the reduction. Constructor and encoding conflicts are outcomes it can exhibit.

A user also trusts Lean's elaborator and lean4export to the extent that the exported kernel-level
statement means what they intended. Every external kernel checker shares this.

Not trusted: the importer, planner, tracer, and prover. If they misbehave, proving fails or yields
a proof about different addresses than the user expects, which the user's own address calculation
detects. The importer and the verifier share `vlean-hash`; only the verifier's use of it is
trusted.

### 5.5 Reference and intended divergences

**Reference.** The soundness target is the typing judgment of lean4lean's formal theory: every
derivation the rule catalog accepts must correspond to a derivation there. The behavioural
reference, used for the tracer and for differential tests, is the C++ kernel of the pinned Lean
toolchain (section 3.3). Completeness relative to the C++ kernel is not claimed. It is measured.

Divergences are maintained as an explicit list, in the manner of lean4lean's `divergences.md`.

| Divergence | Effect |
|---|---|
| Rules are nondeterministic: the circuit accepts any derivation built from kernel steps, with no fixed strategy. | Each rule is a step the kernel may take, so an accepted derivation corresponds to a kernel that guesses every heuristic choice correctly. Soundness is argued per rule against the reference theory, not by comparison with the C++ search. This is the source of the efficiency. |
| Theorem bodies are never unfolded. | Completeness risk only. To be measured on Mathlib (section 14). |
| `let` is typed and reduced by substituting the value, with no let-bound free variables. | Inferred types differ syntactically from the C++ kernel's but are definitionally equal. |
| Declarations are identified by name and content. Name freshness is not checked. | Two declarations with the same name and different content have different addresses and may both be leaves of one tree (after merging two developments, say). A user always verifies a full address, which fixes the content, so this is harmless; a tree is not a Lean environment with unique names. Content-only addresses were rejected: they merge structurally identical constants with different names and make `Foo = Bar` provable for such inductive types. |
| `unsafe` and `partial` declarations are not admitted: the importer drops them and no rule admits them. | A safe declaration cannot mention them (section 3.3), so nothing provable is lost. |
| Targets kernel semantics of Lean v4.35 or later. | v4.34 fixed kernel soundness bugs (reported). |

## 6. Content addressing

### 6.1 Hash primitive

Poseidon2 over BabyBear, width 16, 8-element digests, as used throughout the OpenVM stack. Every
hashed object starts with a header that fixes its kind and arity. Binding of the resulting
digest is computational (section 7.4). The encoding (headers, tags, chaining, literals, test vectors) is
fixed by `docs/hashing.md`, which is normative; this section says what each digest binds.

OpenVM's Merkle sub-AIRs are not used (section 10.3, item 8).

### 6.2 Expressions and universe levels

Each node is hashed from its tag, its small fields, and the digests of its children. A term
therefore has exactly one digest, independent of how the prover shares sub-terms or orders its
tables. (The one exception is the block-relative mode of section 6.3, used only to compute the
address of an inductive block.) No serialisation format exists.

Addressing is syntactic. Neither terms nor universe levels are normalised before hashing, so an
address is that of the declaration exactly as exported. A constant node hashes the address of
its declaration and the digest of its level list, so a term binds the addresses of everything it
mentions. Binder names and binder info are dropped; metadata nodes are stripped at import.
Universe parameters are positional. Declaration digests require closed terms; section 8.14
extends hashing to judgment operands.

Cost: about two permutations per distinct node. A serialised-stream hash would need about five
times fewer permutations but requires a canonical serialisation and a decoder; it stays an option
if hashing dominates (section 14).

### 6.3 Declarations

In this table u is the number of universe parameters. Address tags and info tags are different.

| Kind | Address preimage | Info preimage |
|---|---|---|
| axiom | tag, u, name digest, type digest | tag, u, type digest |
| definition | tag, u, name digest, type digest, value digest | tag, u, type digest, value digest |
| theorem | tag, u, name digest, type digest | tag, u, type digest |
| opaque | tag, u, name digest, type digest, value digest | tag, u, type digest |
| inductive block | tag, u, number of (term) parameters, and for every inductive of the block its name digest and the digest of its type, and for each constructor its name digest and the digest of its type, types in block-relative mode | none: a block is not a leaf, only its members are |
| block member (inductive type, constructor, recursor) | tag, block address, role, index | tag, u, type digest, plus the data the kernel reads when checking dependents: for an inductive, numParams, numIndices, number of constructors, isRec; for a constructor, numParams, numFields; for a recursor, numParams, numIndices, numMotives, numMinors, the K-like flag, and its rules (constructor address, number of fields, right-hand side) (section 8.9; decision 33) |
| quotient | tag, address of `Eq`; four members by index | tag, u, type digest (the four types are fixed) |

Notes

- **Address and info are separate hashes.** For axioms, definitions and theorems the two preimages
  have the same fields, and the core carries both only for uniformity. For opaque constants the
  info omits the value. For block members the info is derived data that the address does not
  determine by hashing alone.
- **Names are part of the address.** The name digest is an opaque input to the circuits, which
  never open it; the verifier computes it from the name. A block names its types and constructors;
  recursor names are derived (`I.rec`).
- **Theorems are addressed by name and statement only.** Dependents never unfold a theorem, so the address
  still binds everything a dependent can observe. Proof terms are checked but never hashed, two
  proofs of one statement share an address, and a verifier can compute a theorem's address from its
  statement alone.
- **Opaque constants keep their value in the address** even though dependents cannot see it. Lean
  does not identify two opaque constants with the same type, so vlean must not either.
- **Blocks.** A block's address is computed in block-relative mode: a reference to one of the
  block's own inductive types is hashed as a self-reference node with the inductive's index, and
  every other node as in section 6.2. This keeps the hash acyclic. Everywhere else, including in a
  member's info, the same reference is an ordinary constant hashed with the member's address.
  Recursors are not part of the block content. They are derived, and the circuit certifies that a
  member's info is correctly derived for its address. A block and all its members are admitted in
  one batch. The enumeration of roles and indices, including the recursors of mutual and nested
  blocks, is fixed by the hashing spec.
- **Reducibility hints** are not hashed. They only guide the untrusted search.

### 6.4 Axiom sets

The axiom set of a declaration is: itself if it is an axiom, united with the axiom sets of every
constant mentioned in its type and value. For a theorem this includes the proof term. This matches
what `#print axioms` computes. For an inductive block it is the union over all types and
constructor types of the block, and every member carries it.

Representation: a sorted, duplicate-free list of axiom addresses (order in `docs/hashing.md`
section 6), so equal sets have equal digests.

Per-declaration axiom sets mean that the same theorem statement can appear with two different axiom
sets, as two leaves with the same address. A user picks the leaf whose axiom set they accept.

### 6.5 Core and leaf

```
core = H(CORE, address, info_digest, axiom_set_digest)
leaf = H(LEAF, core)
```

- The name is inside the address (section 6.3), so the leaf has no name field, and it has no
  other field.
- The kernel circuit works only with cores, so changing where an entry sits in a tree never
  invalidates a kernel proof. Renaming a declaration changes its address and the addresses of
  everything that mentions it, so their batches must be re-proven.

## 7. Accumulator

Decided by the user (Appendix A rows 66, 69, 71 and 72). Section 10.9 states what the link and
join circuits must check for this section.

### 7.1 Tree

One kind of binary Merkle tree holds the proved entries. In the notation of `docs/hashing.md`
section 7:

```
leaf  = hash(LEAF; core)
node  = compress(compress(H(83), left), right)
E     = hash(EMPTY; )
```

- An **entry** is a core. A tree is `E`, a leaf, or a node of two trees.
- The shape is free. There are no keys, no positions and no order between leaves. Leaves may
  sit at different depths. The same entry may occur several times, and one address may occur
  with different info digests or axiom sets (section 6.4).
- A **root** is any digest of eight limbs. A **typed opening** from a digest x to a root T is
  a finite sequence of levels, each with a sibling digest and a direction bit, such that
  folding x upwards with `node` gives exactly T. At a level with direction 0 the running
  digest is the left child and the sibling the right child; with direction 1 they are
  swapped. Then x is a **subtree** of T. The levels of an opening, read from x to T, are its
  **path**. The definition puts no bound on the length. A circuit witnesses paths of 0 to 256
  levels; the native verifier accepts any length.
- To exhibit an entry c **under** T is to supply c and a typed opening of `leaf(c)` to T.
  A challenge also supplies the triple whose core is c. Validity in section 5.1 is a
  property of that triple. An opening under `E` exhibits a leaf/empty or node/empty collision.
- Write fold(x, π) for the root obtained by folding x along a path π.

### 7.2 Statement

Write **P → Q** for the following computational statement under the pinned keys
(decision 77). Quantify over any fixed interpretation of the
before-root assertions as declarations or judgments in the environment of section 5.2, consistently
extended by the witnessed admissions. Section 8.14 gives the two kinds of
core opening used by a judgment-capable K. Judgment validity here means
finite derivability relative to that K's catalog. Substitution of the derivations
assumed at the before root into the local proof gives derivations of its exports. In each such interpretation, from any
efficient party that outputs an accepted proof with public roots (P,Q), an exhibited
triple failing section 5.1, and a typed opening of its leaf to Q, one can efficiently
obtain either a triple failing section 5.1 with a typed opening of its leaf to P, or a
violation of a stated assumption. Conditional on extraction and rule soundness, the
latter output is a pair of conflicting hash derivations under section 7.4(a–c).
Non-negligible success must give non-negligible
success in the reduction. For P = `E` the first outcome itself violates constructor
binding. At an uninterpreted P the algorithm still returns the candidate assertions and
their paths. The promise that a candidate fails is relative to the same interpretation in
which the challenge fails. A verifier discharges those assertions as in section 7.6.
The summary phrase “if every entry under P is valid, so is every entry under Q”
denotes this reduction on exhibited triples and openings.

A kernel proof states "if every imported core is valid, every exported core is valid"
(section 8.11). It mentions no root and no position, so it can be linked anywhere.

### 7.3 Rules

Three rules produce statements. Each is checked by a circuit of section 10.

| Rule | Inputs | Conclusion |
|---|---|---|
| Link | one verified kernel proof with import occurrences a[0..u) and export occurrences b[0..n); a root P; a typed opening from `leaf(a[i])` to P for every i; an **anchor**: a digest d with a path π from d to P | P → Q, with Q = fold(d′, π) and d′ as below |
| Replace | a verified proof of A → B; optionally a verified proof of C → D; a path π from A to D | with both proofs C → F, with one proof D → F, where F = fold(B, π) |
| Rearrange | a verified proof of C → P; a finite binary tree shape whose leaves are each `E` or a digest x with a typed opening from x to P | C → Q, where Q is that shape hashed with `node` |

**Link.** Let X be the canonical tree (`docs/hashing.md` section 7) over
`leaf(b[0]), …, leaf(b[n−1])`, and `E` when n = 0. The prover picks one of two forms:
*append*, d′ = node(d, X); or *fill*, d′ = X. In words: the batch's exports are hung next
to an existing subtree, or put in its place, and the rest of the tree is untouched. An
honest prover fills only an empty slot, d = `E`. The circuit does not check this: filling
over another subtree prunes it, which is allowed. Every import is looked up in the tree
before the change.

**Replace.** F is D with the subtree A replaced by B; the same siblings and directions are
used on both sides. With an empty path and two proofs this is plain chaining: A → B and C → A
give C → B. With an empty path and one proof it restates A → B, which is the lift used to
align keys (section 10.9). With a non-empty path and one proof it moves a proof into a larger
tree.

**Rearrange.** Q is rebuilt from subtrees of P, in any shape, with `E` allowed as filler. The
rule covers removing duplicate subtrees, rebalancing, regrouping so that a wanted node
exists, and pruning. A one-leaf shape gives Q = x. Nothing checks that every part of P is
kept; the user decided that pruning is allowed, and checking for it would need openings in
the other direction.

Two derived steps are used below. *Attach*: from `E` → Y and any statement C → P, Rearrange
gives C → node(P, `E`), and Replace with `E` → Y on that slot gives C → node(P, Y). *Extend*:
from C → P and P → Q, Replace with an empty path gives C → Q.

### 7.4 Soundness

**Assumptions.** (a) Assume computational binding of the tagged union of leaf,
node and E on arbitrary digests, and separation from incompatible completed object
and K boundary openings. A node absorbs at H(83) and then at the first result.
For a fixed header, an inverse query prescribing an output needs its left input
half to connect to that header or a reached state. For N=p^8, matching two sets of
uniform halves has birthday scale sqrt(N), about 2^124. This reasoning does not
give a concrete Poseidon2 security bound. A fresh uniform half can also match a
variable header. Question 20 gives the measured domains from K's constraints.

(b) Assume binding of the two K occurrence sequences, including the count in
H(87,n), the ordered fold of K-opened imports and the canonical export tree.
Every L export leaf (each singleton subtree) must open its complete core from H(81). Exposing only
its final compression would leave the carried input unconstrained.

(c) A judgment-capable statement also requires structured binding of the completed open-term
and tagged-fact encodings in section 8.14 (decision 93).
Equal typed openings identify the ends of a derivation edge in the common
interpretation. Failure of judgment validity means absence of the finite
derivation of §5.1. At a Link the conditional K argument either supplies that
derivation or identifies an invalid before-root assumption.
Assume structured binding within each core, address, interface info and
axiom set, including its recursively hashed fields. Given equal inputs to the
last compression, strip the common block and repeat. A completed object cannot
also be a proper prefix with the same header because the header determines arity.
A different reachable input pair with equal output, or a carried value equal to
another usable initial header with a compatible suffix, still needs consideration.
Assume it is infeasible to exhibit incompatible completed openings under the
actual checks of both consumers. Binder names, reducibility hints and theorem
proofs do not distinguish openings. K checks the proof within the claimed axiom bound.

**Recursor imports (decision 87).** A locally valid INFO_REC opening passes K's
metadata, count and rule-chain checks. When the import does not bind its type,
the first payload is an opaque digest. Unused rule items can also be opaque.
For one prescribed count there are h = 2(2^28)^5 possible K headers. In the
ideal-permutation model the expected number of matching-count pairs among q
candidate inverse first halves at a common truncated output is approximately
q(q−1) M h²/(2N²), for M eligible counts and N=p^8. The pair scale
N/(h sqrt(M)) is about 2^98.3 if only M=2^16 rule counts are eligible.
K does not enforce that restriction. Its 28-bit range check on numRules admits
M=2^28 counts, giving a pair scale of about 2^92.3 before trace limits.
Both figures concern two freely chosen local openings with equal remaining
rule items. For a recursor info anchored by an honest admission, the ideal-model
work scale for a targeted second opening is N/h, about 2^106.3. No second
opening of an honestly admitted info or proof of a false declaration has been
shown. For a recursor info authenticated by admission or a before-root
interpretation, assume it is infeasible to supply a conflicting opening usable
by the kernel in that interpretation. Section 7.2 permits arbitrary before roots.
Local consistency alone cannot discharge that premise.

The recursor info keeps its seven inline fields. The alternative H(70,numRules)
followed by a metadata block, the type and the rules would add one permutation
per recursor info.

**Lemma (openings through a fold).** Given a path π with T = fold(x, π) and a witnessed
opening of leaf(c) to T, one can exhibit an opening under x or under a sibling of π,
or exhibit a violation of (a). Compare the paths from the root down. At a common node,
unequal ordered child pairs exhibit a node collision. Following the other direction
leaves an opening under the sibling; following the same direction continues the comparison.
Stopping at a leaf before π ends gives a leaf/node collision. Exhausting π gives the
opening under x, including the zero-level case. Conversely one can extend any opening
under a sibling to fold(y, π) for arbitrary y: recompute the other child at the divergence
level from y and the lower levels, then use the unchanged upper levels.

**Tracing an exhibited opening.** Use the proof tree and witnesses of section 5.3.

- *Link.* Apply the lemma at the anchor. A sibling opening extends to P, as does one
  through d in append. Otherwise descend the witnessed canonical export tree X. Unequal
  child pairs or a leaf stopping at a branch violate (a). At a singleton, continuing
  the path gives a node/leaf collision. Stopping gives the same exported core by leaf
  binding. At an empty tree either path length violates (a). By (b) these are K's exact
  occurrences, and by (c) the exhibited triple agrees in the fields checked by K.
  In the common environment, correctness of the batch rules therefore transfers any
  failure of section 5.1 to at least one import.
  For each candidate import the extracted batch supplies its triple and the link supplies
  the opening for exactly that core to P.
- *Replace.* Apply the lemma at F. A sibling opening extends to D. An opening through B
  is traced through the replacement proof to A and then extended along the witnessed
  path to D. For a unary join D is the before root. For a binary join continue through
  the other child from D to C.
- *Rearrange.* Descend the witnessed item tree from Q, comparing each exposed pair as
  above. Stopping at an inner node equates a leaf with a node. A leaf opening
  reaching an empty item violates (a). At an opened item extend
  the remaining opening by the item's path to P, then trace through the child to C.

The reduction can enumerate candidates without deciding kernel invalidity or expanding
a reused subproof. From the extracted witnesses and the challenge record every evaluated
accumulator node as a root with two ordered child digests, every evaluated leaf with its
core, and the empty constant. Two incompatible records at one digest exhibit (a).
Compare each link boundary with the extracted K sequences and retain both derivations
on disagreement (b). Compare the typed object openings from the common environment,
batch and challenge at their shared digests, retaining conflicting encodings (c).
Keep this finite graph and the list consisting of the challenged triple and the extracted
import triples. For each list entry whose leaf is reachable from the before root, return
that triple with a path recovered by graph search. Visiting a digest once suffices for
reachability, even if it appears in several tree positions.

To see that the list suffices, apply the three rule cases above by induction on the
well-founded verified child relation. For each statement, if all listed triples reachable
from its before root are valid, all listed triples reachable from its after root are
valid, absent a binding violation. Here reachability uses only the recorded hash calls.
The fold lemma's extensions at unchanged siblings use the nodes already evaluated by
the other fold, and each K import has its witnessed path. This proves the implication
for all the recorded openings at once, including the challenge. Its contrapositive
puts an invalid triple on the returned list. The search and path recovery are polynomial
in the extracted data and the challenge. There are at most one plus the sum of import
counts of the distinct extracted links on the list. Sampling one candidate uniformly
loses at most this factor in the single-triple reduction. At an initial `E` any returned
opening already exhibits a constructor collision.

**No order between batches is needed.** Suppose one batch imports y and exports x
and the other imports x and exports y. K can prove both batch implications. To start
a chain at `E` using just these batches, the first link must exhibit an opening of
the leaf of y or x to `E`, which yields a constructor collision. This argument needs
no stratum in the leaf.

**Why placement does not matter.** Under (c), an exhibited import triple binds the same
declaration and interface wherever its leaf is opened. Any witnessed occurrence can
therefore discharge the corresponding import.

### 7.5 Workflows

**Planner (untrusted).** For one library the planner orders the declarations into batches by
row and memory budget (decision 57), such that every import of a batch is exported by an
earlier batch or is under the base root. A dependency cycle between batches is removed by
splitting or merging batches. Addresses, info digests and axiom sets come from the export
without type checking (section 11.1), so the planner computes every root before any proving.

**Shape of a library.** The subtree of a library is the canonical tree over
its batch export trees X_0, X_1, … in batch order. Appending batch i keeps that shape with
one anchor, for i ≥ 1: start at the library's subtree and go to the right child as long as
the number of batches under the current node is not a power of two; the node reached is d,
and it becomes node(d, X_i). Batch 0 has no library subtree yet and is placed as the next
two paragraphs say. The anchor's path has at most log2(i) levels below the library's
subtree. An entry of a library with k batches of at most n exports is at most
log2(k) + log2(n) + 2 levels below the library's root.

**Proving a library from scratch.** The base is `E`. Batch 0 uses the fill form at the root,
so the first after root is X_0. Batch i is linked from the root after batch i−1. Kernel
proofs are produced in parallel and do not depend on the order. Links are produced in
parallel, because their roots are known. Adjacent statements are joined pairwise by Replace
with an empty path, as a balanced tree of joins. The result is `E` → R.

**Building on a proven root.** For a library on top of a root M, batch 0 uses the append
form at the root, giving node(M, X_0); later batches anchor inside the right child. The
result is the conditional statement M → node(M, Lib). Composing it with `E` → M (Extend)
gives an unconditional one. The new work is the library's own kernel proofs, links and
joins, plus one join with the proof of M.

**Using a library that someone else proved.** A proof of A → B can be used in any tree D
that has A as a subtree: Replace gives a statement that ends in D with B in place of A.
Nobody has to agree on where libraries sit. Example: Mathlib has root M; library A was
proved as M → node(M, Lib_A) and library B as M → node(M, Lib_B), independently. From
`E` → node(M, Lib_A), Replace with B's proof at the left child gives
`E` → node(node(M, Lib_B), Lib_A). Mathlib occurs once. A library C that uses both is then
linked on top of that root.

**Several dependencies.** The before root of a library is whatever root its links looked
imports up in; every import must be under it. No convention fixes its shape. The manifest
describes it as a tree shape over subtree digests (section 7.6). In the example above,
library C can be linked on top of node(node(M, Lib_B), Lib_A). A user who holds M, Lib_A
and Lib_B elsewhere in their tree first uses Rearrange to create that node and then
Replace. Rearrange is therefore what makes placement free; it is not only an optimisation.

**Versions.** A new version of a library is proved on top of the old one, as
M_1 → node(M_1, Δ), where Δ holds only the new and changed declarations. The new root
contains the old root as a subtree, so libraries built on either version share it. Entries
of both versions coexist. Declarations that did not change, and whose dependencies did not
change, have the same address in both versions and are the same entry.

**Duplicates and stale roots.** Combining two unconditional proofs that both contain M by
Attach yields a tree with M twice. This is sound and costs one level of depth. Rearrange
removes the duplicate at the cost of one opening per kept subtree. Subtrees are identified
by digest: two proofs of the same library with different batching have different roots and
stay as duplicates unless the planner is deterministic. After a Rearrange, a proof that was
linked against the old root cannot be moved into the new tree by Replace alone, but it can
be attached and rearranged again, because its subtrees are unchanged digests.

**Depth.** Every append at a root, every Attach and every new version adds a level above the
older entries, and circuits witness paths of at most 256 levels. Rearrange rebalances a tree
when paths grow. The number of joins is not bounded: there is no recursion depth counter
(section 10.9, decision 74), so a root can be extended indefinitely.

**Upgrading.** A batch whose imports and exports are unchanged keeps its kernel proof. Only
links and joins are redone.

### 7.6 Verification and publication

The verifier holds the expected key pins (section 10.9), the before root it accepts, and a
final proof with public roots (P_0, R). The final proof is always a join proof. A single
link is lifted once, because a link's own key is authenticated one layer up (section 10.5,
"B2 precondition 1").

To check one theorem, a user needs R, the final proof, and for that theorem an axiom list
and a path. The user

1. obtains the kernel-level statement and the definitions it mentions as lean4export output
   and computes the theorem's address and info digest with `vlean-hash` (hashing only);
2. checks that the axiom list contains only axioms they accept and hashes it;
3. forms the core and the leaf and verifies the path to R, of any length;
4. checks the before root: P_0 is `E`; or P_0 is recomputed by the user from a complete list
   of entries that they accept as assumptions; or the user holds a proof of `E` → P_0, in
   which case one more join yields an unconditional proof. A root that the user can neither
   recompute nor trace to `E` is not accepted.

For a recomputed P_0, the verifier retains the complete list of accepted triples,
their declaration interpretations and the tree it hashed. Use this same environment
for all imports, including dependencies of proofs absent from theorem addresses. Compare any
exhibited leaf opening with this tree from the root down as in section 7.4. Unless
binding fails, the path reaches a listed entry with the same core, and the triple
agrees with the accepted assumption under (c). Any invalidity traced to P_0 is thus
among the assumptions the verifier explicitly accepted. This holds for the entire
candidate list, without sampling.

For strict declaration-only publication with judgment-capable keys, section 8.14
adds a complete after-tree check. The theorem membership check above remains
sufficient for its narrower claim.

A published library consists of the proof, its before and after roots, and a manifest: the
entries in leaf order per batch, the shape of the library's subtree, and the shape of the
before root over the subtree digests it is built from. The manifest is not trusted; it lets others
compute paths.

### 7.7 Why this design

- **No strata.** With a before and an after root the order between batches is in the
  statement, so leaves need no stratum. Proving every link against the final root would
  instead make "the import is in the tree" say nothing about order.
- **No map keyed by address.** A sparse Merkle tree keyed by address (rows 67 and 68) was
  rejected. Uniqueness per address is not needed for soundness, an insertion costs
  about 2 log n node hashes against about two for a plain tree, and the map of a new version
  does not contain the map of the old one, so versions would not share.
- **No second layer.** A tree of maps, one map per library (row 70), was considered. The
  rules never look at layers: a library is a subtree, and what is above the libraries is
  glue made of the same nodes.
- **Pruning** is allowed because it is the cheaper variant and removes nothing a verifier
  relies on: a verifier only ever checks that an entry is under the final root.
- **Toolchains** are not part of an entry. See section 14, question 11.

### 7.8 Planner, pipeline and manifest

The planner, the proving pipeline and the manifest are untrusted. The manifest lets others
compute paths; its subtree role labels convey no authority, and only the trees reconstructed
from it enter the commitment. A consumer chooses the root and the before evidence separately,
under section 7.6.

**Manifest.** A manifest gives the before tree as a postorder shape over `E`, entry leaves and
named subtree digests, an expansion of every referenced subtree into entries (so that
base-entry paths are available within the manifest), and the batches, each a nonempty list of
entries in K export order. An entry carries a display name, its address, info digest and
sorted axiom list. A consumer identifies an entry by the recomputed theorem address and the
chosen axiom bound, not by its name. Readers check each expansion against its root and the
before shape against the before root, and require exactly one expansion per distinct referenced
digest. The after tree is the canonical tree over the batch roots, each the canonical tree over
its leaves (`docs/hashing.md` section 7): from `E` it is this library tree, and from a nonempty
base it is node(base tree, library tree). Batch zero fills `E` or appends to the base, and
successive right-child anchors keep the library shape of section 7.5. The planner rejects a
circuit opening above 256 levels. A zero-batch plan has equal roots and no
final proof and cannot by itself be published as a proof; the planner emits no exportless batch.

A composed publication may instead give the after tree explicitly, as a postorder shape whose
items are entries, `E` and whole batches. Batch indices belong to one publication: an input
whose base is described as individual entries keeps those entries individually in the result,
and they are opened by leaf position.

**Admission units.** An admission unit is one plain declaration or a whole inductive block,
including its public types, constructors and recursors. K permits selective export because
its conclusion speaks only about the exported leaves. The planner checks the complete public
member sequence against the input so that readiness and strict exclusion apply to the same
indivisible unit. A nested block's private shadow members stay inside K.

**Packing.** Each selected unit is replayed to discover its implicit imports. A unit is ready
once all its required cores are in the base, an earlier batch or the current batch; ready units
are packed under the budget. Each packed sequence is replayed again to obtain K's exact import
order and check its public exports; a failing sequence is bisected in admission order, each
half checked against its actual before tree. Strict mode removes failed, missing and oversized
units and their dependents. Assume mode keeps the distinct externally imported cores missing
from both the planned exports and the base as a tree A of new assumptions, and starts from A on
an empty base or node(M, A) on a nonempty supplied base M. Excluded entries keep their reasons
in the plan.

**Split batches.** A plan can split one logical declaration batch B → A into several physical K
batches: each producer, then the admitting piece, is planned as consecutive ordinary Links
starting from B, and the mixed output, which contains judgment entries, is rearranged to
exactly A before the next logical batch. The plan keeps the ordered typed occurrences of each
piece, including judgment occurrences, bound to their certificate openings. The publication
manifest uses logical batch indices throughout, and its root contains the complete declared
interfaces of the selected units. For the Rearrange, the right-spine siblings of the logical
insertion, its retained anchor when appending, and the newly admitted leaf suffice. If the
padded item or path table exceeds its budget (by default the internal preset limit of 524,288
rows per table), the pipeline first keeps B and the admitted leaf, then rebuilds the suffix
bottom up with B still available for the next opening; the final stage drops that extra copy
of B.

**Joins.** Adjacent ranges are joined at the canonical split by binary Replace with the empty
path. A lower layer is lifted with unary empty-path Replace until the keys match, and a single
link is lifted to J0. Binary Replace requires both children to have the same kind, so J0 is
lifted once when combined with J.

**Reuse and resume.** Every certificate is checked by replay, and every proof natively under
local keys against its planned statement, before it is stored. A certificate or K proof is
reused only after validating its actual boundary, and Link and Join outputs only if they verify
under the current keys at the planned endpoints. Resume validates every Link path and every
prune witness.

**Native verifier.** The verifier takes the consumer's selected root, theorem and kernel
export, the allowed axioms named in that export, the opening and the final proof. It generates
the four key pins locally, authenticates both roots, hashes the theorem statement and its
address closure, resolves the allowed axioms, hashes the exhibited axiom list, forms the core
and leaf and folds the path to the after root without a depth bound. For the before root it
accepts `E`, the consumer's full tree of explicitly interpreted declarations and axiom bounds,
or a separately verified `E` → M proof for the entire before root M. The result lists its
premises. For a mixed before root node(M, A), one can explicitly accept every entry, or use
unary Replace with `E` → M inside node(`E`, A) and then Extend with the library proof; the
consumer then reconstructs node(`E`, A) from A alone.

The ordinary theorem verifier accepts a closed prior proof of a mixed intermediate root. Strict
publication requires an empty before policy, a proof from `E` and a complete declaration-only
layout at the policy root. It recomputes address and info for each declaration from the
consumer's export; the display name is only a lookup hint and the proof authenticates the
opened axiom bound. It rejects an unknown or mislabeled judgment leaf, an unexpanded subtree
and a recomputed policy with a judgment assumption.

## 8. The kernel circuit K

### 8.1 Facts, rows, and buses

A **fact** is a tuple asserting something, for example "expression 17 is the application of 4 to
9" or "expression 17 has type 23". Each kind of fact has its own bus.

Each trace row asserts one fact as the conclusion of one rule. The row

- **provides** its conclusion on that fact's bus, with a multiplicity equal to the number of times
  other rows use it, and
- **looks up** each premise on the premise's bus, with multiplicity one.

Design rules that follow from the backend:

- **Pull, never push.** Every obligation is a lookup made by the row that benefits from the fact.
  A fact that nobody provides cannot be looked up. No soundness condition is ever enforced only by
  the presence of a row in an optional AIR. The two lists that leave the circuit as public values
  (imports and exports) are not bus obligations: they are chains inside required AIRs
  (section 8.11).
- **One bus per fact kind.** Identifiers are meaningful only on their own bus, so an expression id
  cannot be mistaken for a level id.
- **Padding rows** have a validity flag of zero, which forces every count on the row to zero.

### 8.2 Several AIRs providing on one bus

The backend documentation assumes one table AIR per lookup bus. vlean lets several rule AIRs
provide on the same judgment bus, because a judgment has many rules and a single wide AIR would
carry every rule's columns and interactions on every row. This needs its own argument.

Conditions imposed on every fact bus B:

1. Every lookup on B has a count constrained to be boolean and `count_weight` 1. This is what
   `LookupBus::lookup_key` emits.
2. Every provider interaction on B has a count of minus a multiplicity column and `count_weight` 0.
   This is what `LookupBus::add_key_with_lookups` emits.
3. On every provider row, a non-zero multiplicity implies the row's validity flag is one, and a
   valid row satisfies all constraints of its rule.
4. There are no other interactions on B.

Claim: if B balances, every looked-up message is the conclusion of some valid provider row.

Argument: with condition 1, the number of lookups on B is below p. The native verifier checks this
through the per-bus height constraint that keygen derives from the weights. The recursive verifier
checks the total-interactions bound instead, which implies it because every lookup is one
interaction (section 10). Take a message looked up L times, with 0 < L < p. Balance says L plus the
sum of provider counts for that message is zero in F. If every provider count for that message
were zero, L would be zero modulo p, a contradiction. So some provider row with that message has
non-zero multiplicity, and by condition 3 it is valid.

The backend documentation lists "single lookup table" as a soundness assumption to be checked by
inspecting the verifying key. vlean departs from it deliberately, and this section should be
reviewed as such. The argument proves membership in the union of the provider tables, which is
exactly what derivation checking needs. It says nothing about order: a circular derivation is
rejected only by the rank check of section 8.3.

### 8.3 Well-foundedness

A lookup proves that a premise appears somewhere, not that it was derived first. Without an order,
facts could justify each other in a circle. Three orders are enforced, each by range checks:

| Order | Applies to | Enforced as |
|---|---|---|
| Identifier order | stores (expressions, levels, arrays) | a node's children have strictly smaller ids (section 8.4 gives the id scheme) |
| Rank | all five judgments | each judgment fact carries a rank; every judgment premise has a strictly smaller rank |
| Admission rank | use of declarations inside a batch | a declaration admitted by the batch is admitted at some rank; any fact that uses a constant fact about it has a larger rank (section 8.8). Imported declarations have admission rank zero. |

Structural functions need no order of their own: a structural fact about a node has premises only
about that node's children, and the store is well-founded.

With these, the facts of a batch form a well-founded dependency graph in which judgments rest on
smaller judgments, structural facts, and stores; structural facts rest on structural facts about
smaller nodes; and stores rest on smaller store entries. The admission rank makes a batch behave
like a kernel adding declarations one at a time: admitting a declaration cannot rely on itself.

Ranks are prover-chosen field elements, range-checked to a fixed bit width, and compared by
range-checking the difference. Both checks are needed on every provider row: the row that provides
a judgment fact range-checks the fact's own rank, so that every rank on a judgment bus is a small
integer. Checking only the gaps to the premises is unsound: a cycle of about p / 2^w rows whose
gaps, each below 2^w, sum to p balances the bus and proves any fact. Ranks are part of the fact's
message. Ranks and admission ranks share one scale. Rank 0 is reserved for imports, of declaration
interfaces and of judgments (section 8.14). Every locally derived judgment has rank at least 1.
The bit width is a parameter (Appendix E).

Digest facts are the one family with no enforced order across declarations: the digest of a
constant node needs the address of its slot, which needs the digest of that declaration's type. No
order is needed, because every digest fact is an actual Poseidon2 computation and a cycle would be
a fixed point of the hash.

### 8.4 Stores

Stores hold objects and give them identifiers. An identifier is `seq * N + tag`. The tag is a
constant that tells apart the N store AIRs providing on one store bus, counting split copies. `seq`
is a column constrained to increase strictly from one valid row to the next, with gaps allowed.
Because the constraint links adjacent rows only, the valid rows of a store AIR must form a prefix
(enforced as `next.valid <= valid`); otherwise an invalid row between two valid ones would skip the
comparison. `seq` itself is range-checked on every valid row, so all values are small integers.
Identifiers are therefore unique by construction and each denotes exactly one object. The gaps let
every AIR place its nodes anywhere in the common order, so the rule "children have smaller ids"
does not tie the heights of the store AIRs together. Bit widths are parameters (Appendix E). A
depth attribute is the alternative (open question 8).

The prover is not required to deduplicate: two identifiers for the same term are harmless, because
equality by identifier is sound whenever it applies. An honest prover deduplicates to keep traces
small. Distinct identifiers never stand for a claim that two objects differ. The places where this
needs care:

- `Abs` replaces a free variable only where the node's identifier equals the given one. A second
  copy of the same variable under another identifier stays in place and is then caught by the `fvb`
  check every caller makes (section 8.5).
- `Occurs` and block-relative digests recognise a block's inductives by the slots of the block
  being admitted. The same block imported under another slot is an ordinary constant, hashed by its
  address, so what is being admitted is then simply a different block with a different address.
- Two slots with one address are harmless. Facts about one do not transfer to the other, which
  costs only completeness.

| Store | Contents |
|---|---|
| Expression | node kind and up to three fields; split into nullary, binary, and ternary AIRs. Kinds: bound variable, free variable, sort, constant (a slot and a level list), application, lambda, pi, let, projection, Nat literal, String literal |
| Level | universe level nodes |
| Arrays | immutable arrays of expressions or levels with indexed lookup: substitutions, argument spines, telescopes, level lists |
| Nat | naturals as limb arrays, with a one-row fast path for small values |
| String | byte arrays |
| Axiom set | an identifier bound to a digest, and optionally to the sorted list of axiom addresses behind it |
| Constant slots | the declarations the batch imports or admits. A constant node refers to a slot, never directly to an address |

Arrays are snoc cells with their prefix, entry, length, and attributes. Each expression row also
carries four attributes computed from its children:

| Attribute | Meaning | Use |
|---|---|---|
| `lbr` | one more than the largest loose bound-variable index | closedness checks; skipping substitution in closed sub-terms |
| `fvb` | one more than the largest fv-level of a free variable in the term, counting the types the variables carry | freshness when opening binders; skipping abstraction |
| `lpb` | one more than the largest universe-parameter index | universe parameters are declared; skipping level instantiation |
| `ax` | axiom set: the union of the axiom sets of all constants in the term | per-declaration axiom sets |

The first three are maxima of the children's values and cost one range check each.

`ax` is an identifier in the axiom-set store. A constant node takes the set of its slot.
Composite expression rows look up the exact union, with three operand positions to cover
`let`. The union AIR uses equal digests and the empty digest to discharge the corresponding
inclusions directly. Other inclusions use authenticated prefix and membership facts for opened
sets. Imported sets can stay unopened wherever the digest checks suffice.

### 8.5 Binders and free variables

Decision: locally nameless representation, as in the Lean kernel, with typed and levelled free
variables.

- A free-variable node is `fvar(d, A)`. d is its **fv-level**, a de Bruijn level that has nothing
  to do with universe levels. A is its type: an expression with `lbr` zero whose own `fvb` is at
  most d. The node's `fvb` is d + 1. Typing a free variable returns the type it carries. Judgments
  therefore need no context and are memoised globally across the batch. Section 8.7 says what a
  judgment about a term with free variables means.
- Opening a binder with domain A over body b uses `fvar(d, A)` for any d at least `fvb` of the
  binder. This guarantees the variable does not occur in b or A, nor in the type of any variable
  that does. A rule that opens binders of two terms at once, such as `defeq-lam`, takes d at least
  the `fvb` of both.
- Closing a binder abstracts that exact node, matched by identifier, and then requires the
  result's `fvb` to be at most d. The check rejects any other variable at fv-level d or above, so
  two variables can never be merged into one binder.
- Substituted values are always closed with respect to bound variables (`lbr` is zero), enforced
  when a substitution array is built. Substitution therefore never shifts de Bruijn indices, and no
  shifting relation exists in the circuit.

Why freshness is critical: if two nested binders could be opened with the same variable, a body
such as "x = y" would be checked as "x = x". With a definitional-equality check that also opens
binders, this proves statements like "for all x y, x = y".

### 8.6 Structural functions

These are functions on stored terms, defined by recursion on the term. Their facts are memoised and
ordered by identifier, so they need no rank.

| Fact | Definition |
|---|---|
| `Inst(e, sigma, k) = e'` | sigma is an array of n expressions, each with `lbr` zero. Bound variable k + j becomes `sigma[j]` for j below n. k grows by one under each binder. There is no rule for a bound variable at k + n or above, so a fact exists only when `lbr(e)` is at most k + n, and no index is ever lowered. |
| `Abs(e, sigma, d, k) = e'` | the opposite direction. sigma is an array of n free-variable nodes with fv-levels d + n - 1 down to d (innermost binder first). The node `sigma[j]`, matched by identifier, becomes bound variable k + j. k grows by one under each binder. Every other node is unchanged. The caller must check that `fvb(e')` is at most d. |
| `LInst(e, ls) = e'` | replace universe parameter i by `ls[i]` in every level inside e, without normalising. Defined when `lpb(e)` is at most the length of ls. A companion fact does the same on a single level. |
| `LInstS(e, ls) = e'` | the same substitution as Lean's `instantiate_lparams` performs it: a `max` or `imax` node whose children changed is rebuilt through one rule per simplification of the kernel's `mk_max` or `mk_imax`, each a semantic identity (`docs/rules.md` section 3.10). Used only by nested specialization. |
| `Spine(e) = (head, args)` | e is `head` applied to the entries of the array `args` in order, and `head` is not an application. Used in both directions. |
| `OpenTele` | a relation that opens a Pi telescope prefix against an array of fresh or shared locals, relative to an inductive block (rule catalog section 3.9). Closing is `ClosePi` and `CloseLam`. |
| `Occurs(e, block) = bit` | 1 if a constant node for one of the block's inductive slots occurs in e, otherwise 0. A total function: both values are certified. |
| `Digest(e) = digest` | the content digest of section 6.2. `DigestIn(e, block) = digest` is the block-relative variant of section 6.3. It equals `Digest(e)` when `Occurs(e, block)` is 0. |

Each has a shortcut rule driven by an attribute: `Inst` returns e unchanged when `lbr(e)` is at
most k, `Abs` when `fvb(e)` is at most d, `LInst` when `lpb(e)` is zero. These correspond to the
cached flags the C++ kernel uses for the same purpose.

### 8.7 Judgments

| Judgment | Reading |
|---|---|
| `Check(e, T)` | e is well-typed and has type T |
| `Infer(e, T)` | if e is well-typed, T is its type. Arguments are not re-checked. Mirrors the kernel's infer-only mode. |
| `Red(e, e')` | if e is well-typed, e' is well-typed and definitionally equal to e. Head reduction and pinned primitive computation produce this judgment. A primitive rule may certify its operands by definitional equality, as for `Nat.ble`. |
| `DefEq(a, b)` | if a and b are well-typed, they are definitionally equal |
| `LvlLeq(u, v)` | u is at most v under every assignment of universe parameters |

Level equality is `LvlLeq` in both directions.

Five properties of this set matter.

**Subjects have no loose bound variables.** Every term a judgment talks about has `lbr` zero.
Binders are always opened before a rule looks inside, and there is no typing rule for a bound
variable. A rule whose subject is not already covered by a premise carries `lbr = 0` as a side
condition on the stored attribute.

**Meaning on terms with free variables.** Count one variable per pair of fv-level and
recursively represented carried type (decision 94). A term with free variables is read in the context made
of the free variables it reaches, through its own nodes and through the types those variables
carry, ordered by fv-level, each with the type it carries. `Check(e, T)` means: in every such
context that is well-formed, e has type T. The other judgments are read the same way. Typing a
free variable therefore needs no premise. A context is well-formed when every carried type is a
type over the lower variables. Rules establish this where they create a variable, because they
only open a binder whose domain is known, or assumed, to be a type. A declaration is closed, so at
the top level the context is empty and the statement is unconditional.

**Only positive facts are needed.** The kernel asks for weak-head normal forms, but every use is
positive: "the type of f reduces to a pi", "this type reduces to a sort". So `Red` certifies a
reduction sequence and never certifies that a term is stuck. The prover reduces exactly as far as
the rule needs.

**No general transitivity for `DefEq`.** `DefEq` facts are conditional on both sides being
well-typed. The kernel's invariant is that every term it compares is a sub-term or a reduct of a
checked term, which is well-typed by subject reduction. A transitivity rule through a prover-chosen
middle term would break that invariant. Equalities are therefore chained only through `Red`.
(Subject reduction is known to fail in corner cases of Lean's theory. The C++ kernel relies on it
in the same way; vlean inherits that reliance and adds nothing to it.)

**When a conditional fact may be used.** `Infer`, `Red` and `DefEq` facts are conditional on their
subject terms being well-typed. A rule that concludes `Check` may take such a fact as a premise
only about terms it has already shown to be well-typed:

- the subject or the type of a `Check` premise of the same rule;
- a sub-term of such a term, opened with the rule's own fresh variables;
- the result of a `Red` premise that starts from such a term.

In `check-app` below, T is the type of the checked f, P is a reduct of T, A is a sub-term of P, and
A' is the type of the checked a. A rule that concludes a conditional judgment may use conditional
premises about sub-terms and reducts of its own subject, as the kernel's infer-only mode does. The
rule catalog is reviewed against this criterion.

Representative rules, kept here to explain the ideas. The rule catalog `docs/rules.md` is
normative and supersedes them: it has no reflexivity rule (optional premises play that role),
treats `Abs` as a relation, and spells out side conditions omitted here. `@r` is the rank of the
conclusion and `@<r` marks a premise of smaller rank.

```
check-app
  e = app f a
  Check(f, T) @<r      Red(T, P) @<r      P = pi A B
  Check(a, A') @<r     DefEq(A', A) @<r
  Inst(B, [a], 0) = R
  -----------------------------------------------
  Check(e, R) @r

check-lam
  e = lam A b
  Check(A, SA) @<r     Red(SA, sort u) @<r                 A is a type
  x = fvar d A         d >= fvb(e)                         x is fresh
  Inst(b, [x], 0) = b'
  Check(b', B') @<r
  Abs(B', [x], d, 0) = B      fvb(B) <= d                  nothing at level d or above survives
  P = pi A B
  -----------------------------------------------
  Check(e, P) @r

check-const
  e = const c ls                                             c is a slot
  ConstType(c) = (n, t) @q        q < r        length(ls) = n        constant fact, section 8.8
  LInst(t, ls) = T
  -----------------------------------------------
  Check(e, T) @r

red-beta        Red(app (lam A b) a, b[a])
red-delta       Red(const c ls, v[ls])            c a definition with value v, admitted below r
red-head        Red(f, f')  ==>  Red(app f a, app f' a)
red-trans       Red(e, e1), Red(e1, e2)  ==>  Red(e, e2)

defeq-refl      DefEq(a, a)
defeq-red-l     Red(a, a'), DefEq(a', b)  ==>  DefEq(a, b)
defeq-app       DefEq(f, g), DefEq(a, b)  ==>  DefEq(app f a, app g b)
defeq-lam       DefEq(A, A'), DefEq(b[x], b'[x]) with x = fvar d A fresh  ==>  DefEq(lam A b, lam A' b')
defeq-irrel     Infer(a, P), Infer(P, S), Red(S, sort 0), Infer(b, Q), DefEq(P, Q)  ==>  DefEq(a, b)
```

Premises of the form "Red(T, P)" and "DefEq(A', A)" are optional: when the two identifiers are
already equal the rule skips the lookup.

### 8.8 Admitting declarations

**Slots and constant facts.** A slot is a per-batch handle for one declaration. Everything a rule
may know about a constant comes from *constant facts* keyed by the slot, each carrying an admission
rank q:

- `ConstType(slot) = (u, type)`, with u the number of universe parameters;
- `ConstValue(slot) = value`, for definitions;
- for block members, the facts describing inductives, constructors, recursors and recursor rules.

A rule that uses a constant fact of rank q must itself have a rank above q.

Constant facts have exactly two kinds of provider:

- an **import row** (section 8.11), with q = 0;
- an **admission row**, which provides the constant facts of the declaration it admits from the
  same columns, and at the same rank q, as the checks it performs. Its own judgment premises have
  rank below q, so a declaration cannot be used in its own admission.

There is no third provider, so no declaration can be used without being either admitted in this
batch or accounted for in the imports. An admission row also provides `Admitted(slot, ...)`, which
an export row looks up (section 8.11). A declaration that is admitted but not exported is harmless:
it was checked, it just does not appear in the tree.

One rule group per kind:

| Kind | Conditions |
|---|---|
| axiom | the declared type t is closed (`lbr` and `fvb` zero), uses only declared universe parameters (`lpb` at most u), and is a type: `Check(t, S)` and `Red(S, sort l)` for some level l |
| definition, opaque | as axiom; the value is closed and checks at a type definitionally equal to the declared type |
| theorem | as definition; in addition the declared type is a proposition: the S above reduces to `sort 0` |
| quotient | `Eq` has the expected shape; the AIR pins the four type digests computed from the fixed kernel templates |
| inductive block | section 8.9; the stages are separate rows at increasing ranks, each providing the constant facts that become available at that stage |

### 8.9 Inductive types

Admission follows the kernel's stages, each providing facts at increasing admission ranks so that
later stages may use earlier ones and nothing may use itself.

Each staged block reserves a disjoint closed interval of admission ranks. Existing admissions
occupy point intervals. The exact ordered type-slot array identifies the block within its
interval. Only provisional type facts may become available inside the interval. A provisional
fact must require a completed block with the same owner and endpoints. This prevents a definition
or another block from becoming visible between type publication and constructor validation.
Otherwise an intervening definition could hide an occurrence of the block from a syntactic
positivity check. Judgment premises still use the ordinary strict rank ordering.

1. **Types.** Each inductive's type is a telescope of the shared parameters and its indices ending
   in a sort. The types become usable as constants.
2. **Constructors.** Each constructor type checks; its parameters match the block's; each field's
   sort is within the inductive's universe unless the inductive is a proposition; each field is
   strictly positive (`Occurs` is zero, or the field reduces to a telescope ending in an inductive
   of the block applied to the parameters, with no occurrence in the telescope's domains or in the
   index arguments); the result is an inductive of the block applied to the parameters. The
   constructors become usable.
3. **Elimination data.** Whether the recursor may eliminate into any universe; the K-like flag
   (Lean's "K" for `Eq`-like inductives, unrelated to the circuit name K); the structure-like flag.
4. **Recursors.** Motives, minor premises, the recursor type, and one reduction rule per
   constructor are built from the constructor telescopes with the `OpenTele`, `Spine`,
   `ClosePi`, and `CloseLam` relations.
   The member's interface info is the digest of the result.

Mutual blocks fit this scheme directly. Nested inductives are handled as the kernel does: the
prover supplies the auxiliary mutual block and the map between nested applications and auxiliary
types, and the circuit checks the translation in both directions with a term-replacement relation.
The auxiliary block is admitted as an ordinary private family. A specification fold hashes the
original types and constructors into the block address and collects the block's axiom set. A
constant-width seal (`adm-nested-block`) then starts two same-rank publication chains with
fixed-multiplicity links: one step per public recursor (publishing the original type with its
recursor, or an auxiliary recursor) and one step per recursor rule (publishing the original
constructor with its rule). Every published fact therefore lies on a chain that starts and ends
at a valid seal (`docs/rules.md` section 9.3). The seal's completion fact `BlockDone` carries the
kind of seal; the provisional type facts accept either kind and the family member rules only a
family seal. The block's address and member infos are specified in `docs/hashing.md` section 9.
The address depends only on the original declaration, while a recursor's info hashes its
restored type and rules: an equivalent but different universe spelling in a specialized container
yields a different recursor info at the same address, which is sound for any prover and canonical
for the honest one (section 11.13).

All of this is cold-path: inductive declarations are a small fraction of a library. The rules are
numerous but each is a small step over the same stores and structural relations as the hot path.

Principle for derived data: it must be sound for any prover and canonical for an honest one. For
instance, claiming unrestricted elimination must be impossible unless the conditions hold, whereas
claiming a more restricted recursor than allowed is merely a weaker interface.

Conditions that look negative are all positive facts or total functions:

- "Unless the inductive is a proposition": the prover shows either that the field's sort is within
  the inductive's universe, or that the inductive's sort is `sort 0`.
- "No occurrence": `Occurs` is a total function and is certified in both directions.
- Elimination into any universe, the K-like flag, and the structure-like flag each need positive
  evidence, for example `LvlLeq(1, l)` for an inductive that is never a proposition. Not claiming a
  flag needs no evidence and gives a weaker interface.

Open questions 2 and 10 cover what remains to be confirmed here.

### 8.10 Literals and primitives

- **Nat literals.** Arithmetic uses canonical base-2^24 digits. A complete
  addition chain also checks subtraction by solving for the difference.
  Schoolbook products split a digit into two 12-bit halves to bound all field
  equations. Division and modulus certify a quotient and a strictly bounded
  remainder. Gcd checks divisibility and a signed Bezout identity. Power uses
  square-and-multiply. Bitwise operations authenticate all 24 bits and shifts
  authenticate adjacent digits split at the given bit offset. One-digit products
  use one helper row. Section 11.16 gives rule-row costs and section 7.1 of
  `docs/rules.md` gives each relation and its uniqueness argument.
- The pinned v4.36.0 kernel accelerates one unary natural operation, `Nat.succ`.
  Applications of `Nat.log2` reduce through the exported definition.
- **String literals.** A literal of length n expands to `String.ofList` applied to
  a list of n characters. Each `Char.ofNat` argument is the Nat literal for the
  Unicode scalar at that position. The list constructors take universe zero.
  The literal header and each overflow chunk publish the scalar together with its
  position and expression identifier. Equality, iota and projection are the
  three consumers of the ranked expansion fact (section 11.20).
- **Primitive identities.** K pins 25 primitive addresses. Literal typing uses `Nat` and
  `String`; constructor and predicate results use `Nat.zero`, `Nat.succ`,
  `Bool.true`, and `Bool.false`. Binary reductions pin `Nat.add`, `Nat.ble`,
  `Nat.beq`, `Nat.sub`, `Nat.mul`, `Nat.div`, `Nat.mod`, `Nat.gcd`, `Nat.pow`,
  `Nat.land`, `Nat.lor`, `Nat.xor`, `Nat.shiftLeft`, and `Nat.shiftRight`.
  String expansion adds `List.nil`, `List.cons`, `Char`, `Char.ofNat` and `String.ofList`.
  Each arithmetic rule looks up its slot with eight constant address limbs.
  The verifying key binds these identities by construction (decision 22).
  The importer's tests rederive them from the pinned Lean v4.36.0 exports.

The quotient rules bind five additional constant identities, the address of
the canonical Eq block member and the four addresses derived from its quotient
package. Together with the 25 primitives, these give 30 key-bound addresses.

### 8.11 Batch boundary and public values

**Imports.** The import AIR is required and has one row per import occurrence. For a declaration the following bindings apply. A row holds a
core and opens it into address, info digest, and axiom set digest, and opens the info into its
fields. It provides the slot's constant facts with admission rank 0. It binds a digest to a local
expression through a `Digest` fact only where the batch needs the expression: the type when it is
used, a definition's value only if the batch unfolds it, a recursor's rules only if the batch
reduces with them.

The import list is complete by construction, without relying on a bus. (An invalid row passes
the accumulator through unchanged, so valid rows need not come first.) The rows form a chain: a
running hash absorbs the core of each valid row, the step is a transition constraint between
consecutive rows, and the value on the last row is the AIR's public value
`imports`. A row can provide constant facts only if it is valid, and a valid row is always
absorbed.

**Exports.** Admission computes the address, info digest, axiom-set digest, and core. Export
leaves look up these cores by admitted slot at prover-selected indices. The required export
AIR exposes `exports`, the root of the canonical tree over those indices. The circuit
certifies an admitted core at each position. The certificate trace uses the supplied export
order. A trace can reorder exports. Each selected admitted slot occurs exactly once. Distinct slots can admit the same
declaration and therefore export equal core values (decision 54).
Separate judgment openings can repeat a judgment core. Link uses the committed order.

**Public values.** In this backend public values belong to individual AIRs. Both AIRs below
are registered as required.

| Value | Exposed by | Meaning |
|---|---|---|
| `imports` | import AIR | chained digest of the imported cores, in row order |
| `exports` | export tree AIR | Merkle root over the exported cores |

With judgment entries, one gated row in the same occurrence chain binds the
complete local judgment opening and provides precisely its tagged bus message
at rank zero. A judgment export selects a local positive-rank provider by its
complete message and computes the corresponding core (section 8.14). Each numbered
export position selects exactly one kind. There are still two public digests.

The kernel proof states that validity of the exhibited triples in `imports`
implies validity of the exhibited triples under `exports`. Section 7.2’s “valid core”
uses this meaning (Appendix C). A rank-zero judgment supplies the same catalog
premise as a local provider. Substituting its assumed finite derivation gives
a finite derivation of each admission, with local slot witnesses as in
§8.14.3. The induction there gives declaration validity. K's statement has
no tree positions.

### 8.12 AIR budget

Budgets per kernel proof under the app preset:

- at most 100 AIRs and 30,000 columns in total;
- at most 2^24 rows per AIR; a hot table that needs more is split into identical copies, which the
  multi-provider design allows directly;
- the sum over AIRs of interactions per row times height below p, about 2.0 x 10^9. At around ten
  interactions per row this is about 2 x 10^8 rows, well before the cell limit of 3.4 x 10^10 is
  reached. **Interactions per row are the quantity to minimise.**

K registers 224 AIRs, 32 below the recursion verifier's 256-child-AIR limit (section 8.13), and
so exceeds the preset's 100-AIR assumption. Key generation therefore computes the soundness level
of the actual verifying key and requires at least 100 bits; the current VK-specific estimates are
in section 10.21, and section 10.25 gives the trace ceilings.

### 8.13 Selector groups of row-local rule AIRs

`VerifierSubCircuit` refuses a child verifying key with more than 256 AIRs (section 10.2). With
one AIR per rule, K had 313 AIRs (section 14, question 17). K therefore compiles the cold-path
rule AIRs into **selector groups**: n member AIRs become one AIR in which every row belongs to at
most one member. Every other AIR is unchanged.

**Member form.** Every AIR of K other than the range table and Poseidon2 is a `Spec`: a list of
columns; constraints `gate * (left * right - target) = 0` in which the four operands are affine
combinations of cells (so each constraint has degree at most 3); and interactions whose message
fields are affine. An interaction is a lookup (`count_weight` 1, count constrained boolean by the
AIR), a provider (`count_weight` 0, count minus a free multiplicity column `mult` with
`(1 - active) * mult = 0`), or a fixed provider (a boolean count on a permutation bus). Column 0
is the validity flag `valid`.

**Row-local members only.** A member may not read another row: no next-row cell anywhere (in
constraints, interactions, or witness columns), no first-row, last-row, or transition constraint,
and no public values (which also excludes the required AIRs). Group construction refuses any other
member. The stores, hash chains, name tables, `admission-span`, axiom-set openings, and the
required `imports` and `exports` AIRs are not row-local and stay standalone.

**Layout.** A group of members `M_0 .. M_{n-1}` has, in order:

1. selectors `sel_0 .. sel_{n-1}`; the `valid` column of `M_i` is `sel_i`;
2. a shared pool of width `max_i` (columns of `M_i` other than `valid` and multiplicity columns);
   the k-th such column of every member is pool column k;
3. one dedicated column per provider multiplicity of every member;
4. auxiliary product slots `q_0 .. q_{a-1}`, where `a` is the largest number of auxiliary
   products of one member (below); slot j holds the j-th product of whichever member owns the
   row.

**Group constraints**, on every row:

- `sel_i * (sel_i - 1) = 0` for every i, and `S * (S - 1) = 0` with `S = sum_i sel_i`. Since
  n < p, at most one selector is set. (A row with two selectors would have to satisfy both
  members' complete constraint sets over the same columns, so the second constraint is not
  needed for soundness; it gives every row a single meaning.)
- `(1 - sel_i) * m = 0` for every multiplicity column m of member i.

**Member constraints.** For a member constraint `gate * (left * right - target)`, write `x'` for
the operand `x` with `valid` replaced by the constant 1 and every other column moved to its
group column. Then:

1. If `gate'` is the constant zero the constraint is dropped. It constrains only rows with
   `valid = 0`, so it is dropped only if it is the multiplicity guard of one of the member's own
   providers: its gate is `k * (1 - valid)` with `k != 0`, its left operand is the bare
   multiplicity column that is the count of one of the member's `Provider` interactions, its
   right operand is the constant 1, and its target the constant 0 (`(1 - valid) * mult = 0`).
   The group constraint `(1 - sel_i) * mult = 0` replaces it. Group construction refuses any
   other constraint whose gate vanishes at `valid = 1`.
   A constraint is also dropped when all four of `gate'`, `left'`, `right'`, `target'` are
   constants and `gate' * (left' * right' - target')` is zero, i.e. it is identically zero once
   `valid = 1` (for example `valid * (valid - 1) = 0`); no constraint with a non-constant operand
   is ever eliminated.
2. If `gate'`, `left'`, or `right'` is constant, the group asserts
   `sel_i * gate' * (left' * right' - target') = 0`, of degree `1 + 0 + 2` or `1 + 1 + 1`.
3. Otherwise (a non-constant gate over a genuine product, degree 4 once multiplied by `sel_i`),
   the product moves to an auxiliary slot q: `sel_i * (left' * right' - q) = 0` and
   `sel_i * gate' * (q - target') = 0`, both of degree 3. Equal unordered pairs
   `(left', right')` of one member share a slot. A product may not read a multiplicity column,
   because the prover fills multiplicities after the products (checked at construction).

Every surviving member constraint is thus multiplied by its member's selector. The dropped ones
(case 1 and the identically-zero constraints) hold on every row with `sel_i = 1`, and the
silent-padding check below makes them irrelevant on the member's other rows. Product slots can be
shared between members for that reason: a slot is constrained only on rows of the member using
it. Sharing auxiliary *gate* columns `a = sel_i * gate'` between members instead, with
`a * (left' * right' - target')` and no selector, would evaluate member X's constraint on member
Y's rows with Y's gate value in the shared slot and so reject honest traces; without sharing, it
costs one column per distinct gate of every member instead of the maximum over members.

**Interactions.** Every member interaction stays a separate interaction of the group; there is
no sharing of interaction slots between members. Messages are `message'` (degree 1).

- Lookups and fixed providers count `sel_i * count'` (degree at most 2), or `k * sel_i` when
  `count'` is the constant k (the usual case `count = valid` gives `sel_i`). `count'` is boolean
  on member rows by the member's own boolean constraint, and the count is zero on every other
  row, so section 8.2, condition 1 holds.
- Providers keep the count minus a dedicated multiplicity column, with `count_weight` 0
  (condition 2). A non-zero multiplicity forces `sel_i = 1` through `(1 - sel_i) * m = 0`, and
  on that row every constraint of the member holds (condition 3, with `sel_i` as the member's
  validity flag).

All constraints have degree at most 3 and all interaction expressions at most 2; keygen checks
the limit of 3 (section 12, item 14).

**Silent-padding precondition.** A group is exactly as sound as its standalone members only if
each member admits a padding row: a row with `valid = 0` that satisfies all the member's
constraints and gives every one of its interactions a zero count. Then a standalone trace of the
member may contain any number of silent rows besides its valid rows, just as a group may contain
rows of other members and unselected rows; without it a standalone AIR could force something (for
example its row count, or a property of its invalid rows through a dropped constraint) that the
group does not. Group construction checks it for every member: the member's witness of an empty
input, which is exactly what a standalone trace of the member is padded with, must have
`valid = 0`, satisfy every standalone constraint, and give every interaction a zero count.

**Soundness invariant.** On a row with `sel_i = 1`, the other selectors are zero, every
constraint of member i holds over the row exactly as in the standalone AIR on a row with
`valid = 1` (case 3 because `q = left' * right'`, case 1 because the dropped constraint vanishes
at `valid = 1`), and member i's interactions have the messages and counts that the standalone AIR
has on such a row. Every other member's constraints are multiplied by zero, its counts are zero,
and its multiplicities are zero. On a row with no selector set, no member constrains the shared
pool or the product slots, which are free, but every dedicated provider multiplicity is
constrained to zero by `(1 - sel_i) * mult = 0`, so every count is zero. So the bus
contributions of a group trace are exactly those of a set of valid rows of the standalone member
AIRs. Because members are row-local, whether a row is a valid row of its standalone AIR depends
on that row only. Every argument of sections 8.2 and 8.3 about a rule AIR is an argument about
its valid rows and their bus contributions, so it holds unchanged for grouped rules. A group
grants no freedom the standalone AIRs lack: a standalone row with `valid = 0` contributes nothing
either.

**Witness.** The multiplicity filler assigns a looked-up count to a provider of member i only on
rows with `sel_i = 1`, because elsewhere the provider's message is read from another member's
columns and could coincide with a looked-up message. This protects completeness only: the filler
is untrusted, and a count it put on the wrong row would be refused by the group's constraints.

**Which rules are grouped.** A group row carries the interactions of all members, so a group's
LogUp cost per row is the sum over its members, not the maximum, and every row of an active group
pays the group's full interaction width. Groups therefore hold the cold path: inductive admission
(including nested inductives), its structural helpers, the direct-admission AIRs, the
block-relative digest AIRs, quotients, Strings, level simplification, and natural-number
arithmetic. The hot base calculus stays one AIR per rule: stores, expression and level digests,
`inst-*`, `abs-*`, `linst*`, `get-*`, `spine-*`, the level rules, `check-*`, `infer-*`, the base
`red-*` and `defeq-*` rules, the original iota, projection and structure eta rules, and the
admission rules of axioms, definitions, theorems, and opaque constants.

A group is active in a batch exactly when the batch's certificate has a row of one of its
members. Buses that standalone rules outside admission consume but only group members provide
would activate a group in batches that admit no inductive. Their providers are kept in small
dedicated groups: `concat-*`, `apps-*` and `ctor-parent` (consumed by recursor reduction,
projection, and structure and unit eta) form `group-reduction-helpers`, and `nat-add-*`
(consumed by `red-nat-add`) forms `group-nat-add`. Every other bus that a standalone rule
consumes and a group member provides also has a standalone provider, so it activates a group only
in a batch that admits an inductive. A test recomputes this from the AIRs' interactions.

**Interaction capacity.** The total across active AIRs of interaction slots times effective
height must be below p = 2,013,265,921 (sections 8.12 and 12.1), so an AIR with n interactions
has at most floor((p−1)/n) rows even before accounting for other tables. The widest group,
`group-natural-product` (948 interactions), is thereby limited to a power-of-two height of 2^21,
and the widest quotient, String and literal tables to 2^22 or 2^23, all below the 2^24 height
ceiling. The backend includes the global and per-bus bounds in its key and checks the height
inequalities in the verifier (section 10.2).

### 8.14 Judgment entries

Judgment entries split one rule derivation across batches. The rules check the
same premises in the same way whether the provider was local or imported.
Decision 95 defines validity by derivability in the existing catalog. The
owner's criterion is “As a general principle: this should be equivalent of
checking the whole term in one batch if we had enough room”.

A kernel proof may discharge a premise of another kernel proof. For example,
one batch derives a long `DefEq(a,b)` and exports it. The batch checking the
application then needs the two operands and an authenticated import. Only the
batch admitting the declaration makes its interface available to dependents.

**Evidence.** The census cut at Check, Infer, Red, DefEq and LvlLeq (including
the catalog's two natural offsets); LvlEqA and internal helpers remain local.
In twelve saved theorem certificates (eight Init, four Mathlib), all twelve fit
a quarter of their original modeled row cost, with median total work 1.95×
(range 1.31–2.33×), in a unit-weight row model. Adding Inst gave no extra fits.
[Certificate measurements](docs/reports/judgment-census/twelve-certificates.md).
[Coverage and limitations](docs/reports/judgment-census/coverage.md).

**Open terms and identity (decision 94).** Each store node denotes the term it
represents structurally. An identifier selects a row and carries no meaning of
its own. fvar(d,A) is the variable with fv-level d and the recursively
represented type A, so fvar(3,5) and fvar(3,9) denote one variable when rows 5
and 9 represent the same type. Syntactic equality uses the positional
parameters and addressed declarations of section 6; convertible but
differently encoded types can distinguish variables. Determine the keys before
interpreting universe parameters. Assign one context entry to each distinct
key in the transitive support, including carried types, in order of fv-level,
quantifying over every order within ties. lbr(A)=0 and fvb(A)≤d put every
dependency strictly earlier. We quantify only over the reached support and
allow arbitrary well-formed extensions. No context data or uniqueness check is
added to K. For example the reduction of (λ z. x) x to x may use different
local ids for the two occurrences of x; they still denote one variable. An id
match always suffices for term equality; a missed match by id can cost a
derivation. `docs/rules.md` sections 4 and 4.1 give the context reading, the
transport argument and the family-by-family treatment of exact-id `Contains`.
The soundness argument interprets conditional rules directly in this context:
identifying variables can make a formerly ill-typed subject well-typed, so
substitution into the old conditional statement alone would not suffice.

**Encoding.** `docs/hashing.md` section 4.1 is normative for the open operand
digests and the fact address, info, axioms and core. Judgments use a separate
OpenExprHash relation. EXPR_FVAR provides only on that bus. Ordinary ExprHash
and BlockHash have no fvar provider, including under recursion, and an open
digest is never bridged back to the closed buses.

**Binding and scope.** For every constant or projection owner reached through
either operand, including a local's type, bind the slot and address to an
authenticated public declaration. On import require a declaration import for
that slot at rank zero. Interpret the address closure in 5.2, including whole
blocks of reached members, reached quotient packages, and the pinned primitive
interfaces actually used by rules even when absent from a result. Extensions
preserve the typing and computation rules of this closure. On export permit
such an import or a completed public admission of the slot, whether or not
selected for export, at a rank strictly below the exported judgment's provider
rank. The cutter may raise a provider rank consistently with its consumers or
move the piece after the declaration. This ordering also applies when the
deriving rule inspects only constant syntax. An address supplied without an
import or completed admission, block-relative self references and private
nested copies cannot supply this binding. To keep the scope check simple, K
forbids any judgment boundary in a batch that admits an inductive block,
including direct and nested blocks. The exclusion is enforced on constrained
batch data shared by all relevant providers, including seals, independently of
planner flags. Quotient admission (rules section 9.4) uses fixed public package
members and point admissions, with no staged private types, so the block
exclusion does not apply to it. A batch may use imported inductives. No rule
concluding a judgment can treat an imported conditional result as proof of its
antecedent. Premise typing and support obligations are those in 8.7 and 5.1.

**Equivalence and its limits.** In the soundness direction, substitute the
derivations along a finite chain from E. The resulting unbounded catalog
derivation admits the same declaration with the same address, info and axiom
set. The type, value, chosen declaration interfaces and attributed axiom sets
in the admitting piece are unchanged by substitution. The junction in
§8.14.3 is on equal typed openings; the unbounded derivation may retain
distinct local witnesses for one address. Literal reassembly of arbitrary
stores into an executable single-store certificate requires compatible
interfaces or a further representation argument; section 14 question 24
records that question for independently produced pieces.

In the completeness direction a cut of a provider of any of the five kinds
in an existing derivation can reproduce the same admission. Copy its
prerequisites, export its conclusion and use that exact premise on the other
side. Duplicate shared prerequisites as necessary. Retain block admissions
whole and keep the complete type and value at admission. Enforcing slot
availability may require moving the cut or raising ranks. Register every
needed declaration before use. Fixed rank widths, indivisible operations,
store capacity, recorder limits and the cost of duplication or publication
bound feasible plans. The theorem concerns the unbounded catalog; actual
fit and replay are separate gates.

**Composition.** In the common interpretation of 5.2, perform rank induction
inside K, starting with both kinds of rank-zero assumption. At the last step
of a judgment export, the witnessed bus lookup supplies the local derivation
and the opening binds its conclusion. For a conflicting import interpretation,
compare both typed openings, including all recursively opened operands, under
the structured binding assumption of 7.4(c), extended to the new tags. In the
Link case of 7.4 a challenged invalid export gives an invalid import candidate
with an opening to that link's *before* root. For Replace follow the two child
implications in composition order. For Rearrange extend the retained item's
opening to its input. Thus two pieces with mutually assumed conclusions cannot
establish either from E merely by listing one another as providers. The argument
uses the well-founded extracted proof graph and typed openings, including for
subtree replacement. It does not assume monotonically growing or unique roots.
An arbitrary before root gives only the conditional implication of 7.2.
L still opens all three CORE absorptions. L and J need no new accumulator rules
or AIR logic. Under the one-K-key policy of decision 82, proofs made with a K
key that predates judgment entries cannot be children in a tree with the
current key; declaration addresses remain reusable.

**Axioms.** A judgment supplies a checking rule premise, never a term that
can occupy the value field. In particular importing `Check(p,P)` still
requires the actual expression p. The admitting row holds the complete closed
type and, for a definition, theorem or opaque constant, the complete value.
K must bind the axiom attribute of every referenced constant slot to its
selected declaration import or admission, including in any material checked
wholly by judgment import. Their ordinary attribute walks see each such occurrence and obtain its
bound from an authenticated declaration slot, independently of who proved its
typing. This includes constants referenced only by a theorem proof, which its
address omits. At a reference to an opaque theorem the selected declaration
core already bounds a witnessing proof of that statement. Reduction uses the
sound interface for the same addressed constants. Intermediate witnesses used
to justify conversion supply no term constant to the declaration. Consequently
the union of 6.4 (and the axiom itself for an axiom) still bounds the stored
declaration. The judgment core's third field is a fixed encoding convention,
not an assertion of axiom-free inhabitation. Never accept a judgment leaf as
evidence of a constant's axiom bound. A later design admitting only a digest of
a value or lazily opening a subtree must authenticate an axiom bound for the
unopened material before using this argument.

**Cutting.** Start with a recorded derivation or report its recorder limit.
Choose cuts only at the five allowed facts. Traverse from the admission and
each selected fact to include every premise down to another cut. Copy shared
dependencies or coalesce pieces. Schedule producers before consumers in the
resulting DAG, renumber stores with their downward closures, share structurally
equal expression rows where compatible with the original binder witnesses,
preserve each local’s level, carried-type structure and the within-piece id
sharing used by Abs, and recompute ranks, slot bindings, boundary hashes and
import order. A piece is an ordinary replayable certificate. Its exported
judgments must have local positive-rank providers; this export policy gives the
cutter a local provider to identify (an identity implication would itself be
sound). The admitting piece retains the whole declaration, all axiom attributes
and every admission premise (local or imported). Cost accounts for duplicated
store nodes, complete boundary witnesses, hashing on both sides, padded AIR
cells and memory reserve as well as row count. Replay and recost each packed
piece, split or repack on excess, and report an indivisible unit if no feasible
cut is found; a failed greedy search is not a lower bound. A huge single
substitution, a huge term that must be resident, recorder deadlines,
indivisible inductive admissions, missing rules and fixed field or path widths
remain limits.

**Publication.** Keep temporary judgment leaves reachable while any later
piece imports them. After the last use and declaration admission, use Rearrange
to select the retained public declaration leaves or judgment-free subtrees,
authenticate each to the old root and compose the resulting proof. Omitted
items impose no new claim. A proof of the pruned root still traces every
retained challenge back through the original admissions, including their
judgment imports. At the section 7.8 plan boundary, each occurrence is a
discriminated union: Declaration retains its existing entry record; Judgment
records kind, left and right digests, kl, kr, the computed triple and a
reference to the piece certificate and boundary index that opens those
operands. Imports additionally carry before-tree paths. Bind the tagged records
back to their certificate occurrences and recompute each mixed batch root in
order. A mixed batch remains legal; expand it to its retained subtrees or
leaves at pruning. A strict manifest may use a whole-batch token only if its
expansion is declaration-only. If the rearrangement exceeds budget, prune
smaller subtrees with composable local proofs or prune earlier in stages,
checking the actual input paths and fit at every step; report a planning
failure if no layout fits. Publish the retained declaration layout in the
manifest. For strict Init verify E as before root and reconstruct the *whole*
after root from a complete declaration-only layout, checking a
declaration-tagged interface opening under 6.3 at each leaf and binding it to
its CORE. Reject a judgment, an opaque unexpanded subtree, an unknown kind, or
a relabeled digest in this check. A single theorem path proves membership
only. For a recomputed before root the native policy likewise accepts only
explicitly interpreted declaration triples, with the whole assumption tree
checked as in 7.6. A judgment encountered in either publication check is an
error. Intermediate proof verification can authenticate mixed roots and compose
them without accepting judgment assumptions from the publisher. Legacy
declaration-only manifests can obtain the required typed openings from the
verifier's declaration inputs.

#### 8.14.1 Conditional projection: why validity is derivability

A pointwise semantic predicate (a judgment is valid if its reading holds at
every assignment) does not imply the batch statement for an arbitrary before
root. Let u be a universe parameter and take the closed expression
F(u) = Nonempty.{1} (Sort u). Nonempty.{1} expects a type in Sort 1. Its
argument has type Sort (u+1), so F(u) is well-typed only at assignments making
u zero. At those assignments F(u) has type Sort 0. Thus Infer(F(u), Sort u)
satisfies the pointwise predicate, including its support and environment
conditions. Only genuine imported declarations are needed.

Take x = fvar(0,F(u)). Check-fvar supplies Check(x,F(u)). In the catalog's
proj-result-data, the imported Infer supplies Sort u directly. A parameter's
normalizes-to-zero flag is false. The constructor cursor consumes the one
parameter and selects the first field, of type Sort u. Check-proj can
therefore conclude Check(proj(Nonempty,0,x), Sort u). At u = 0 the context
x : Nonempty Prop is well-formed. This projection would extract a proposition
from a proof. Its field type Prop has type Type, so the kernel rejects it
(Lean v4.36.0 reports `(kernel) invalid projection` at u = 0).
The same distinction between “not identically zero” and “positive under
this assignment” must be accounted for wherever a rule selects that branch.

Decision 95 therefore defines judgment validity as derivability.
The conditional piece may use the assumption. No derivation from the genuine
Nonempty interface supplies this Infer: infer-app returns Prop, and infer-check
would require the impossible universal comparison u+1 ≤ 1. Consequently no
chain from the empty root can discharge that leaf. The eta-data branch uses
the same negative zero test and has the same resolution. Neither consuming
rule distinguishes how its premise was supplied.

#### 8.14.2 An unsplit reduction under universe specialization

The table in rules §4 includes directed head reachability in the meaning of
Red. That clause fails under the numeric assignments of §5.1 even for an
ordinary derivation with only declaration imports. Let x : PUnit.{u} and set

```lean
def G1UnitWitness (x : PUnit.{u}) : PUnit.rec (motive := fun _ => Type) Nat x := (0 : Nat)
```

Lean v4.36.0 accepts this definition and native replay accepts its
certificate. Write e for the recursor application in the displayed type. With
u symbolic, Infer on PUnit.{u} returns Sort u. Its level has zero flag false.
EtaData holds, the field list is empty, and EtaMajor relates x to
PUnit.unit.{u}. The recursor's ordinary rule for that constructor selects its
minor Nat, and eta-data, eta-major, red-iota-eta and red-trans at increasing
ranks conclude Red(e, Nat). Every premise is local or comes from the genuine
PUnit and other declaration interfaces.

Specialize to u = 0, retaining an arbitrary local x : PUnit.{0}. The pinned
kernel type-checks e at both levels. Its Kernel.whnf returns Nat at the
symbolic level and the original application at zero. PUnit.rec has K flag
false in both instances. The major x has no head step, the recursor and
its partially applied prefixes cannot delta-reduce, and x is neither a
constructor nor a literal. At zero the family is a proposition, excluding
EtaData. Thus no catalog head step starts from the specialized e. This
rules out any head sequence to Nat independently of the kernel's search
strategy. The well-typed endpoints are still definitionally equal by proof
irrelevance on PUnit.{0}, congruence and the constructor equation. The
finding concerns the operational clause of Red. It supplies no false
typing conclusion or invalid declaration.

#### 8.14.3 Junction of derivations and alternatives considered

**Derivability (decision 95).** Define validity relative to the tree's pinned
catalog, one key per tree (row 82). In the common environment there must exist
a finite well-founded derivation of the opened judgment. Its basis consists of
valid declaration interfaces supporting its constant facts, including the
transitive block, quotient, recursor and pinned primitive dependencies
actually used. Syntax that inspects an address also requires the eligible
operand basis of §8.14. Existential choice of a basis makes validity a
property of the opening even when two derivations use different primitives.

At a junction identify the represented terms and levels under the structured
binding assumption, mapping each local to the same structural variable in
both interpretations. Take one parameter count covering the finite derivation
and all carried types. Retain each side's slot witnesses. Two valid
interfaces or axiom upper bounds for the same address can differ. For nested
recursors the level-equivalence lemma for LInstS in docs/rules.md §3.10
identifies the restored interface types up to definitional equality. Ordinary
declaration import already uses this lemma across batches. The common
environment gives the constant one type up to that equality. An abstract proof can therefore
substitute a producer derivation at the consumer's leaf without requiring a
literal merger of slot rows. Local id witnesses and binder checks stay in
the piece where the rule was applied. Rank bounds constrain the pieces.
The substituted tree needs only well-foundedness and can share subderivations.
Memoisation has no logical force. Reached local point admissions supply
declaration facts only after completion. A sealed block can supply public
members as declaration assumptions. The block exclusion keeps provisional
types and same-rank private machinery away from judgment junctions.

For an arbitrary before root, take one such derivation for each assumed
judgment and substitute it at its uses. From E the graph induction and the
typed openings of §7.4 justify the assumptions. Declaration admissions still
need the catalog's parametric typing and conversion argument, including typed
DefEq and structural support inclusion. The operational observation in
§8.14.2 bounds the corollary one can claim for Red. A proof that a catalog
step occurred at the original symbolic parameters does not give a directed
step at each specialization. Typed conversion has its own substitution
argument and existing metatheoretic assumptions. Nothing here establishes a
new proof of lean4lean's admitted lemmas.

**Catalog induction with local slot witnesses.** Fix a common interpretation
of the valid basis and proceed upwards in the substituted tree. Each leaf
supplies the facts of its chosen interface and valid axiom bound. At a
junction the producer's judgment has the same kind, offsets, represented
operands and structural locals as the consumer's premise. The induction
hypothesis therefore applies at precisely the consumer's symbolic parameter
interpretation. An ordinary node uses its own checked local store, its
structural premises and these hypotheses. The catalog's per-rule argument
gives its conclusion. An admission still checks its own type, complete value
and axiom union using its own slots. These facts establish the three clauses
of declaration validity. This is a semantic induction on a finite catalog
derivation; it uses no global functional map from addresses to slot records.

**Single-store realization.** For cuts of one recorded derivation the
original certificate is such a realization. More generally, at junctions
where slot witnesses needed for the same syntax agree, rename the slots
and translate syntax bottom-up. Share a variable with the same structural
key at each positive id equality forced by the rules. Optional premises
made redundant by an equality may be omitted. Abs already checks that a
successfully closed subject has no remaining occurrence at or above the
binder level. Keep exclusions and negative membership checks inside their
original, uncut block admissions. Recompute attributes in the chosen store,
retaining the admitting piece's dependency bounds, and place consumers after
the producers in rank order. The new edges can then be ordinary local
premises. A native experiment glued a producer and consumer with disjoint
expression, level, array, slot and axiom-set ids, raising consumer ranks and
replaying red-delta from a producer slot through a different consumer slot.

Decision 52 permits two restored nested-recursor interfaces at the same
address, with different but equivalent universe spellings. Suppose the
producer obtains a check-const premise from the first interface and the
consumer obtains another check-const premise for the same expression id
from the second. Literal substitution can require one slot to carry two
different type ids. Keeping separate slots loses the required id match.
This obstructs direct splicing. No counterexample to the existence of
another ordinary certificate for the final declaration core is known here.
The missing argument would have to transport the necessary typing,
directed reduction and equality premises across the different interfaces,
preserving the admitting piece's axiom bound. The abstract induction above
does not establish that stronger representation theorem. The cutter
starts from a single recorded derivation and has its original slot witnesses.

**Rejected alternatives.** Keeping the numeric (pointwise) validity predicate
(R2) requires justification of a data branch at every assignment at which it
is used; requiring a universally positive level at proj-result-data,
proj-cursor-field, eta-data and its consumers eta-major and red-iota-eta is a
conservative option, but it excludes the valid symbolic use of §8.14.2, and
R2 would also need a route from pointwise typing to a declaration judgment at
a symbolic parameter count. Generic semantic validity (R3) interprets each
conditional judgment in well-formed telescopes at a fixed symbolic parameter
count; a consumer must preserve that positional interpretation. Under R3 the
Nonempty data-projection and eta examples both have an empty set of eligible
generic contexts, and R3 would compose by semantic implication, using the
data-owner lemma in rules §6.2, without a syntactic gluing theorem. R1
(derivability) additionally excludes nonderivable assumptions; its junction
must preserve Contains, loop equality, type inequality and block Member tests
in their own local witnesses, since arbitrary quotienting of store ids could
change their answers. Neither licenses instantiation of a judgment boundary,
numeric level comparison retains its universal quantifier under both, and both
require the generic catalog metatheory. Decision 95 selects R1.

#### 8.14.5 Judgment occurrences in K

The required import AIR selects one branch for each live fold step. An
expression or level judgment opening receives exactly one lookup on
`(remaining,core)` at fixed multiplicity one. Live positions are distinct.
Only that opening can provide the named judgment at rank zero. A declaration
step instead looks up its checked declaration opening. Each imported slot
row contributes exactly one occurrence to the declaration branch. Repeated
judgments may use separate positions. A declaration export consumes a
single-use occurrence of its selected admitted slot. A judgment leaf instead
looks up `(index,core)` from an opening that consumed the exact positive-rank
local provider. An unused export opening supplies no fact. Import/export
order, the two eight-limb public values, the Link leaf checks and the Join
rules are those of §7.

The AIR identity fixes the kind and direction. Expression kinds use literal
zero offsets and require zero loose bounds on both endpoints. LvlLeq uses
ordinary level digests and two independently range-checked offsets. The rule
AIRs consume their original local tuples. The block exclusion is enforced
through a batch mode: every judgment opening looks up mode one from the single
valid row of the required exports AIR, and every admitted inductive,
constructor or recursor slot and both staged seal AIRs require mode zero. This
covers orphan seals, helpers requiring completion, direct blocks and private
nested copies. The slot condition applies only to admitted members. Quotient
point admissions retain their existing checks.

An OpenExprHash record contains the node id, a slot-rank bound and eight digest
limbs. Each child bound is at most the parent bound, including the carried type
child of a free variable. A constant or projection additionally reads its
authenticated slot rank and address. An import demands a root bound of zero.
An export at rank q demands a bound at most q−1. All bounds are 28-bit
naturals. The witness chooses the maximum reached rank and shares a node
across occurrences with different thresholds. An admitted public slot need not
be selected for export in the producing piece; the consuming piece needs the
matching declaration available for import. Only BVAR, SORT, NAT and STR leaves
consume a closed expression digest, with a checked zero free-variable bound.
Open traversal continues through every compound node, even a closed one, so
the public-slot checks cover every closed subtree. No closed derivation
consumes an open record. Level and level-array digest relations retain their
existing schemas.

Neither replay nor K computes support sets (decision 98). For derivations from
valid declarations, result support inclusion follows from the catalog
induction in rules §4. An arbitrary conditional piece can assume an
underivable Check and use infer-check to export its corresponding Infer; Link
must discharge the Check before a composition from E can use the result. Each
declaration still walks the axiom attributes of its complete stored terms.

## 9. The rule DSL

No rule DSL exists: the rule catalog `docs/rules.md` is a paper document, and the AIRs and the
reference checker are written by hand against it (decision 11 records the intention). The
intended DSL would state each rule once and generate its AIR, trace generation, the reference
checker and the catalog, and would enforce the conventions of sections 8.1 to 8.3 mechanically.

## 10. Recursion and aggregation

Three circuits, all on BabyBear with Poseidon2. The link and the join implement the three rules
of section 7.3; both expose the two public roots `before` and `after` of section 7.2. A tree of
proofs is closed when `before` is the empty tree `E` and `after` is the published root R.

| Layer | Verifies | Own logic | Public values |
|---|---|---|---|
| Kernel K | nothing | section 8 | `imports`, `exports` |
| Link | one K proof, with `VerifierSubCircuit` for K's verifying key | rebuilds the import list and export tree from witness cores and checks them against K's public values; opens every import leaf to `before`; hangs the export leaves at an anchor to obtain `after` (section 10.10) | `before`, `after`, verifying-key commitments |
| Join | one or two proofs under one child key (link, join-over-links or recursive join) | Replace: a path takes the right child's `before` to the left child's `after`, and the same path takes its `after` to the output. Or Rearrange: the output is rebuilt from subtrees of the child's `after`. Each child's actual cache and pre-hash are checked against its key profile (section 10.11). | `before`, `after`, verifying-key commitments, layer flag, saturated depth |

### 10.1 How OpenVM's layers recognise their children

vlean copies this pattern. It was read from `openvm-continuations` and `openvm-verify-stark-host`
at the pinned commit (Appendix D).

- Every aggregation layer has the same list of AIRs, cached traces, and public values. What
  differs between layers is the constraint DAG of the child, and that enters as a cached trace.
  This is what lets one verifying key verify children of more than one kind.
- A proof exposes, for each kind of key below it, a pair: the commitment of the cached DAG trace
  and a pre-hash of the child verifying key. A pair is set by the first layer that verifies that
  kind of child and is propagated unchanged above it. Pairs not yet set are zero.
- A ternary layer flag and a recursion depth say which layer produced a proof. The parent reads
  them from the child's public values and uses them to decide which pair must equal its own cached
  commitment. The depth is range-checked; OpenVM allows 2^8.
- The backend's verifier does not pin cached commitments by itself, which is why the aggregation
  AIRs compare them and the final verifier compares the propagated pairs with expected constants.
- OpenVM needs four circuits before the key repeats: app, leaf, internal-for-leaf, and
  internal-recursive. The last one verifies both internal-for-leaf and internal-recursive proofs.

### 10.2 What this means for vlean

K plays the app role and link plays the leaf role. Join plays the internal roles: one key for joins
directly above link proofs (join-for-link, J0) and one for all higher joins (recursive join, J), as
in OpenVM. The stack spike confirmed the two-key construction (section 10.3). Section 10.11
specifies the join layout.

Known constraints:

- J0 verifies the 47-AIR link. J verifies either join kind using one child frame and one
  cached DAG per node. Both join keys therefore have the same 45-AIR frame, including
  cached-trace and public-value layouts. Key generation must reproduce the recursive VK,
  including its pre-hash, when rebuilt over itself (section 10.11). A required AIR exposes the
  layer flag (section 12, item 3).
- A child may have at most 256 AIRs. K has 224, including the grouped cold-path rules and judgment boundary AIRs (sections 8.13 and 10.21).
- The recursion circuit enforces one bound on its child: the sum over AIRs of interactions per row
  times max(height, 2^l_skip) is below `max_interaction_count`. At construction it panics on any
  child key with a height constraint this bound does not imply. Every per-bus constraint of K is
  implied as long as no interaction has a `count_weight` above 1, which section 8.2 guarantees.
- The SDK's leaf and internal presets assume at most 50 AIRs. `VerifierSubCircuit<2>` has 39,
  and the aggregation frame around it has 42, which leaves 8 for vlean's own link and join
  logic, unless vlean derives its own parameters with the backend's soundness calculator.

Reuse from OpenVM:

- `VerifierSubCircuit` verifies the child proofs. It delivers the child's public values on its
  `PublicValuesBus`, which our aggregation AIRs receive. This is the same hook `VmPvsAir` uses.
- The Poseidon2 AIR of the recursion circuit serves the link and join logic through its
  `Poseidon2CompressBus`; our AIRs pass their compression inputs to the sub-circuit's trace
  generator as external data. The Merkle sub-AIRs of `openvm-continuations` do not fit vlean's tree
  (section 10.3, item 8).
- The link uses `VerifierPvsAir` unchanged as its AIR 0. The joins replace it with their own key
  AIR (section 10.11), because the stock AIR requires equal child depths (section 10.3, item 4)
  and counts the depth.
- Layer parameters are the SDK's leaf and internal presets.

The final proof is a join proof. The native verifier uses the locally generated join VK selected
by flag and depth, which authenticates the root pre-hash. It checks the actual root cache,
compares all propagated and unset pairs, and compares `before` with an accepted before root and
`after` with the expected root (sections 7.6 and 10.11). No root layer or SNARK wrapper is
planned for now.

### 10.3 Stack spike results

The spike is the crate `crates/vlean-spike`; its tests are the evidence for each item. It built a
toy K with 9 AIRs (a range table, the recursion circuit's Poseidon2 AIR as K's hash table,
required import and export AIRs exposing `imports` and `exports`, two expression store AIRs on
one bus, a structural function and one ranked judgment provided by two rule AIRs), one
aggregation circuit serving the link layer and both join layers, and a tree of four kernel
batches, four links and joins at recursion depths 1 to 3, verified natively against the
expected key commitments.

1. **Several providers on one bus work** (open question 15). Two store AIRs on the expression
   bus and two rule AIRs on one judgment bus prove and verify natively and through the
   recursive verifier, with no special handling. A circular pair of facts, a lookup nobody
   provides, a non-zero multiplicity on an invalid row, a duplicated store identifier and an
   unabsorbed import row are all rejected, and a variant without the rank check accepts the
   circular pair. A rule AIR must check its own rank width as well as its rank gaps: without
   it a cycle of about 2 million rows wraps around the field (section 8.3). Bus imbalances
   never reach the verifier: the prover refuses with `LogupZerocheck(NonZeroRootSum)`. The
   protocol does not transmit the root numerator of the fractional sum; the verifier assumes it
   is zero, so a proof of an imbalanced trace needs a modified prover and is then rejected by
   GKR soundness (not tested with a modified prover). Constraint violations do yield proofs,
   and the verifier rejects them.
2. **The import chain.** `acc = compress(prev, core)` on a valid row, `acc = prev` on an invalid
   row, a fixed seed on the first row, `next.prev = acc`, and the last `acc` is the public value.
   Every valid row is absorbed in row order, so valid rows need not come first. (The spike's
   seed was zero; the current seed is in `docs/hashing.md` section 7.)
3. **Keys and layout** (open question 13). The circuits are K, link, join-for-link, and
   recursive join. Their keys are all distinct, and the recursive join key is a fixed point:
   building the recursive join over its own key gives the same pre-hash. Every aggregation key
   starts with `VerifierPvsAir` (or its replacement) at index 0, a statement AIR at 1,
   `UnsetPvsAir` at 2 and the 39 AIRs of `VerifierSubCircuit<2>` at 3 to 41. `VerifierPvsAir`
   hardcodes its own index 0 and the index 3 of the child's constraint-evaluation AIR, so
   exactly three AIRs precede the sub-circuit. With `continuations_enabled`, the sub-circuit
   sends every public value of every child AIR on `PublicValuesBus` a second time, and the
   aggregation AIRs must receive each exactly once; the link must therefore consume both of
   K's public digests.
4. **Constraints on the shape of the tree.** All children of one node are verified against one
   child key (one cached constraint-DAG trace per node), so a node cannot mix a link proof and a
   join proof, or a join-for-link proof and a recursive-join proof; unlike kinds are aligned by
   unary lifts. The stock `VerifierPvsAir` in addition requires all children of a node to
   carry the same recursion depth. That is OpenVM's choice, not a backend limit (open question
   16, decision 28); vlean's join key AIR drops it and saturates the depth (section 10.9).
5. **`VerifierSubCircuit::new` accepts K's key**, padded to 56 AIRs as well. The exact criterion
   (`tests/recursion_keys.rs`): every per-bus height constraint is implied by the
   interaction-count bound if, for every AIR and bus, the sum of `count_weight` over the AIR's
   interactions on that bus is at most the AIR's total number of interactions, and
   `max_interaction_count <= p`. One interaction of weight 2 alone in its AIR is refused. "Every
   `count_weight` is 0 or 1" is sufficient and is what vlean keeps. The sub-circuit also
   requires at most 256 child AIRs.
6. **Budget of the aggregation layers.** The spike's link and join layers fit the leaf and
   internal presets (at most 50 AIRs, 2,000 columns, 100 interactions and 1,000 constraints per
   AIR, heights 2^21 and 2^19). The join-for-link layer is exactly at the internal preset's
   height limit with two children (`FinalPolyQueryEvalAir` at 2^19), because it verifies
   leaf-preset proofs. Its arity cannot grow under that preset; a wider join-for-link node needs
   its own parameters from the soundness calculator. Columns grow by under 1% from a 9-AIR to a
   100-AIR child.
7. **Cost of one recursion node** (open question 5). On the CPU engine, toy nodes took about 10
   to 30 s and 1.4 to 4 GB, nearly independent of the child's AIR count; the machine was
   shared, so the times are upper bounds. The GPU engine and arity above two were not measured.
8. **OpenVM's Merkle sub-AIRs** do not fit vlean. They compute an untagged node
   `compress(left, right)` (the tagged variant uses two permutations per node).
   `MerklePathSubAir` checks one path per AIR, of fixed length and fixed leaf position, and
   `MerkleTreeSubAir` builds one complete tree from consecutive rows. vlean needs many paths per
   AIR, of variable length, in a positionless tree of arbitrary shape, so it writes its own path
   AIR on the same Poseidon2 bus.
9. **Toy parameters.** Every range check in the toy used one 10-bit table. Real widths and
   layouts are decided separately (Appendix E).

### 10.4 Recursive verification of real Init proofs

Real K proofs of single Init theorems verify recursively under a pass-through leaf layer and a
two-child internal layer. The pass-through used 42 of 50 AIRs, 1,654 of 2,000 columns, at most
78 interactions and 282 constraints per AIR, and peaked at 2^17 rows against the leaf bound of
2^21. The two-child level fits with no headroom in stacked height: its final polynomial query
AIR reached 2^19, the internal preset's stacked height. The key-specific soundness estimates
were 100.09 bits for K, 100.01 for the pass-through and 100.11 for the second level. K exceeds
the SDK app preset's generic 100-AIR assumption; its estimate comes from `calculate_from_vk` with
the actual key inventory.
[Per-AIR heights and widths](docs/reports/recursion-fit-init.json) ·
[measurements after decision 22](docs/reports/primitive-removal.json)

The final-polynomial query height of a parent depends only on the child preset and the arity,
not on the child's DAG or trace width. Two leaf-preset children give
2 × (119 × 520 + 85 × 516 + 82 × 512) = 295,448 live rows, padded to 524,288 = 2^19.

On single Init declarations, the largest K certificate proved had 700,826 rule rows and peaked
at 7.65 GiB; certificates of 934,613 and 978,468 rule rows were killed at 14 GiB during K
proving. Rule mix and per-AIR padding affect fit, so these are examples, not a row cutoff.
[Per-unit K, pass-through and two-child census](docs/reports/link-fit-init.json)

### 10.9 Link and join: keys, public values and checks

**Layers.** Four circuits: K, L (link), J0 (join over links) and J (recursive join). L uses the
SDK leaf preset, J0 and J the internal preset, and the arity is two. The aggregation layers
enable continuations and disable deferrals. Both children of a join are verified under one child
key and so have the same kind; a unary join is the lift from L to J0 and from J0 to J. A final
proof is always a join proof, because a link's actual cache is authenticated only by its parent
(section 10.11).

**Key pairs.** For a child VK V the pair is `(commit_child_vk(parent_engine, V).commitment,
V.pre_hash)`: the stack's cached-trace commitment of V's constraint DAG, computed with the
engine that verifies V inside its parent, followed by V's pre-hash under the stack's VK
serialization and transcript. These are stack commitments, never vlean object hashes. The
expected pairs are generated from trusted circuit definitions at the pinned toolchain and
presets: K with its pinned Lean primitive constants (decision 22), L over K with the leaf engine,
J0 over L and J over J0 with the internal engine. The native verifier holds these constants and
the trusted VK of the proof's layer. Setting the right pair in the trace generator alone
enforces nothing: each pair must be checked in a parent circuit and at the root. Current pins
are in sections 10.18 and 10.21.

**No depth counter (decision 74).** Proofs compose without any bound on the number of joins
above a link: this is unbounded proof-carrying data. OpenVM's `recursion_depth` grows by one per
join and is capped at 256, but nothing in the soundness argument counts levels. The key logic
uses the depth only to tell three cases apart: a child that is a link or a join over links (0), a
recursive join whose children are joins over links (1), and a recursive join whose children are
recursive joins (2). The limb at offset 49 keeps its place and saturates: J0 outputs 0, and J
outputs 1 when its children are J0 proofs and 2 when they are J proofs, whatever their depths.
The native verifier accepts a J0 proof with depth 0 and a J proof with depth 1 or 2. This keeps
the 66-limb layout and the stock AIR 0 of the link.

**Public values.** Only AIRs 0 and 1 have public values. AIR 0 has 66 limbs; each pair is the
eight-limb cache commitment followed by the eight-limb pre-hash. Section 10.11 gives the join
values.

| AIR, offsets | Field | Limbs | Link value |
|---|---|---:|---|
| 0, 0 | layer flag (`internal_flag`) | 1 | 0 |
| 0, 1–16 | K pair (`app_vk_commit`) | 16 | advertised K cache, then K pre-hash |
| 0, 17–32 | L pair (`leaf_vk_commit`) | 16 | zero |
| 0, 33–48 | J0 pair (`internal_for_leaf_vk_commit`) | 16 | zero |
| 0, 49 | depth (`recursion_depth`) | 1 | 0 |
| 0, 50–65 | J pair (`internal_recursive_vk_commit`) | 16 | zero |
| 1, 0–7 | `before` | 8 | |
| 1, 8–15 | `after` | 8 | |

**Hashes.** The constructors are those of `docs/hashing.md` section 7: `core`, `leaf`, `node` and
`E` for the accumulator, K's export tree with `EXPORT_NODE` and `EXPORT_EMPTY`, and K's import
fold, which is seeded with the occurrence count in H(87,u). In the AIR equations below P(x,y)
denotes compression, H(k) the header (k,0,…,0), H(k,s) the header (k,s,0,…,0) and Z the zero
digest. Openings take free sibling digests; section 7.4 states the binding assumptions.

**Link must check** (rule Link of section 7.3):

1. One K proof verifies under the K key. Its two public digests are received from the verifier
   sub-circuit.
2. The import occurrences fold to K's `imports` with their checked count.
3. For every import occurrence, exactly one typed opening of 0 to 256 levels takes
   `leaf(core)`, for the same core that enters the fold of step 2, to `before`.
4. For every export occurrence, the three `CORE` compressions are opened from the address, info
   and axiom-set digest, and the canonical tree X over the export leaves is built in step with
   K's export tree, so that X has exactly K's export occurrences in K's order. X is `E` when
   there are none.
5. One anchor: a digest d and a path of 0 to 256 levels. Folding d along it gives `before`.
   Folding d′ along the same siblings and directions gives `after`, where d′ = node(d, X) in
   the append form and d′ = X in the fill form. A boolean selects the form. The fill form
   does not constrain d (section 7.3).

**Join must check.** A join has one or two verified children of the same kind and one mode.

| Mode | Children | Checks | Output |
|---|---|---|---|
| Replace, two children | left C → D, right A → B | a path of 0 to 256 levels folds A to D; the same path folds B to F | C → F |
| Replace, one child | A → B | a path of 0 to 256 levels folds A to some D and B to F | D → F |
| Rearrange | C → P | a tree of items; each item is `E` or a digest with a typed opening of 0 to 256 levels to P; inner nodes are `node`; the root of the tree is Q | C → Q |

With zero levels the two-child Replace compares the left `after` with the right `before`, and
the one-child Replace copies both roots: this is the lift. With two children, proof index 0 is
the tree being edited (C → D) and proof index 1 is the replacement (A → B); with one child, it
is at proof index 0 and is the replacement in Replace and the statement C → P in Rearrange;
Rearrange applies to the `after` root of a single child; one mode per join (decision 73).

Every root that a mode uses comes from a verified child: the statement AIR receives the 16
limbs of each present child's AIR 1 from the verifier sub-circuit, and which children are
present is fixed by the rows of AIR 0. A two-child mode with only one verified proof, or a
Rearrange over a root that no verified proof ends in, must not balance. Otherwise a prover could
take any A → B and claim the left statement `E` → A.

**Cost.** An import opening costs two compressions per level. The anchor costs four
compressions per level, for at most log2 of the batch count levels inside the library plus the
levels from the library's subtree to the root, and, in append form, two more for node(d, X).
Each accumulator node uses two compress-bus lookups, first absorbing its left child at H(83),
then its right child. A batch's export tree costs about three compressions per export for the
accumulator (the leaf and one node of two compressions), besides the `CORE` opening and the
mirror of K's own tree. A Replace with an empty path costs no compression. A Rearrange costs two
compressions per opened level and per inner node.

### 10.10 Link specification

Register 0–41 as required and 42–46 as optional. AIR 0 is the unchanged stock leaf
`VerifierPvsAir` (71 columns, 70 interactions, deferrals disabled). It checks K's **pre-hash**
by receiving one PreHashBus message per valid proof from ProofShape; its child-key receives and
its CachedCommitBus receive have count `valid · has_verifier_pvs`, hence zero for a K child. It
therefore leaves the advertised K cache free; the parent binds it to L's actual cache (section
10.11). AIR 2 is the unchanged `UnsetPvsAir` (no PVs, so `is_valid` is forced to zero). AIRs
3–41 are the unchanged verifier sub-circuit. Check at construction that child AIRs 2 and 3 are
required with eight PVs apiece, all other K AIRs have zero PVs and K has no cached mains;
otherwise ProofShape would emit continuation messages with no receiver. In K the remaining
import count decreases on live rows and stays constant on padding.

**Conventions for L, J0 and J.** Uppercase digest variables occupy eight columns or PV
limbs. Equations on digests mean eight scalar equations. Root PVs of AIR 1 are
`V=before[0..8), W=after[8..16)` (offsets in its 16 limbs). U(x) = x[0] + 256 x[1] + 65536 x[2]
reads three little-endian bytes. On a listed kind, gate each equality by that kind, and each
listed interaction by exactly its indicated selector. A partition of kinds has one boolean
equation per flag and one for their sum if there is more than one. The sum is live. Zero kinds
give padding. Unless specified below, local rows have no first, transition or last
constraints. Padding has zero counts and no payload obligations. Trace generation uses zeros
there. On live rows, each field named as unused below is constrained zero on that kind.

| Operation | Message (flat, digest fields expanded in order) | Participants |
|---|---|---|
| End | V,I | L1 sends, L42 end receives |
| Tree | i,n,Kx,X | L1 and L45 send, L44 and L45 receive |
| Path | i,r,A,T | L42 or join44 starts, 43 receives and continues |
| Double | r,A,B,T,S | L1 or join1 starts, L46 or join42 receives and continues |
| Item | i,n,X,T | join1 starts, join44 receives and sends its two children |

In each key let base be its verifier sub-circuit's `sub.next_bus_idx()`. The stock
`PvsAirConsistencyBus` uses base + 0. End, Path, Tree, Double and Item have fixed offsets +1,
+2, +3, +4 and +5 respectively in L, J0 and J. Each key registers only its specified
interactions and preserves the gaps. Send is a demand (+count), receive a provision (−count),
both weight one, so the backend's height bound covers both integer counts and the global
interaction-height bound below the field order makes these integer multiset equalities. A
missing table cannot balance an outstanding demand. The stock compress demand P(x,y)=z sends
(x,y,z), byte(t) sends (t,8), power(e,m) sends (e,m), each with positive count and weight one.
The stock tables supply these lookups with their existing weight-zero multiplicities. Child PV
and cache/pre-hash receives have negative count and weight one. On consistency, the statement
does a lookup of (i,0,has_verifier_pvs), weight one; AIR 0 supplies the stock lookup provision
with its fixed valid-row multiplicity and weight zero.

**L1, statement.** Columns v,b,inv,nbytes[3],append,k and six digests I,Kx,X,Dg,M,B.
Constrain v boolean, first v=1, transition next.v=0. There is no last condition.
Constrain b and append boolean, b(1−v)=append(1−v)=0. On v byte-check the three
nbytes and put n=U(nbytes). Require n·inv=b on v and n=inv=0 on v−b.
On v receive (0,2,j,I[j]) and (0,3,j,Kx[j]) for each j=0…7 on PublicValuesBus and
demand consistency (0,0,0). Together with AIR 0 this forces exactly one verified K
proof (check 1); since each K limb is received once at its index, an omitted, repeated or
readdressed limb cannot balance. Send End(V,I) on v. Send Tree(0,n,Kx,X) on b. On v−b require
Kx=K's empty export constant and X=E. On append look up M=P(H(83),Dg), B=P(M,X).
On v−append set M=0 and B=X. Send Double(k,Dg,B,V,W) on v. The provider bounds k
before any descent. Dg is free in fill subject to this opening.

**L42, import stream.** Columns item,end,total,i,k,Vrow,A,C,B,Lf. The two flags
partition the live rows. On the first live row require i=0. A first item starts
with A=H(87,total), and a first end starts with A=P(H(87,0),Z). Require
next.live=item on transitions. An item carries next.i=i+1, next.A=B,
next.Vrow=Vrow and next.total=total. The last row must have item=0. On end
require i=total, receive End(Vrow,A) and set unused k,C,B,Lf to zero. On item look up B=P(A,C)
and Lf=P(H(82),C), send Path(i,k,Lf,Vrow) exactly once. The single statement demand
forces exactly one end and the prefix starts at row zero, including for zero imports.
The link import and tree indices and the join item indices distinguish demands. They are
field elements without separate range checks. Each import row uses the same C in both
operations, even for repeated cores. Unit multiplicities, the import prefix, bounded
path ranks and strictly decreasing bounded tree sizes justify the argument independently
of index uniqueness.

**43, single path in every key.** Columns step,done,i,r,dir,T,A,G,M,O, with G the
sibling. The two flags partition the live rows. Receive Path(i,r,A,T) on live. On done
require r=0 and A=T, and zero unused dir,G,M,O. On step check byte(r−1), constrain
dir boolean, and set expressions lft=A+dir·(G−A), rgt=A+G−lft. Look up M=P(H(83),lft)
and O=P(M,rgt). The direction bit selects the ordered children *before* absorption.
The output limbs M of the first lookup are the input limbs of the second, so the
intermediate digest is constrained even when the sibling is a free digest. Send
Path(i,r−1,O,T) on step. The first matched provider can have
only r=0 or r=1…256; all later ranks decrease by one with no field wrap. The terminal
row performs the equality even for an opening with no levels.

**L44 and L45, canonical export trees.** L44 has columns v,i,address,info,
axiom_set,C1,C2,Kx,X. On boolean v, check C1=P(H(81),address), C2=P(C1,info),
Kx=P(C2,axiom_set) and X=P(H(82),Kx) on the compression bus, and receive
Tree(i,1,Kx,X). The complete `CORE` opening is required on **every** export singleton, even
when n=1: in K a singleton export is a bare core digest, so if the link accepted an arbitrary
digest as a core, a witness could take K's entire nonempty export root (or its tagged empty
root) as one core and export a singleton; both root comparisons would pass without a hash
collision. Opening only the final compression would leave the carried input unconstrained
(section 7.4(b)). L45 has
columns v,i,e,m,nb[3],gap[3],slack[3],KL,KR,XL,XR,KI,XI,Kx,X. On boolean v
check the nine bytes and byte(23−e), look up power(e,m) and set n=U(nb).
On v require U(gap)=n−m−1 and U(slack)=2m−n. Receive Tree(i,n,Kx,X) and send
Tree(i,m,KL,XL), Tree(i+m,n−m,KR,XR). Look up KI=P(H(85),KL), Kx=P(KI,KR),
XI=P(H(83),XL), X=P(XI,XR), each on v. The byte and power tables force
0≤e≤23 and m<n≤2m over integers. Paths from the single root partition [0,n)
into ordered intervals, down to singletons. Following any provision towards its
demand either reaches L1 or strictly increases bounded size. Thus every row belongs
to the rooted structure with the correct multiplicity. Check 4 follows by K boundary
binding, including the three-step CORE opening at every leaf.

**L46 and join42, double path.** Columns step,done,r,dir,T,S,A,B,G,M0,M1,O0,O1.
The two flags partition the live rows. Receive Double(r,A,B,T,S) on live. On done
require r=0,A=T,B=S and zero unused dir,G,M0,M1,O0,O1. On step check byte(r−1)
and constrain dir boolean. For (X,M,O) in [(A,M0,O0),(B,M1,O1)] use exactly
the single-path lft,rgt expressions with X in place of A and the *same columns* dir,G.
In each fold first look up
M=P(H(83),lft), then use that same constrained M in O=P(M,rgt). Send Double(r−1,O0,O1,T,S) on step.
Neither path table needs a physical row ordering. Each starting demand consumes one
matching provision and generates at most one successor demand of strictly smaller
bounded rank. Induction from the maximum rules out detached provisions and forks.
The sole double-path start in L is its required anchor (check 5).

**Link soundness.** The verified K proof establishes its conditional batch result
under the pins. End and Tree anchor exactly the sequences of section 7.4(b). Path
opens each imported core under V. Double opens Dg to V and B to W along the same path.
The Link case of the lemma puts a challenged entry under an unchanged sibling, Dg in
append, or the certified export tree X.

**Trace construction.** Start with the ordered occurrences for the actual child proof,
its exact VK and committed DAG. Recompute I,Kx,X and require the child PVs to match;
emit one import row per occurrence followed by end, paired export rows by the canonical
split, one path step per level and one done per start. Construct the anchor endpoints
bottom up. For joins construct rows from the indexed verified children, an item tree
in any traversal with interval indices, and the selected paths. In each key generate
all stock verifier requests as before. Append the full 16-limb input for *each* enabled
custom P lookup to `poseidon2_compress_inputs`, including duplicates, each byte value to
`range_check_inputs` and each requested exponent to `power_check_inputs`. Preserve all
stock permutation inputs; the stock generators deduplicate Poseidon states with counts
and increment range and power multiplicities. Pad each present
trace to a power of two. Unused optional traces may be omitted or all-zero. Account
for one extra terminal row per path: the import paths need Σ(kᵢ+1) live rows,
and the anchor or a Replace needs k+1.

**Key checks and column margin.** At key generation check every AIR against 100 slots and
1,000 constraints, message widths ≤127, weights in {0,1}, custom degree ≤3 and stock degree ≤4,
the 2,000-column total and the VK-specific calculator (≥100 bits). L is close to the column
limit (section 10.21). If L exceeds 2,000 columns, identify the excess by AIR and either reduce
width (for example, stage the two folds on separate rows with a constrained shared sibling and
direction) or derive leaf parameters for the actual key with the backend soundness calculator;
then recheck constraints and buses, the ≥100-bit target, padded heights and stacked widths, and
regenerate and recheck the consuming join keys and pins. Smaller batches alone cannot reduce
the registered column total.

A standalone link check (tests only) verifies with the trusted L VK, checks the flag-0, depth-0
profile at AIR 0 with the K pair pinned and the three other pairs zero, both roots at AIR 1,
zero PVs elsewhere, and exactly one actual cache, at AIR 3 index 0, equal to the trusted K
cache. Section 7.6 uses a join as the final proof.

### 10.11 Join specification

J0 verifies L. J verifies J0 or J. Both register required AIRs 0–41 and optional
42–44, with PVs only at 0 and 1. AIR 2 and the verifier at 3–41 are unchanged.
42 takes the double path above, 43 the single path above and 44 the item tree below.

**0, authenticated child profiles.** Columns i,v,l,j,u,child[66]. The public
layout is flag at 0, pairs K,L,J0 at 1,17,33, saturated depthOut at 49, J at 50.
Each pair is cache[8] followed by pre-hash[8]. Use the same AIR expressions for both
VK constants F=1 (J0) and F=2 (J), g=F−1. Require v,l,j,u,h=v−l−j−u boolean.
First v=1,i=0. On transitions v−next.v is boolean and next.v implies next.i=i+1
and next.child[0]=child[0]. On v require i boolean. No last condition. These are
one or two present indexed rows and a silent padding suffix. Write f=child[0],
d=child[49]. Impose p[0]=F, l=(1−g)v, v·f=j+2(u+h), v·d=u+2h and
v·depthOut=j+2(u+h). Mixed depths 1 and 2 at common flag 2 yield depthOut=2 in either
order. Both children have the same flag, so J never verifies one J0 and one J in a single
node.

Each live row selects one child profile:

| Selector | Child (flag, depth) | Parent | Child's actual AIR 3 cache must equal | Verified pre-hash must equal | depthOut |
|---|---|---|---|---|---|
| l | L (0,0) | J0 | c.K.cache | p.L.pre | 0 |
| j | J0 (1,0) | J | c.L.cache | p.J0.pre | 1 |
| u | J (2,1) | J | c.J0.cache | p.J.pre | 2 |
| h | J (2,2) | J | c.J.cache | p.J.pre | 2 |

On v receive all 66 (i,0,k,child[k]) PV limbs, supply consistency (i,0,1),
receive the actual cached commitment at (i,3,0,0) and the verified pre-hash at i.
Their eight limbs are l·c.K.cache+j·c.L.cache+u·c.J0.cache+h·c.J.cache
and l·p.L.pre+j·p.J0.pre+(u+h)·p.J.pre. The child cache receive replaces the stock receive at
this position; cache and pre-hash messages come from the child's ProofShape. For each of the 16
pair limbs impose the following gated equalities (c child, p public parent):

| Selector | Copy | Zero |
|---|---|---|
| v | p.K=c.K | |
| v−l | p.L=c.L | |
| u+h | p.J0=c.J0 | |
| h | p.J=c.J | |
| l | | c.L,p.J0 |
| l+j | | c.J0,p.J |
| v−h | | c.J |

The pair introduced by a parent (L in J0, J0 in J over J0 children, J in J over depth-1 J
children) takes its pre-hash from the verified child; its cache half is advertised by the
parent and authenticated one level later against that parent's actual cache, or natively at the
root. Above a depth-2 J child the introduced J pair must also equal the inherited pair. A link
cannot read its own PCS commitment, so J0 must bind each link child: its sole cache receive at
that link's (i,3,0,0) requires all eight actual limbs to equal the link's advertised K cache,
and the pair propagates to the root for comparison with the trusted K pin. A substituted
same-shape DAG can carry the expected public pre-hash and still fail this comparison. For a
different K with the same frame, L's own pre-hash can stay identical; K is bound by the kernel
pair in the public values, checked at every parent and natively at the root.

Thus every child's actual cache, inherited pairs and pre-hash are tied to its own
index and profile. Start at the accepted native root, where the local VK, actual cache
and initialized pairs are pinned. At each verified child edge the parent's verifier
uses its authenticated DAG, receives the child's actual cache and pre-hash at that
child's index, and checks them against the selected pairs above. Copies pass the
authenticated pins down the edge, including the introduced cache half first checked
by the parent or at the root. Induct along the finite child derivation extracted under
section 5.3, down to J0, L and K. The saturated profile selects the key checks. A
J-to-J edge can have depth 2 at both ends. A prover-selected cache or pre-hash in an
intermediate node has no authority independent of these comparisons.

The native STARK check starts the induction with the locally selected
VK. On each edge, presence and the transcript-bound public-value sends authenticate the
profile, inherited pins and statement roots. The consistency provision couples these reads
to the selected arity. The cached-commitment send authenticates the child’s AIR 3 DAG cache.
The pre-hash send independently authenticates its transcript prefix. At L, K has no cached
main of its own. L’s authenticated AIR 3 cache fixes K’s DAG, and L’s stock AIR 0 receives
K’s pre-hash. L leaves its advertised K cache free until J0 binds it to L’s actual AIR 3 cache.
Both halves enter the argument (section 10.16).

**1, statement.** Columns t,u,a (two-child Replace, unary Replace, Rearrange),
k,nb[3],A0,B0,A1,B1. Partition the three flags, let v=t+u+a; first v=1,
transition next.v=0. No last condition. Receive 16 (0,1,j,value) PVs for
(A0,B0) on v and 16 (1,1,j,value) for (A1,B1) on t. Demand consistency (0,0,1)
on v and (1,0,1) on t. Thus mode and verified arity agree on both buses.
Zero A1,B1 on u+a, k on a, and nb on u+t. On t+a require V=A0.
Send the following demands; each selector is its exact count.

| Selector | Demand |
|---|---|
| t | Double(k,A1,B1,B0,W) |
| u | Double(k,A0,B0,V,W) |
| a | byte(nb[j]) for j=0,1,2; Item(0,U(nb),W,B0) |

In binary Replace proof 0 contributes C,D and proof 1 contributes A,B. In unary
Replace the replacement is proof 0. Terminal rank zero compares both endpoints,
giving chaining or the unary lift. In Rearrange proof 0 contributes C,P. All
child operands are the received PV limbs. The unary outer D and rebuilt roots
are computed endpoints as required by section 10.9.

**44, Rearrange item tree.** Columns empty,open,branch,i,k,lb[3],rb[3],X,T,L,R,M.
Partition the flags and let v be their sum. Define m=1+U(lb), q=1+U(rb).
Set lb,rb to zero on empty+open. On branch byte-check the six bytes. Receive
Item(i,n,X,T) on v with n=1+branch+U(lb)+U(rb). On branch send Item(i,m,L,T)
and Item(i+m,q,R,T) and look up M=P(H(83),L), X=P(M,R). On empty+open
zero the unused L,R,M. On branch+empty zero k. On empty require X=E. On open
send Path(i,k,X,T). There is exactly one provision for each item occurrence;
the open flag includes the zero-level case. The child sizes at a branch are
positive, sum exactly to its size and cannot wrap (sum at most 2^25). The bounded
root size from AIR 1 fits every tree that can fit the internal preset height.
Strict decrease and the unit-weight balances anchor the entire tree at W and
carry the same verified B0 through every row. Empty and opened items are disjoint
row kinds even if an opened X happens to be E.

**Replace soundness.** Both folds use the same direction bit to order the running
digest and common sibling before absorption. Each first lookup constrains its own
intermediate digest and the second consumes those same eight limbs. The fold lemma
traces a conflicting opening at W to B or an unchanged sibling under D. Route the
former through the replacement child and the A-to-D opening, then apply the other
child if present (section 7.4).

**Rearrange soundness.** Descend the committed shape to an item as in section 7.4.
An opening at an E item gives a constructor collision. At an open item extend
the challenged opening to the authenticated child's after root, then trace it through
that child to V. Each branch's first lookup binds M before its right child is absorbed.

**Keys.** Each join key registers 45 AIRs (budgets in section 10.21) and fits 50 AIRs and
2,000 columns. Apply the same per-AIR slot, degree, constraint, field and weight checks as for
L. The two join keys must have the same frame. ProofShape uses a degree-two index encoder with
one reserved code: eight columns encode 44 AIRs plus the reserved code, nine encode 54. J0's
47-AIR L child and J's 45-AIR join child both select nine columns; a join key with 44 or fewer
AIRs would give J a narrower ProofShape than J0. Both join keys use identical table order,
required flags, column and interaction layouts and the same key-AIR equations with F
specialized only as a scalar constant. At key generation compare the frames of J0 and J
(AIR order, rotations, degrees, required flags, per-AIR widths, cache at AIR 3 only, PV widths,
constraint and interaction counts, preprocessed and height layouts, and system parameters); the
cached DAG and the resulting VK pre-hash vary.

**Recursive-key fixed point.** Generate J with the sub-circuit built from J0's VK. It must
verify J children using that same frame and the cached J DAG. Independently rebuild the
recursive circuit with J as its child VK, with identical parameters and join AIR definitions,
and require a byte-identical serialized VK including its pre-hash. Fail key generation on any
mismatch, on a frame mismatch, or on a repeated pre-hash among K, L, J0 and J. Only after those
checks may J use its own committed DAG. No AIR embeds its own digest. Test under both child keys
and with mixed-depth children in either order. Check the actual VK calculator, interaction
budget, internal stacked width 512 and padded-height ceiling 2^19. If measured heights or
calculated bits fail, measure the limiting table and reduce its work or adjust the limiting
preset parameter, and redo the calculator, frame comparison and fixed point before enabling
recursion. For a one-bit height overflow, raising n_stack from 17 to 18 with all other
parameters fixed puts the first out-of-domain term at 99.98 bits, below target; using list
decoding m=1 in place of m=2 as well gives 100.52 bits from the pinned calculator's reference
formulas at the preset limits.

**Native verification.** Require 45 PV vectors and trace metadata entries, exactly
66 and 16 limbs on AIRs 0 and 1 and zero PVs elsewhere. Use the locally generated VK for
(flag,depthOut)=(1,0),(2,1),(2,2) only; using that local VK authenticates the root pre-hash.
Require exactly one actual cache at AIR 3 index 0, equal to L,J0,J's trusted
cache respectively, with no caches elsewhere. Compare both halves of each
initialized pair to the trusted pins: K,L in every profile, additionally J0 for
flag 2 (equivalently depthOut ≥ 1 among the accepted profiles) and J for depthOut=2. Require
zeros in every unset pair. Verify the STARK, compare
both statement roots with the accepted before and expected after and apply section
7.6, including the native theorem leaf and a path of unlimited length. Accept E, a
recomputed complete assumption tree or closure through a verified proof from E
as specified there. A root cannot be L; L alone is accepted only in a standalone key/cache test.

### 10.12 Link measurements

The generated L key matches the layout of section 10.10 and gives 100.01 bits under the
VK-specific calculator. A link over a real Init K proof (51 imports at depth 20, one export,
filled at the root with an empty anchor path) proved and verified; its maximum height was the
cached expression table at 2^18, below the leaf bound of 2^21.
[Per-AIR inventory and trace heights](docs/reports/b1-link.json)

The planner supplies the link witness `vlean_link::Boundary` alongside the K proof: the
`before` root, the anchor digest and its path from the anchor to `before` (each level a sibling
and a direction bit), the append/fill bit, one opening per K import occurrence in fold order,
and the export payload triples in K export order. The link computes the after root.

### 10.13 Join measurements

Key generation reproduces J byte for byte when rebuilt over itself, including its pre-hash, and
the four layer pre-hashes are distinct. The VK-specific calculator gives 100.108 bits for each
join key, limited by WHIR. Over two link children the final-polynomial query table has 295,448
live rows padded to 2^19, the internal height ceiling, so arity two is the limit for J0 under
the internal preset; over two join children it has 32,328 rows. All measured cases (binary and
unary joins over links and over joins, mixed child depths in both orders, a 256-level Replace and
a three-item Rearrange) fit the original parameters. A chain of 257 consecutive recursive lifts
verified at saturated depth two, which exercises the absence of a depth bound (decision 74).
[Per-AIR census, pins and chain record](docs/reports/b2-join.json)

### 10.14 Planner, pipeline and verifier

`vlean-plan` reads the section 11.15 unit records and the pinned export through
`vlean-import`. The input universe consists of addressed declarations of section 3.3.
Coverage records match the export-file unit index and display name. An unindexed
record can identify a unit by name when that spelling is unique in the export.
The planner materializes and replays selected certificates before producing
the roots. Singleton replay supplies implicit dependency edges for executable
plans. After packing, replay checks the exact boundary and actual resource fit
(section 10.19). Estimate mode uses the importer's syntactic edges and measured
singleton row counts; actual replay can use implicit cores and gives the exact
occurrence order, row sharing and batch splits. The manifest records the address,
info and axiom bound of each base and assumed entry. The consumer supplies its
declaration interpretation independently. Artifact keys for certificates and K
proofs are the hex limbs of compress(import chain, K export root). Each staged
output is checked under local definitions and published by rename. A run lock
protects the plan and artifacts. The pipeline can recover the manifest from the
durable plan and validates each existing artifact on resume. A swap-free cgroup
enforces the budget during certificate emission and K proving. Recursive stages
use a 10 GiB limit. Planning and execution reject a budget above physical machine
memory. The host must supply Linux procfs, sufficient physical memory, a writable
target, and working systemd cgroup v2 scopes with memory and swap accounting.

**Trust model.** The proof producer controls the plan, opening, manifest and
proof bytes. The consumer selects the expected root, supplies the kernel-level
export, names the allowed axioms and selects the before-root evidence.
`vlean-verify` hashes the selected statement and its address dependencies.
Its production dependencies exclude the importer, reference checker and planner.
The comparative interface test uses the importer as a dev dependency only; it
checked both the address and the info digest of all 59,979 declarations addressed
in the pinned Init export, including block members
([pinned comparison](docs/reports/b4-checks.json)). Serde JSON's
arbitrary-precision number feature is unified across the workspace build so
numeric Lean name components survive parsing exactly.

Key generation constructs K from local circuit definitions, records its pin and
builds L, J0 and the recursive fixed point. The root check derives the three
recursive pins from those keys and identifies the allowed initialized pairs from
the layer and depth. The theorem verifier performs the export and allowlist checks
itself and opens the verified after root. Results include the axiom upper bound by
name, the policy, the computed statement digests, the conditional flag, the
assumption-tree interpretation and its recomputed triples. The result records the
before basis, the SHA-256 of a supplied prior proof, and the position of the opened
theorem if it is an assumed triple. An assumed axiom whose asserted bound omits its
own address is listed separately. These are explicit consumer premises under
section 7.6. The verifier requires an unconditional result by default (an empty
before tree or a closed prior proof). Accepting a result that rests on a supplied
assumption tree whose root differs from E requires the explicit
`--allow-conditional` flag or the `verify_allow_assumptions` method.

**Commands.** Run from the repository root. Proof-generating runs need the cgroup
scopes above; check available memory first. The example proves the checked-in
PhaseA export from E and authenticates `useAxiom`.

```sh
cargo build --release -p vlean-plan -p vlean-verify
input=tests/lean/PhaseA.ndjson
run=target/phase-a
# Plan, then prove; `run` publishes manifest.json and final.proof in the run directory.
target/release/vlean-plan plan "$input" "$run" --strict --rows 65 --memory-mib 10240 \
  --coverage crates/vlean-plan/tests/data/phase-a.ndjson
target/release/vlean-plan run "$input" "$run"
# Resume: rerunning validates existing artifacts and regenerates only missing ones.
target/release/vlean-plan run "$input" "$run"
# Opening for the entry at BATCH ENTRY of the manifest (or `base INDEX`).
target/release/vlean-plan opening "$run/manifest.json" BATCH ENTRY >useAxiom.opening.json
# The policy names the manifest's after_root, the theorem, the allowed axioms and
# the before tree (empty for E), for example:
# {"root":[...8 limbs...],"theorem":[{"str":"useAxiom"}],
#  "allowed_axioms":[[{"str":"baseP"}],[{"str":"baseProof"}]],"before":[]}
target/release/vlean-verify "$input" useAxiom.policy.json useAxiom.opening.json "$run/final.proof"
target/release/vlean-verify --strict-publication "$run/manifest.json" \
  "$input" useAxiom.policy.json useAxiom.opening.json "$run/final.proof"
```

`vlean-verify` also accepts `--allow-conditional` and an optional closed prior
proof of the before root as a fifth argument. For a focused Init selection, name
the required units with repeated `--name` (a block stays together) or select the
first N plannable units with `--first N`, include their recorded and
replay-discovered prerequisites or start from a proved base with
`--base BASE/manifest.json`, and run planning itself in a bounded memory scope.
With a proved base, compose its E-rooted transition with the extension at the root
using the §7.8 Replace driver and any required layer lifts, then audit the composed
manifest with the strict verifier. A coverage record or base manifest alone supplies
no unconditional proof. Inspect the selected declaration in the output manifest,
because a strict plan can complete with exclusions.

### 10.15 Composition demonstrations

Six strict demonstrations over the pinned `Init` export exercise each composition
operation. Write A for the singleton leaf of `And.left`, B for `And.right`, C for
`iff_iff_implies_and_implies` and N for the accumulator node. D1 publishes R0,
E → R0, admitting Nat, And, False and Iff as four complete families and then
Iff.mpr and Iff.mp. D2 and D3 link A and B independently against R0 and close each
by extending the base proof. D4 composes E → T, T = N(N(R0,B),A), by binary Replace,
with one copy of R0 in the manifest. D5 extends T with C. D6 builds the duplicate
layout U = N(N(R0,A),N(R0,B)), links C against the stale root U reusing the
validated K proof and certificate, and removes the duplicate R0 by Rearrange.
Attaching the closed stale-root proof beside T and rearranging yields the same root
as D5. The conditional proof of U → N(U,C) alone would need U to be reconstructed
first. A mixed before tree N(E,A) shows conditional composition on a single premise.
Under hashing v3 the native verifier checked 25 theorem openings: 15 unconditional
and 10 conditional on their prescribed basis, every axiom bound empty. Five
must-reject cases fail as expected: a conditional proof without opt-in, an incorrect
expected root and an incorrect before tree exercise the verifier; an invalid
`library_base` and an invalid explicit `after` tree exercise the untrusted manifest
tool. [Demonstrations and consumer checks](docs/reports/s1-demonstrations.json).

The alternative-kernel negative test widens K's range table to 17 bits, extends the
honest range trace with zero lookup multiplicities and proves `id` with this key. It
proves L over that proof and J0 over L, verifies the J0 STARK under the production
J0 key, then requires the native root check to return `root key pair at 1`. L's
pre-hash agrees even though the recorded kernel pair differs.
[Native checks and pins](docs/reports/b4-checks.json).

### 10.16 Interface of the stock verifier that the argument relies on

References below use OpenVM commit `df4e8c5`. Paths in the first four items are relative
to `crates/recursion/src`. The shape citations refer to `proof_shape/proof_shape/air.rs`. L and both
joins enable continuations and L disables deferrals. All bus conclusions assume sound
interaction balancing within the backend’s height bounds. For the child’s LogUp argument
these are the child VK’s linear trace-height bounds, fixed by the parent’s key. In-circuit,
the shape AIR enforces them through one strict summary-row bound: the sum over present
child AIRs of `num_interactions[i] * max(trace_height[i], 2^l_skip)` must be below the
child’s `logup.max_interaction_count` (shape lines 635–642, 808–876 and 1057–1095).
At construction, `system/mod.rs:576–602` checks that each child VK constraint is implied
by this bound: its coefficients must be at most the corresponding per-AIR interaction
counts and its threshold at least the summary threshold. Construction panics if any check
fails. The child frame is fixed at
parent construction. Per-AIR metadata, preprocessed commitments, cache locations and
the child system parameters specialize the stock modules (see `proof_shape/mod.rs:89–147`).
The DAG cache and transcript pre-hash complete this fixed frame. The J0/J frame
comparison and recursive rebuild in section 10.11 permit both child profiles under J.
AIR 3’s first cache has global index zero because AIRs 0 through 2 have no cache.

1. **Presence.** Shape lines 226–251, 369–390 and 879–891 constrain the AIR selector,
   per-proof permutation and summary row. The sorted index can restart at zero (369–372).
   The transcript-index chain gives exactly one shape row per child AIR: each valid row
   sends the ending transcript position to the next AIR index (517–525), each noninitial
   AIR receives its starting position there, and the single summary row receives at the
   child AIR count (445–457). Balancing these per-proof counts backwards from the summary
   gives one row at every index, including absent AIRs. Lines 299–312, 330–333 and 772–781 select
   the VK’s PV count, force required AIRs present and send a PV segment only for a present
   AIR with a positive PV count. In `proof_shape/pvs/air.rs:83–113` each segment starts at
   PV index zero, steps its index and transcript position together and consumes one
   matching count at its end. An absent AIR supplies no such segment.
2. **Public values.** `proof_shape/pvs/air.rs:115–148` sends two copies in continuation
   mode with identical proof, AIR, index and value. The transcript receive uses that
   same value. `transcript/transcript/air.rs:138–172,176–193` advances the position,
   sends the absorbed state limbs at their indexed positions and constrains the permutation.
   One copy serves the DAG’s public-value node, one the application. Completeness of
   this accounting requires exactly one public-variable node for every declared PV of
   a present AIR, including declared but unused PVs (see `batch_constraint/expr_eval/symbolic_expression/air.rs:352–362`
   in the constraint evaluator). A missing or duplicated node affects completeness.
3. **Cached commitment.** Shape lines 299–305 and 356–363 select the AIR’s cache slots
   and their global offset. Lines 440–496 and 514–525 chain the per-AIR transcript
   positions. Lines 498–512 receive each present cache limb as an observation. Lines
   713–740 use those very columns for the PCS commitment and the indexed continuation
   message. The PCS count scales the presence gate by `commit_mult`. The continuation
   send scales it by the continuations flag.
4. **Pre-hash.** Shape lines 527–537 receive the last cache slot on the summary row as
   eight observations at positions 0 through 7. Lines 758–767 send the same slot on
   the same row to the pre-hash bus. This is an in-circuit equality. The separate
   read at lines 539–548 binds the common main commitment at positions 8 through 15.
   Shape lines 747–756 supply it at PCS index (0,0). The minimum-cache row has a
   spare slot (`proof_shape/mod.rs:111–113`). The native verifier observes pre-hash then
   common main commitment (stark-backend `a6b4761`, `crates/stark-backend/src/verifier/mod.rs:129–130`).
   On L’s receive side, `crates/continuations/src/circuit/inner/verifier/air.rs:348,415–437`
   fixes the leaf flag and selects the public K pre-hash, limbs 9 through 16.
5. **Consistency.** In `crates/continuations/src/circuit/inner/verifier/air.rs:97–129,322–330`,
   disabling deferrals sets the multiplicity factor to one. Valid rows form an indexed
   prefix and each provides its consistency tuple once. In joins vlean’s Key AIR
   supplies the corresponding provision on each valid child row. Each verified proof
   sends one summary pre-hash, and each valid key row consumes one at its index
   (`vlean-join/src/air.rs:170–181`). The statement demands one consistency tuple
   for slot 0 and one for slot 1 exactly in binary mode (lines 212–220). At L the sole
   demand (0,0,0) also fixes the stock row’s `has_verifier_pvs` to zero
   (`vlean-link/src/air.rs:192–200`).

### 10.17 Limits of the independent review

The independent soundness review of the recursion layer stopped at K's two public
digests. It did not compare the verifier's export hashing with K, audit the stock
GKR/LogUp internals or the native trace-height checks, run or read the tests in
detail, or assess questions 20, 22 (binding) and 23. An independent closing review
confirmed each of the five properties of section 10.16 against the pinned stock
sources, including transcript binding of the pre-hash. The stock verifier's internal
correctness and the cryptographic and recursive extraction assumptions remain
premises. Review records are in `docs/reports/reviews/`
([closing review](docs/reports/reviews/b5-closing.md)).

### 10.18 Block openings in K

For a block with m members the independent `block-type` opening requires m spec
digests and m compressions. K shares a prefix table across occurrences with identical
(u, params, count, member specs). Each distinct opening contributes m+1 live rows (the
base and m absorptions), m recursive prefix lookups and one terminal prefix lookup per
occurrence, so t openings of the same block perform m block compressions rather than
t. Member-address compressions cost one per occurrence. A reusable block opening must
bind (root,u,params,count), enforce exactly one increment per member spec and require
its terminal index to equal count; the reference checker checks the same list length.
`docs/rules.md` gives the streamed hash premise of every rule.

### 10.19 Admission batches and the K memory budget

K accepts multiple ordinary, mutual and nested inductive blocks in one proof.
The container premises of a nested site, its copied members and its constructor
seal use the provider's admission rank, or zero for an import. The block facts
include the block root. The v3 member opening authenticates the same address
for either slot role. Disjoint admission spans and strict premise ranks order
these uses. Each nested expansion allocates a fresh private namespace. The
emitter retains the namespaces until the batch is materialized and restores
the frozen boundary, temporary constants, names and scratch store on success
or error. K's export selection permits private admissions. Section 7.8 gives
the planner's whole-public-unit policy: the reference checker accepts a
certificate that exports only part of a public block, so plan validation rejects
that incomplete unit. An ordinary family whose constructor mentions a previously
admitted nested type needs the published address while hashing its specification;
replay seeds these claims before hashing the families and checks them at the
publication rows, as K does.

**Budget.** The default requests 250,000 catalogue rule rows and 10,240 MiB per K.
For R rule rows and X expression-store rows, estimate padded cells as
1,000,000 + 160R + 256X and reserve 1,700 + ceil(112 × cells / 2²⁰) MiB. The
expression term accounts for the wide expression store. An old record without X
uses ceil(R/2). Accumulate both counts before testing a ready unit, and recheck the
actual counts after replay. If the projection consumes at least half the memory
available above the fixed reserve, construct the K traces with one reusable local
verifying key and check the reserve against their actual padded cells; bisect a
group that fails this check. K workers check actual cells before proving every fresh
certificate. These are empirical working-set reserves. The 10,240 MiB default admits
up to 79,953,920 actual padded cells. A 607,207-row allowance produced a batch whose K
reached the 10 GiB limit, while 250,000-row batches proved at about 7.6 GiB
([S2 report](docs/reports/greedy-init-s2/report.md)). An actual K proof remains the
calibration of the reserve for the table mix of its piece. Across the three hard
Init cut plans proved from E the K scope peak minus the estimate ranged from −1,661 to
+786 MiB; unit 3949, at 130,460,776
padded cells, peaked at 14,206.5 MiB against 15,634.7 MiB predicted
([calibration](docs/reports/init-row-census/report.md#g7-unsplit-k-calibration)).

**Packing.** Ready units are placed in dependency order (decision 89). Because
certificate-wide reuse (section 10.20) makes packed work much smaller than the sum of
singleton work, an estimated charge only proposes a batch. The planner replays it,
then refills once against the measured packed work. The returned rule and expression
counts, the memory reserve and the padded-cell check decide whether the batch fits;
the exact export sequence and availability of external imports are checked before
placing it. Speculative probes do not publish a boundary. A rejected trial reports its
cause, a failed first group is split immediately, and a repriced tail must pass replay
before acceptance. Bisection follows admission order so the first half can provide for
the second even when export indices run backwards; it preserves successful subgroups.
On the matched 3,450-unit strict prefix, refilling gives 12 batches against 17
([matched batch measurements](docs/reports/certificate-reuse/matched-plans.json)).

**Recovery.** For a multi-unit memory failure, repeat the plan with the same inputs,
selection and smaller `--rows` in the same directory. For an indivisible singleton,
the indicated `--failed-unit` matches by display name. It excludes every unit with that
spelling, including units at other indices. Strict mode also excludes their
dependents. Then rerun the pipeline. Boundary-keyed artifacts are validated on reuse.

**Witness gates.** The AIR requires a zero multiplicity on a disabled provider row, and
a padding row's zero-valued message can match a live request. The CPU witness filler
therefore checks each variable-multiplicity provider's gate as well as row validity or
the member selector before assigning a count. Specification construction asserts that
each such gate reads only current-row cells and that column zero is valid.

### 10.20 Certificate-wide reuse of derived facts

Section 8.4 gives typing, reduction and equality facts their meaning through the
terms on the bus. A free variable carries its type. Universe parameters carry
positions. The scope used to translate a kernel handle can differ between two
fields of one row. For example, level instantiation interprets the source
expression in the declaration's parameter order and the result in the caller's
order. The recorder interns these positional terms, levels and snoc arrays
for the lifetime of the certificate. The materializer uses the same identity
function to assign wire identifiers. Sorting out an unbound name or a carried
type remains part of the recorder's checks.

No catalogue premise or conclusion has an implicit current declaration scope.
The closed substitution shortcuts test a bound on a stored node.
The declaration interface and recursor rules bind universe bounds to their slot
or explicit count. A completed fact can therefore serve any later consumer of
the same tuple. Reordering two parameters can change that tuple. Renaming them
while preserving their positions can preserve it.

The recorder indexes each ordinary conclusion by its relation and all bus
arguments. A hit supplies the first provider's rank. The consumer computes its
rank from its actual premises and its admission floor. Strict rank differences
and ranks fit K's 28-bit range. Section 8's free multiplicities account for all
uses. The operation cache also distinguishes Check, Infer, one delta step and
reduction with or without permission to unfold. Across hooks an equality
lookup uses both operands. A typing shortcut obtains the current native type
and matches the entire tuple. A partial reduction can carry a pending refusal,
so the longer-lived index records its proven Red facts without treating that
prefix as a completed reduction operation. A missed fact is inserted only after
its provider row is appended, including when a depth-zero push reaches the cap.
Every optional expression comparison uses a single field scope. Within that scope
positional translation is injective on raw terms, since a parameter position
identifies one name, constructors are interned and an opening identifies its
domain and depth, so raw optional-premise decisions agree with their wire guards.

Ambient and inductive telescope locals retain their identity. A private witness
for opening a binder can be shared once its carried type fits below the chosen
level and every subject has fv-bound at most that level. This freshness check
includes the types of reachable locals. Opening a binder with the same raw domain
and depth reuses the kernel local across scopes after checking that domain in the
new scope. Append-only provider and identity indices save their lengths at a
checkpoint. A failed outer attempt also drops the insertions of committed children.
The arena-retention and frozen-interface checks delimit the batch. No failed search
result enters either cache.

Admission stages, seals, publications and spans establish slot facts or balance
intervals at specific ranks. Nested specification rows also carry the axiom set
for the specification chain. These rows remain in their original sequence.
Constructor-parent openings and expression digests are emitted once by the
materializer for the requested pairs and roots. Source scope is fixed when a
row is constructed. The staged family interval can patch only its own retained
rows. K and reference replay use zero for the local sources and recipe of an
original nested member, and the recorder and wire census apply the same mask.
The lenient inequality and equality fallbacks return a missing rank to the calling
row without inserting an invented provider.

The simple-admission reconstruction oracle remembers an unchanged application or
projection and the refusal reported by that reduction, keyed by the expression handle
and the delta flag. One oracle sees a single parameter scope, declaration environment
and growing expression arena, so the cache has no rank or row to invalidate on witness
rollback. An error exits before insertion. A fresh oracle starts each admission, and
checkers used with temporary family environments have this cache disabled. Without
it, speculative recursor reductions that roll back their witness were repeated and
dominated recording time ([recorder search](docs/reports/recorder-search/results.md)).

On the matched strict 3,450-unit, 3,911-declaration prefix, reuse reduced the
certificates from 4,084,892 to 2,613,970 rule rows, with zero repeated ordinary
conclusions ([measurement records](docs/reports/certificate-reuse.md)).

### 10.21 Recursive keys and budgets

K uses the production app(24) parameters. L uses the leaf preset and both joins use
the internal preset. Key generation enforces the VK-specific 100-bit floor; WHIR is the
limiting term for all four keys. The default app preset's historical 100-AIR inventory
assumption remains exceeded as discussed in §8.12. Current registered budgets:

| Key | AIRs | Registered columns / interaction slots / scalar constraints | Cached expression rows | VK-specific bits |
|---|---:|---:|---:|---:|
| K | 224 | 27,643 / 12,410 / 10,556 | 153,918 | 100.089831 |
| L | 47 of 50 | 1,992 of 2,000 / 637 / 2,667 | 25,179 | 100.011720 |
| J0 | 45 of 50 | 1,834 of 2,000 / 636 / 2,600 | 22,378 | 100.107973 |
| J | 45 of 50 | 1,834 of 2,000 / 636 / 2,600 | 22,344 | 100.107973 |

K's largest individual width, interaction count and scalar constraint count are 868,
948 and 696. In the last regeneration the K and L pins changed while the J0 and J pins
were reproduced, because their verifier inventories were unchanged and the child pins
travel as checked metadata. Every
measured L trace fit its 2²¹ height ceiling; a measured binary J0 had a final query
table of 295,448 live rows within the 2¹⁹ ceiling and stacked widths 97 plus one cached,
within 512. The four cache/pre-hash pin pairs and the per-AIR inventory and security
terms are in the [key record](docs/reports/g3-keys.json); the `vlean-join` `keys`
example regenerates them.

### 10.22 Cutting an admission into judgment pieces

A unit that does not fit one K proof is cut into pieces whose boundaries are judgment
entries (section 8.14). For a single plain admission, observe the reference checker's
successful ranked and structural premise lookups. Start from the admission and traverse
the exact provider cone, stopping at providers already published. Select only a Check,
Infer, Red, DefEq or LvlLeq provider. For each candidate, copy its remaining cone and the
transitive store closure of its local rule fields and boundary operands. This includes
free-variable carried types, projection owners, referenced slots with their interfaces,
and axiom attributes. The last piece keeps the complete type and value. Compact each
store independently, remap local ranks in increasing order, and replace the selected
premise rank by zero. A piece may import proof-only constants. All pieces must agree on
the full triple for every shared declaration address. An inductive block always stays
whole, with no judgment opening.

**What makes a cut sound.** The planner replays every piece. The glue check takes just
the piece files, matches judgment imports by typed commitments, equates their
structurally corresponding operands, merges compatible declaration slot interfaces and
allocates fresh store IDs in dependency order. It shifts the pieces' ranks and rewires
consuming premise ranks to the earlier local providers. Native replay must accept the
assembled ordinary certificate. The planner compares the address, info and axiom-set
digest with the unsplit replay and checks the export against the importer's independent
result. The publication refines the logical insertion of the declaration into the piece
links followed by a Rearrange with the same endpoints, which drops the temporary judgment
entries, so other logical insertions keep their declaration paths. This check applies to
cuts of a single recording. The mixed-interface case in §8.14.3 remains open.

**Selecting cuts in the planner.** Choose a feasible candidate maximizing the number of
rule rows removed from the admitting cone per padded cell in the candidate, sampling at
most 32 evenly spaced providers per iteration and trying the remaining providers if none
fit. For sources over the K row limit with more than 4,096 remaining judgment providers,
a shortlist comes first: it computes a conservative removable subtree size by charging a
provider only to its unique consumer, and estimates inclusive cone sizes with 32-register
HyperLogLog sketches over the observed premise graph. At four sizes up to half the
remaining work or the K row limit, whichever is smaller, the first pass evaluates the
largest exclusive subtree whose estimated inclusive size is within that threshold, and
each scale's runner-up only if none of the first candidates fits. When a shortlisted
candidate leaves a final admission within both limits, choose the pair with the fewest
total padded cells; otherwise use the removed-rows-per-cell score. Rebuilding the
remaining admission is deferred while its rule-row count alone exceeds the budget. The
shortlist exists because many sampled providers have fewer than 100 rows while large
structural cones survive, and ranking solely by rows repeatedly proposed cones above the
row limit. The estimates affect selection only: materialization, native replay and the
actual padded K trace of every table, including shared open DAG nodes and the
compression table, decide every candidate. One judgment export per producer and one K
per piece simplify placement but can add fixed proving costs. An over-budget single
operation or final admission is diagnosed with its rule, remaining rows, padded cells and
budget. The implementation needs the complete recorded certificate in memory, and
failure of this greedy search does not establish an optimal lower bound.

An executable plan measures the actual padded singleton and packed traces before
accepting them, because a small rule or store count can hide large auxiliary relations.
Assume mode can treat an over-budget declaration with a missing prerequisite as an
assumption. It attempts the cut only when the recording's imports are available. Strict
mode excludes the dependent unit and introduces zero assumptions.

**Partitioning a saved recording.** `vlean-plan cut-recorded` replays a saved ordinary
certificate and follows the premise providers used by the admitting row, visiting them
in depth-first postorder. A judgment is a candidate boundary when the sum of its
prerequisite weights, counting shared paths, reaches 512 rows. Smaller judgments and
structural premises stay with their consumers. Consecutive candidates share a piece until
adding another would take it over the row target (150,000 rows by default, within the
budget's row and memory limits). A later use of a judgment assigned to an earlier
piece adds an export there and an authenticated rank-zero import at the use. A piece may
export several judgments. Each piece carries its own restricted stores and undergoes
native replay and actual K trace generation. If the padded layout exceeds the memory
model, the planner subdivides the affected group and preserves its required outputs.

Cuts cost more total work than the unsplit admission: on the two largest Init units the
pieces use 1.49× and 1.365× the rows and 2.63× and 2.565× the padded cells, and across
all oversized Init units about 1.28× and 1.91×
([survey](docs/reports/judgment-split/g8/survey.md)). `vlean-plan cut-floor` prices the
mandatory row and expression cones of a fixed recorded provider graph; for those two
units K needs at least 3,781 and 3,453 MiB, but search failures at a given budget do not
establish a minimum machine size
([mandatory cones](docs/reports/judgment-split/g8/48690-floor.json)).

### 10.23 Init coverage, machine size and open items

**Recording and fit.** On the pinned export (59,979 declarations, 58,547 admission
units) the recorder records and replays all units; 48690, the private proof of the
surrogate case of `String.fromUTF8Lossy_surrogate_append` and the largest Init unit by
rows, needs a 22 GiB private limit (6,656,030 rows, 16.53 GiB including its loader). Every
recorded unit has a measured unsplit K layout within the production VK's size
constraints. At the standard worker (250,000 rows, 10,240 MiB), 58,451 units fit whole
and 96 require cuts; all 605 inductive blocks fit whole. Ninety-one of the 96 have
measured, replayed cuts totaling 519 K pieces; coverage of the other five is
extrapolated from similar theorems, giving roughly 534–540 pieces in all. The largest
planned piece requires 9,599 MiB under the K model, and the widest planned interface has
1,325 entries; Link RAM beyond the 1,211 measured entries is extrapolated
([census](docs/reports/init-row-census/report.md),
[per-unit survey](docs/reports/judgment-split/g8/survey.md)).

**Machine RAM.** 32 GB is a reasonable single-host size for Init. The largest measured
requirement is the 48690 recorder at 16.53 GiB. The verified 4411 publication peaked at
7.20 GiB for K, 3.84 GiB for Link and 3.70 GiB for Join, and the ten verified 48690 K
pieces at 7.32 GiB. A nominal 16 GB host (10.90 GiB
after a 4 GiB reserve) cannot record or cut 48690; it would have to be recorded and cut
on another host ([per-unit survey](docs/reports/judgment-split/g8/survey.md)).

**What is proved.** Strict publications from E cover 1,683 distinct Init names, in two
roots that include `Lean.Grind.Config.mk.injEq` and units 26605 and 13263
([manifests](docs/reports/judgment-split/manifest-26605-13263.json.gz)). A further strict
publication from E proves unit 4411 (the largest certificate, a private
`Array.extract_append` proof) in 21 pieces together with its 337 declaration imports
([proofs and measurements](docs/reports/judgment-split/g8/4411.json)). For 48690, native
replay of its 105 pieces establishes the logical derivation from its 217 declaration
imports under the reference checker, and ten piece K proofs verified. AIR acceptance of
the remaining 95 pieces, the Links that authenticate each piece's judgment and declaration
imports at the accumulated root, the Joins and Rearrange that drop its 3,775 temporaries,
and strict publication from E remain open. A full Init root remains open.

**Cost estimate.** An independent, unvalidated projection gives 22–35 proof-hours for
Init (central estimate 30) with about 700–800 K proofs on one 64 GB, 16-core host running
one proof at a time. It rests on four unmeasured assumptions, in order of impact: packing
retains 41–70% of the singleton padded cells; about 530 oversized pieces each incur K,
Link and Join overhead; large batches extrapolate K cost beyond the largest timed input;
and Link and Join time at 16 threads, and Link with about 3,000 imports, are unmeasured.
Validating it requires one packed K batch of at least one billion padded cells and one
Link with about 3,000 imports
([independent verification, section H](docs/reports/reviews/g8-independent-verification.md#h-coordinators-extrapolations)).

## 11. Witness generation

```
lean4export  ->  import  ->  plan  ->  trace  ->  certificate  ->  trace generation  ->  prove
```

- **Import.** Parse the NDJSON export, drop names and metadata into a side table, drop `unsafe` and
  `partial` declarations, compute addresses, info digests, and axiom sets with `vlean-hash`, and
  build the declaration DAG. The export already contains the kernel-generated recursors, which
  give the canonical info of block members and which the tracer uses as hints.
- **Plan.** Pack ready admission units greedily under the row and memory budgets of section
  10.19. Compute every batch root and import path as in section 7.5.
- **Tracing.** A tracing kernel (a Rust port of the official kernel, decision 18) performs the actual search with the usual heuristics (lazy
  unfolding by reducibility hints, caches, failed attempts). Only the successful derivation is
  recorded, as a list of rule instances with identifiers and ranks assigned. Failed branches leave
  no record.
- **Certificate.** The interface between search and proving. It is replayable by the reference
  checker without any proof system, so kernel-logic bugs and circuit bugs are debugged separately.
  Its format (v0 in A1, extended to v1 during A2) is defined in section 11.2 and implemented by `vlean-cert`: one certificate per
  batch, holding the stores, slots, boundary openings, and rule instances.
- **Trace generation.** Turns a certificate into AIR trace matrices. In this document "trace"
  alone always means these matrices, never the tracer's output.

The tracing kernel is a function-by-function Rust port of Lean's official C++ kernel (v4.36.0,
copied into `third_party/lean4-kernel` as the reference), since emitting rule instances touches
every function of a kernel (decision 18, user, 2026-11-17). `nanoda_lib` and `lean4lean` remain
references; `nanoda_lib` checks the pinned `Init` export without error and serves as a second
oracle. It is tested differentially
against the official checker on the `lean-kernel-arena` suite, which includes proofs that must be
rejected.

### 11.1 Import results (roadmap step 3)

`crates/vlean-import` reads lean4export output (from a file or a pipe), computes addresses, infos,
and axiom sets with `vlean-hash`, builds the declaration DAG, and writes a report. Reports for the
four exports are in `docs/reports/import-*.json`. Each export includes its dependencies, so `Std`,
`Lean`, and `Mathlib` contain `Init`.

| Export | lines | declarations | distinct addresses | in a shared address | distinct expression digests | axiom sets | inductive blocks (nested) |
|---|---|---|---|---|---|---|---|
| `Init` | 6.5 M | 59,979 | 50,997 | 12,671 | 1.05 M | 9 | 605 (1) |
| `Std` | 10.1 M | 99,306 | 86,385 | 17,888 | 2.02 M | 9 | 1,022 (3) |
| `Lean` | 13.2 M | 175,539 | 149,876 | 33,519 | 3.80 M | 9 | 2,954 (39) |
| `Mathlib` | 112 M | 739,452 | 644,315 | 129,093 | 28.7 M | 9 | 7,130 (42) |

Mathlib by kind (declarations / distinct addresses): theorems 524,817 / 458,123; definitions
187,318 / 162,416; inductive types 7,163 / 6,406; constructors 10,007 / 8,833; recursors 7,284 /
6,527; opaque 2,855 / 2,002; axioms 4; quotient constants 4. Size of a declaration, in distinct
expression nodes of its type and value: theorems median 167, 99th percentile 3,530, maximum
95,123; definitions median 70, 99th percentile 1,155, maximum 30,920. Over all declarations the
sizes sum to 230 M (nodes shared between declarations are counted once per declaration). Blocks:
7,116 have one type, 14 are mutual (up to 12 types); constructors per block: median 1, maximum 71.
"Distinct expression digests" counts the nodes the addresses hash, that is, types and definition
values; theorem proofs are checked but not hashed.

Findings:

1. **Axiom sets.** Every export has exactly nine distinct axiom sets, over the four axioms
   `propext`, `Quot.sound`, `Classical.choice`, and `sorryAx` (the last only in its own set).
   60% of Mathlib declarations carry all three standard axioms; 19% carry none. On 200 random
   theorems of Mathlib and 200 of `Lean`, the importer's sets agree with an exact reachability
   computation in Lean that follows `CollectAxioms`' edges
   (`crates/vlean-import/scripts/check_axioms.py`). They also agree with `#print axioms` on all
   Mathlib samples. On `Lean` they differ once (`Float32.ofModel.inj`), where `#print axioms` is
   wrong: its cache records an inductive's axioms while one of its constructors is still being
   processed, so the inductive's set misses that constructor's axioms. vlean's set is the correct
   one for the rule of section 6.4.
2. **Shared addresses** (content-only addresses, superseded: with names in the address, re-running
   `Init` and `Lean` gives no shared addresses at all). 17% of Mathlib declarations shared an address with another declaration.
   Most are auxiliary theorems and definitions that Lean generates with identical statements
   (`_simp_` lemmas, `match_` functions, `_proof_` terms). Structurally identical inductive types
   also merge (757 inductive declarations), with the consequence noted in section 5.5.
3. **Recursor order.** lean4export lists the recursors of mutual and nested blocks in no fixed
   order (45 blocks in Mathlib). The importer identifies them by name (`docs/hashing.md`
   section 5.2). The `types` of every block follow its `all` list.
4. **Nested blocks.** 42 blocks, hashed with the non-nested rules over the original types and
   constructors; their auxiliary recursors get indices after the block's types. `docs/hashing.md`
   section 9 specifies this encoding as implemented and proposes it as final (Appendix A,
   row 52).
5. **Nested types reach far.** `Lean.Syntax` (in `Init`) is a nested inductive type and
   `autoParam` mentions it, so everything that has a default-by-tactic argument depends on a nested
   block: 5,964 of 59,979 `Init` declarations and 78,192 of 175,539 `Lean` declarations
   (measured by withholding addresses from nested blocks). Nested blocks therefore stay in scope
   (decision 38).
6. **Nothing unresolved, nothing dropped.** lean4export omits `unsafe` declarations unless asked,
   and partial definitions appear as safe opaque constants, so the importer dropped none. Every
   constant reference resolved, so the export is in dependency order.
7. **Cost.** Mathlib streams through the importer in 8 minutes (bounded by lean4export) with a
   peak of 7.8 GB for the importer and 14 GB for lean4export; nothing is written to disk.

### 11.2 Certificate format (v0 in A1, v1 import extension in A2)

`crates/vlean-cert` owns the shared data model and reader/writer. Before the planner exists, a
batch is one Lean module, with all declarations it uses from other modules supplied as imports.
A smaller hand-selected batch is allowed for phase A fixtures. The certificate is untrusted
witness data, not evidence of kernel acceptance; only the A3 checker or K can establish that.

The top-level `Certificate` contains `stores`, `slots`, ordered `imports` and `exports`, and a flat `rules` list. Certificates carry no version; a certificate must be
replayed with the catalogue it was emitted for (Appendix A, row 53). There is no stratum or accumulator root:
those belong to linking. There is no compression, deduplication requirement, or failed-search
history. The import and export vector orders are the hashing orders of `docs/hashing.md`.

- `stores` holds expression, level, expression-array, and level-array tables, plus axiom-set
  witnesses. Each node table declares its provider count `N`; every row holds `seq`, `tag`, and
  its node. Its identifier is `seq * N + tag`, using checked integer arithmetic. Within a tag,
  rows appear in strictly increasing `seq` order, with gaps allowed. Tags distinguish arity AIRs
  and any future split copies; their eventual circuit assignment is A4 work. Each reference to a
  child in the same store must be smaller than its parent. Different stores have separate id
  spaces; cross-store references do not impose an order. No id, including zero, is a sentinel.
- Expression nodes are exactly the eight base-calculus forms in `docs/rules.md` section 2.3.
  They carry the witness attributes `lbr`, `fvb`, `lpb`, and `ax`. Levels carry `lpb`; snoc level
  arrays carry `len`, `lpb`; snoc expression arrays carry `len`, `lbr`, `fvb`. Empty arrays are
  explicit nodes. Axiom sets have an id, digest, and optionally their sorted address list; the
  empty set is explicit too. This transport representation does not settle the merge AIR layout.
- The slot table uses the same provider/sequence scheme. A slot has kind (axiom, definition,
  theorem, opaque), universe count `u`, type id, optional value id, name digest, axiom-set id,
  and role (`imported` or `admitted` with its admission rank). `None` is the wire representation
  of the axiom dummy value, or an unopened imported value. Admission of a non-axiom requires a
  value even for a theorem, whose value is checked but never exposed as `ConstValue`.
  A3 must check that each admitted slot's rank equals the rank on its admission rule instance;
  neither copy overrides a mismatch.
- Each import opening names a slot and carries address, info digest, axiom-set digest, the
  opened info's named scalar/digest fields, and explicit type/value binding flags. This supports
  lazy opening: absent values and false flags provide no corresponding constant fact. Each
  export names a slot; its hashes are recomputed from admitted content. A2 added explicit
  inductive, constructor and recursor kinds for imports. They provide
  only ConstType, with scalar fields matching the existing INFO_IND/INFO_CTOR/INFO_REC hashes.
  `Import.recursor_rules` opens the ordered REC_RULE digest payload; its length equals the
  `num_rules` scalar, and all other kinds require an empty vector. These kinds cannot be admitted
  or bind values. The format extension enables base-calculus use of conditional block-member
  type interfaces, not inductive admission or reduction.
- A rule instance is `(rule, fields, rank)`: `rule` is the catalog spelling; `fields` is a sorted
  map of named integers or digests, including all instantiated variables and premise ranks;
  `rank` is `None` for structural/hash/boundary facts and `Some(r)` for judgment/admission facts.
  Premise-rank keys are `premise_0_rank`, `premise_1_rank`, etc., in display order in the catalog,
  counting judgment premises and constant-fact premises (`ConstType`/`ConstValue @q`). Indices
  are fixed by the fully expanded rule schema: an omitted optional premise leaves a gap. Other
  keys use the catalog's variable names, with primes written `_prime`. The 98 base-calculus
  schemas and the per-kind import info fields are specified in `docs/rules.md` section 14 and
  `docs/rule-fields.json`, shared through `vlean_cert::schema::catalog()`. They name anonymous
  intermediate node/array ids (including `[x]`, `succ l`, and `nil`) and expand every abbreviated
  family. These ids cannot be reconstructed by content lookup because stores allow duplicate
  nodes. The optional schema API checks names, wire types, and rank presence; it does not check
  derivations. The tracer, A3, and trace generation must consume this same inventory. A3 must
  reject unknown rules, missing/extra fields, wrong field types, and incorrect ranks; the codec
  deliberately does not pretend to validate derivations.

Integers and ids, including universe counts and array lengths, are `u64` on the wire; only
provider counts and tags are `u32`. Digests are eight canonical BabyBear `u32`
limbs. Wire widths do not fix the circuit range-check widths still open in Appendix E. The A3 checker must recompute attributes, validate references, identifier discipline,
canonical digests, boundary bindings, rule schemas, and all rank bounds and premises.

JSON is serde's pretty representation (externally tagged snake-case node/field enums, named
struct fields, unknown struct fields rejected). Bincode is 1.3 with fixed-width little-endian
integers, the same serde model, and trailing bytes rejected. Field maps accept arbitrary key
order and duplicate keys in both codecs; the last value wins. Decoded maps and writer output
are sorted by key. Certificate bytes are therefore not a canonical encoding and must not be
used as content identities; A3 validates the decoded fields. Readers take an explicit byte limit and
reject oversized input; bincode also applies that limit while decoding. The limits are resource
controls, not a proof of validity. JSON is for inspection, bincode for size measurements. No
hashes or acceptance claims are trusted merely because a codec round trip succeeds.

### 11.3 Declaration-local rule recording (A2 emission item)

`TypeChecker::new_recording` records catalogue rule instances for base-calculus operations through
`crates/vlean-trace/src/emission`. The ordinary port remains the acceptance oracle for checked
inference, equality, and reduction; a deliberately naive reconstruction pass expands successful
operations into catalogue-sized derivations. Inferred types and reducts are checked for
definitional equality with the port's results. The comparison canonicalizes every universe
occurrence in both expression DAGs (including constant arguments and sorts below binders)
by complete catalogue level ordering in both directions, then compares the expressions with
the port. Every comparison transaction rolls back, including successful ones; comparison
facts are not witness premises. Unequal results remain errors attributed to the calling hook.
All three hooks return the port's result, while literal reconstructed types remain in rows.

Admission first runs the pure port with hooks detached. It then reconstructs the admission
and its premises in a separate oracle checker with independent caches and counters. Thus a
hook-only reconstruction failure on an intermediate subject cannot reject an otherwise
representable admission. Standalone hooks still reconstruct and self-check. Their oracle
sub-decisions likewise cannot modify the deciding port's caches or fragment counters.
Equality first checks sorts, binders and literal universe congruence, then
tries the closed Bool reflection shortcut in both orientations. One-sided
reduction witnesses can reverse an equality subgoal. Re-entry can try
reflection again using the oracle's WHNF cache. Cheap core reduction on both sides
precedes proof irrelevance and lazy delta. Equal regular heads compare
universe arguments and then term arguments outside-in. Emission consults
the same regular-head decision and failure cache before constructing those
premises. With just one delta
head, emission first tries the opposite projection application. Matching
projections try the kernel's lazy delta step on their subjects. An inconclusive
step proceeds to the selected fields. If both projections stick, their subjects
provide the congruence premise. Natural successors compare their predecessors
before closed arithmetic. Distinct zero and successor constructors fail the
speculative comparison immediately. Core
reduction may normalize a projection subject to WHNF and select its field,
then continue with beta, zeta and iota. The selected field's definition stays
available for the next lazy comparison. Only full WHNF unfolds that head.
Both successful and stuck reduction caches distinguish these three modes
and preserve both cheap-recursor and cheap-projection flags for standalone hooks.
Ordinary applications compare heads once and then arguments left to right.
Structure eta and unit equality follow application comparison. An explicit
string literal against String.ofList uses its catalogue rule before delta.
Quotient eliminators use their saturated prefix and carry surplus arguments
through red-app. That witness exposes the constructor-element Get premise to
the existing mutation tests. Each successful step uses the existing catalogue and each
speculative branch rolls back on failure.
[Kernel comparison audit and dispositions](docs/reports/reviews/g7-dispositions.md).

This remains deliberately naive: fresh hook oracles, repeated inference during equality,
recursive reconstruction and retention of structural rows emitted by admission recursion.
Removing hook reconstruction from admission reduced Phase A from 327 to 176 rule rows.
The final full scan retains 75 unused ranked rows among 34,808,564 rule rows
(0.00022%), a known naive cost. Its 23,507,421 unranked structural rows have implicit
uses and are not candidates for deletion based on the ranked-premise graph.
In Phase A, 183 of the historical 327 rows (56.0%) are outside the explicit
premise graph, including six unused ranked rows and 177 structural facts. The
176-row admission-only witness has zero unused ranked rows and 98 structural facts.
In 300 historical Init certificates, 223,787 of 315,148 rows (71.0%) are outside the explicit
ranked admission-premise graph (matching both premise identity and rank). This graph omits
implicit structural uses, so deleting all those rows would be incorrect. The earlier rank-only graph
found 222,434 unreachable rows (70.6%) in the same
315,148-row historical sample; matching premise identity as well as rank finds
223,787 (71.0%), since equal ranks need not provide the same fact. The substantial
avoidable hook cost is removed at its source; all admission structural facts are retained.

These historical certificates predate the hook-local operation cache and the
certificate-wide provider index of section 10.20.
An independent auditor's 80-certificate sample found 82.7% of ranked rows re-derived
an already-derived conclusion; `IsLongestMatchAt.sliceTo` has 42,811 ranked rows
and 1,179 distinct conclusions. These supplied measurements were not remeasured here.
The 75 unused ranked rows measure reachability, not redundancy of reachable derivations.
Attempt/rollback backtracking is unbounded. The row budget counts live rows, so it
bounds neither search time nor total work; selected mode has no default budget.
The historical `Materializer::slot` scanned every rule row once per slot. Section
11.17 records the subsequent slot index and recorder measurements. Section 10.20 describes the
current provider lifetime. The recorder does not cache failed searches.

These are internal events translated by the delivered A2 materializer (section 11.8). Each
`RecordedRule` contains a schema-checked `RuleInstance` plus `scope` (ordered universe parameter
names) and optional `source_scope`. Expression/level ids refer to the still-live kernel arena;
slot ids are export name handles, and array ids index the recorder's snoc tables. Materialization
assigns the section 8.4 ids, translates parameter names to indices, fills/checks attributes and
axiom sets, and constructs slots and boundary openings before writing a certificate. Arena handles
become invalid on rollback even if the event vector has been moved out.

Every TypeChecker hook resolves its scope independently: the current declaration context gives
its exact parameter order (including unused parameters). Without one, the hook collects the
parameters reachable from the operation's inputs and carried free-variable types, in ascending
export-name-index order. It never inherits the previous recorder scope. check_simple keeps its
declaration context active across all of its checks. Every newly emitted row's expression, level,
and array references are checked against its target/source scope before committing the operation.
The base checker's reconstructed defeq-sort/defeq-const cases emit level certificates; the port's
direct Levels calls remain ordinary kernel computation. The standalone is_level_geq and
is_level_equivalent APIs separately record successful port comparisons.

For `linst-*`, unprimed source expression/child fields use `source_scope`, while the universe
arguments and primed outputs use `scope`. For `linstl-*`, source level/child fields use
`source_scope`; `us`, outputs and the looked-up `u` of linstl-param use `scope`. For linsta-snoc,
`vs`, `p`, `u` use `source_scope`, while `us`, `p_prime`, `vs_prime`, `u_prime` use `scope`.
For check-const/infer-const only `t` uses `source_scope`; for red-delta, `t` and `v` do. Slot/name
handles are independent of parameter scope. This keeps equal raw arena handles from conflating
parameter indices of different declarations.

Structural facts and level-order certificates are memoised by scope and arguments. Snoc cells
use indexed interning; fv-bound and level searches respect DAG sharing.

Witness rollback uses nested checkpoints (`emission/rollback.rs`). A checkpoint saves only row,
array and undo-journal lengths, nesting depth, and a copy of the parameter scope; its cost does
not grow with the existing witness. Rows and snoc cells are append-only. On failure, rows and
cells are truncated, suffix cells are removed from their interning indexes, journalled memo and
free-variable-map writes are undone in reverse order, and the scope is restored. Constant-rank
updates use the same journal through the private `set_constant_rank` helper. Successful inner attempts retain undo
records until their enclosing attempt commits; the outermost commit releases the journal.
Only changes since a checkpoint are visited during rollback, including restoring overwritten
entries. Reused cache entries therefore always retain their provider rows. Recorder fields are
private outside the emission module, with read-only accessors for buffers, maps, and scope.
External callers use indexed interning, `set_scope`, and `admit_declaration` rather than raw
mutation or manually assigning constant ranks. Successful child transactions keep their target scope; only rollback restores the
parent's prior scope. All undo records remain live through an outer declaration transaction,
including cloned memo keys and their scopes; section 11.7 measures
this extra peak memory on synthetic fixtures. Repeated `fvb` traversals at recursive inference entry, operation entry,
and row-scope validation also belong in that measurement: each traversal respects DAG sharing,
but repeating it over nested subterms can cost size times depth, including carried-type walks.

Top-level TypeChecker hooks, declaration checks, and helpers roll back on error; boolean
alternatives also roll back on false. Equality/level choices and sign tests have their own nested
checkpoints. Only explicitly recoverable rule-inapplicability errors permit another
alternative; cap hits, arithmetic overflow, scope and invariant errors propagate.
A cap hit therefore ends the declaration even if its speculative rows roll back. Public low-level
emission operations start an outer transaction when needed, so
errors cannot leave partial structural witnesses behind. Kernel arenas, local declarations and
search caches remain live across these failures: rolling them back separately would invalidate
the port's cached handles. Their existing per-declaration Store rollback is unchanged.

Admission rank recording is implemented in section 11.5, and unsupported-step reporting in
section 11.6. Complete batch materialization is delivered in section 11.8. The event tests check
schema shapes, actual
ranked premise identities and order, structural agreement with the port, caller freshness,
check_simple declaration recording, scope changes, reduction flags, shared-DAG row bounds,
nested transaction outcomes, cache/index restoration, failed-branch retries, and unchanged
allocation of the existing witness during empty failed attempts. They are not an A3 reference
checker and do not establish acceptance of a serialized certificate.

### 11.4 Typed free-variable mapping (A2)

`Recording::free_variables()` maps each recorded kernel free-variable handle to an immutable
`FreeVariable { level: d, ty: A }`: the declaration-local representation of `fvar(d, A)`.
The type remains a kernel expression handle, interpreted in the referring event's parameter
scope, until certificate materialization assigns store ids. Distinct kernel variables retain
distinct handles during recording even if their level and carried type coincide. As in section
8.4, materialization may retain duplicate rows or deduplicate equal `fvar(d, A)` nodes; abstraction
and freshness checks still apply to the resulting certificate.

Every recorded lambda/pi opening goes through `open_binder`, which computes `d` as exactly
`fvb(e)` for its subject. The binding-equality and eta rules pass both subjects and use the
maximum of their bounds. This is the honest generator's choice within the catalogue's
`d >= fvb(...)` condition, not a stronger circuit rule. The new kernel variable is registered
immediately, before instantiation or recursive inference. Neither kernel local-context indices
nor the number of previously allocated variables contributes to `d`. Unused nested binders may
therefore have equal levels on distinct recorder handles. Under decision 94
identical carried types at that level denote the same variable. The handles
still distinguish recorder operations and id-matched structural premises.

Creation and explicit registration require `lbr(A) = 0`, all variables reached from `A` already
mapped, `fvb(A) <= d`, and representable `d + 1`. `fvb` traverses carried types as well as expression
children, checks those invariants and the kernel local declaration's type/value against the
mapping, memoises within the traversal, and returns an error for missing mappings or cycles.
Live mappings cannot be reassigned; re-registering an identical descriptor is a no-op. This
immutability keeps the attributes underlying structural memo entries stable. Types need not be
rechecked here: the typing rule's premises or conditional interpretation establish that they
are types; A3/A4 remain responsible for validating the completed witness.

Variables created by the unrecorded port while it computes the acceptance oracle are scratch
locals and do not become witness variables. Callers supplying an ambient variable created
outside recording must explicitly register its chosen level, after its type dependencies, using
`TypeChecker::register_recording_fvar` or low-level `Recording::register_fvar`. Unknown handles
are errors, with no fallback to the kernel's local index. The normal declaration path starts
closed and needs no ambient registrations. Failed attempts undo typed mappings with the same
journal as witness rows, while retained kernel locals keep their original, unreused handles.

Tests cover exact bounds despite pre-existing kernel locals, unused nested binders, dependent
carried types, both orientations of binding equality and eta with either subject setting the
maximum bound, explicit
ambient scopes, immutable mappings, invalid/open/let-bound types, bound overflow, and failed
openings followed by successful retries. Full certificate store materialization is delivered in section 11.8.

### 11.5 Judgment and admission ranks (A2)

The honest recorder assigns every judgment (including the auxiliary `LvlEqA`) rank
`1 + max(actual ranked premise ranks)`, taking the maximum of an empty list as zero. Structural
facts have no rank. Optional premises omitted by equal identifiers contribute no rank; imported
constant facts contribute rank zero. Integer addition is checked for overflow. These are `u64`
witness integers, not a choice of the circuit widths still open in Appendix E.

Admission also has an ordering requirement. Two independent axioms with `Check(sort 0, sort 1)`
at rank 1 would both get rank 2 from premise depth alone. The recorder instead assigns
`q = 1 + max(previous admission rank, actual admission premise ranks)`, with initial previous
rank zero. The previous admission rank is an ordering bound, not a fabricated rule premise or
a new bus fact. Every judgment premise is still strictly below `q`, and admission ranks increase
strictly in batch order. This refines the naive generation policy without changing the catalogue's
soundness conditions or imposing an exact-rank requirement on the verifier.

`Recording::admit_declaration(env, declaration, axioms, opts)` uses a fresh ported TypeChecker
for each declaration while retaining the recording's rows, structural memos, and admission
metadata. It checks the declaration through the port, reconstructs the premises of the appropriate
`adm-axiom`, `adm-def`, `adm-thm`, or `adm-opaque` row, assigns `q`, then publishes its constant
facts at `q`. Only definitions expose `ConstValue`. `admissions()` exposes read-only
`AdmittedDeclaration` metadata, including rank, kind, ordered universe parameters, type, optional
value, and axiom-set handle; `last_admission_rank()` exposes the ordering bound. Later constant
uses verify their environment interface against this recorded provider and use its rank.
Unadmitted environment constants are conditional imports at rank zero. The standalone recording
API does not freeze their interfaces; the delivered Batch/boundary materializer binds one
consistent interface per imported slot and rejects conflicting mid-batch changes. A3 must check that binding.
No public setter can assign arbitrary constant ranks. The metadata's `q` is the value materialization must copy into
`SlotRole::Admitted { rank }`, agreeing with the admission row.

Only after the whole operation succeeds is the declaration added to the kernel environment.
Self-references and forward references absent from the environment are rejected; duplicate
admissions are rejected. Errors roll back rows, memo entries, constant ranks, admission metadata,
and the previous-admission bound, so a retry does not consume a rank. The publishing API requires
an outermost transaction: it cannot publish an environment declaration inside a witness attempt
that might subsequently be rolled back. Its internal nested transactions remain journalled.
`TypeChecker::check_simple` remains checking-only and does not publish an admission.

This is a naive in-memory batch API: the kernel arena must stay live across admissions until the
scoped raw handles are materialized, and search caches reset per declaration. After each
successful admission, a retention stamp saves arena identities, sizes and rollback revisions.
Subsequent admissions reject arena replacement or shrinkage, including rollback followed by
regrowth to the same sizes. Direct level-arena rollback/replacement is covered too; ordinary
growth and no-op rollback are allowed. This conservatively forbids truncating even unused
scratch allocations after an admission. It does not detect arbitrary edits to public arena
contents. The API does not change `check_all` or add CLI certificate output. The `axioms` argument is an explicit caller-owned
axiom-set handle; its contents, unions, and digest bindings must be supplied and validated by the
delivered store/boundary materializer and the future A3 checker. Admission recording does not establish those
claims or serialize a complete certificate. Tests validate actual ranked premises/providers,
independent and dependent ordering, opacity, polymorphic scopes, mutated environment interfaces,
failed admissions/retries, overflow, nested rollback of admission metadata, and rejection of
stale arenas before publishing or consuming another rank.

### 11.6 Unsupported-step observations (A2)

`fragment::UnsupportedStep` defines ordered, serializable categories for iota, projections, Nat
and String literals, accelerated Nat operations, quotients, theorem unfolding, structure eta,
unit-like equality, inductive admission, and unchecked nested inductive admission. Successful
kernel operations increment counters; `Stats::unsupported_steps()` groups those counters by
category, omitting zero counts. Projection counts include typing and reduction; literal counts
include typing, constructor expansion and (for Nat) literal offset comparisons. Merely referring
to an imported inductive type, constructor or ordinary constant contributes no count. Let-bound
locals are a kernel search representation handled by base-calculus substitution, not an excluded
calculus extension, and are not counted as unsupported steps.

`check_all_with_fragment_report` runs the same kernel check as `check_all` and attaches a
`FragmentReport` to `Report.fragment`. `check_all` leaves this field `None`, avoiding a retained
per-declaration report on large runs. The optional JSON report has version 0 and a declaration
list in export order (block members in type, constructor, recursor order). Each entry contains
`name`, `status`, ordered `steps` counts, and an optional `error`:

| Status | Meaning |
|---|---|
| `candidate` | Kernel check accepted and no excluded operation was observed; not a certificate or proof of emitter completeness |
| `unsupported` | Kernel check accepted but observed excluded operations or an excluded admission kind |
| `rejected` | Kernel check rejected, regardless of observed counters; error message retained |
| `unchecked` | Nested inductive admission was not checked by the current port |

Counters describe execution of the selected declaration-check attempt, including successful
operations inside speculative search branches, not minimal-witness requirements or source-node
occurrences. Caches can avoid executing repeated operations. If the opaque-theorem attempt fails
and the retry with theorem unfolding succeeds, both the per-declaration observations and aggregate
simple-declaration Stats use the successful retry, fixing the previous aggregate undercount of
theorem unfolds. If both attempts fail, the original failure and its observations are retained.
Diagnostic counts are independent of witness rollback: they do not certify or provide rule facts.

An excluded node can survive without executing a counted operation. For example, unfolding an
imported `c := f 7` while comparing `P c` with `P (f 7)` can finish by pointer equality without
inferring, expanding or comparing the literal. Such a declaration can be `candidate` even though
the v0 expression store cannot represent the literal (or a projection node). Materialization must
validate every reachable node kind, including unfolded imported bodies, and reject excluded nodes
unless a separately specified, justified translation removes them.

Labels are local to a declaration and do not propagate through dependencies. A candidate can use
a batch-local unsupported, unchecked or rejected declaration. Materialization must require an
admission provider for every batch-local constant fact, or explicitly move an eligible dependency
to the import boundary and bind its interface there. This report does not perform that selection.
The original v0 import schema covered only axiom, definition, theorem and opaque kinds. The v1
extension in section 11.8 supplies explicit inductive, constructor and recursor import kinds;
they never silently acquire a simple import kind.

For inductive blocks, the report records one admission marker per exported member. Checked
non-nested blocks are `unsupported` for the base admission catalogue; nested blocks are
`unchecked`. A failed block marks its members `rejected` with the block error. Internal block
checker operations are not attributed to individual members; these markers are not a measurement
of those internal steps. Quotient declarations similarly contribute one quotient-admission marker.

The CLI option `--unsupported-report PATH` writes this JSON and a compact status count. Reports
are written even when a declaration is rejected; the existing kernel-failure exit code remains
1. Unsupported or unchecked fragment status alone does not change kernel acceptance or its exit
status. The flag may be combined with `--opaque-theorems`. It does not produce certificates,
change `Recording::admit_declaration` failure semantics, or attempt unsupported proof emission.
The report is a conservative selection aid for the delivered materializer and future A3 work. As in existing
check_all behavior, rejected declarations are still added for checking dependents: a later entry
is assessed against that current environment, not a claim that all its imports have been verified.
The CLI rejects unknown options, extra input arguments and invalid report arguments with exit 2.
`PATH` is a file path; `-` is rejected (use `./-` for that literal filename). Output is opened before
loading/checking and truncated only when writing the completed report. Report open/write/flush
failures produce a diagnostic and exit 2; successful report I/O preserves the kernel exit codes.

Tests execute literal typing, projection typing, iota, quotient reduction/admission, Nat operations,
structure eta, unit-like equality, a checked empty inductive and an unchecked nested block. They
also cover candidate/rejected separation, no counter leakage, JSON determinism, successful retry
selection against a direct successful run, retention of the original error/counters when both
attempts fail, failed-block error markers, literal expansion/offset counters, unobserved literals
under delta and unsupported dependencies, CLI output and report I/O failure exit status. Some
operation fixtures use synthetic imported metadata to isolate a kernel path; they are not full
Lean-environment or certificate proofs.

### 11.7 Recorder measurement (A2)

The opt-in `recorder-metrics` feature and `recorder-profile` release example measure synthetic
shared DAG substitution, nested-binder inference, repeated carried-type walks and retained
admission batches. The report in `docs/reports/recorder-profile.md` includes reproducible commands,
60 raw samples, row/array sizes, RuleInstance JSON sizes, traversal visits, transactional memo-insert
key clone volume,
journal reserved/payload peaks, live requested heap deltas and retained arena/local counts.
Instrumentation is disabled in default builds and is diagnostic state outside rollback; the
thread-local journal counters require one active recorder per thread and reset outside transactions.
Lookup-key, row and checkpoint scope copies are included only in aggregate heap/allocation figures;
the fixtures use scopes of at most one parameter. Wider scopes and separate clone attribution
remain planner/optimization follow-ups.

On these families, memoization gives linear witness-row growth while repeated fvb/scope validation
visits grow approximately quadratically. Admission journals clear per declaration, but witness
storage and retained arenas grow across batches. The report distinguishes requested heap from RSS,
net retained memory from witness-only memory, and instrumented timings from production overhead.
This closes synthetic measurement only. Real supported Init/library workloads, safe traversal reuse,
and explicit batch time/heap budgets remain open in the planner item; no library-scale budget is
inferred from these results.

### 11.8 Certificate materialization and emission (A2)

`certificate::Boundary`, `Batch` and `emit_selected` translate scoped recorder events into v1
certificates. Types, values, levels, explicit snoc cells, slots and axiom sets receive local ids;
attributes, axiom unions and boundary hashes are recomputed. Source and target universe contexts
use the same per-field mapping as recorder validation. Closed parameter-free terms share ids
across scopes; snoc cells share ids by children. Free variables retain typed handle identity.
Wire stores have one provider and tag zero, with contiguous sequences and children before parents
within each store. Imported/admitted slot cycles do not impose a cross-store identifier order.

The selected API admits exactly the requested simple declarations and errors on any emission or
materialization failure. Unselected dependencies become explicit conditional imports when their
interfaces are representable. A frozen manifest prevents conflicting interfaces for a name across
the batch; used constant facts are checked before subsequent admission, and every materialized
slot is checked against the original interface. The recorder's arena-retention stamp is also
checked before translation. Slot-root digest rows are emitted; per-node hash AIR expansion is A4.

A2 extended the imported interfaces: inductive and constructor scalar fields follow the
existing info hashes; recursors carry their scalar fields and ordered REC_RULE digest payload.
They provide only ConstType. Only definitions may bind an imported value, and values are opened
when a recorded delta step uses them. Quotient interfaces and inductive admission were outside
this version. All reachable local nodes, including bound imported bodies, must use the eight
base forms. A source theorem with a hidden literal is rejected during materialization even if
execution counters observed no excluded operation.

`vlean-certify` emits JSON or bincode from checked-in Lean/export fixtures.
`--all-supported` is a coverage mode, emitting independent conditional certificates per supported
simple declaration with a manifest of successes/failures. Optional recorded-row caps distinguish
resource-limited attempts; deterministic index shards partition independent scan work. These
limits do not apply to normal selected batches by default. This is intentionally separate from
module-sized selected batches and is not a closed or linked proof of Init. It discards kernel
scratch only after the independent certificate owns wire data. The full procedure, limits and
results are in `docs/reports/certificate-emission.md`; real derivation acceptance remains A3.
The Init target set is computed independently of emission diagnostics by
`certificate::target_evidence`. A simple axiom, definition, theorem or opaque declaration
belongs exactly when (a) a fresh pure checker accepts it with theorems opaque and no excluded
fragment observations, (b) its own type and value contain only the eight base forms,
(c) every body actually delta-unfolded by that checker contains only base forms, and
(d) its transitive import type interfaces are base-form expressions, refer to existing
constants, and contain no quotient interface. Clause (c) uses the pure checker's recorded
set of unfolded constant names, including cached unfoldings; it does not consult recorder
errors. Clause (d) checks imported types transitively; unused definition bodies need not be
opened. Inductive, constructor and recursor interfaces remain eligible conditional imports.

Every scan entry contains target evidence (candidate flag, target flag, failed clause,
failing subject and unfolded names), one classification, a reason and an explicit row budget.
New scans use certificate_emitted, outside_target_by_predicate, resource_limit and
recorder_defect. The recorded v9 manifest uses these current labels directly. The failed
clause is the reason for exclusion, not a failure cause.
The `error` strings diagnose attempted reconstruction; outside-target defects cannot
be ruled out by these labels. The summary groups those strings as diagnostic text,
not as a classification. Target failures are classified by their actual cause. Classification reads the recorder's
explicit cap-hit state, which survives witness rollback and resets when a new limit is set;
diagnostic text does not determine resource classification. The uniform v9 scan budget of
1,048,576 rows per declaration bounds live recorder rule events, including structural and
speculative events until rollback; this budget does not bound output bytes, wire-store rows
or runtime. Normal selected batches have no default row cap. Output/manifest failures propagate as process errors, never successes.

`compareLex.eq_1`, `OrElse.recOn` and `HAnd.noConfusionType` success regressions are enabled.
`Std.Rci.size.eq_1` remains an unchanged ignored success assertion with evidenced projection
representability classification: kernel-ordered substitution reaches Proj(61,0,4). A projection
cannot occur in any expression carried by certificate v1, even if the kernel never executes it.
The complete rescan and cohort accounting are recorded in `docs/reports/certificate-emission.md`
and its machine-readable summary. The final scan has 23,327 candidates and a 22,688-declaration
target set: all 22,688 emitted, with zero remaining resource limits or recorder defects.
The single full v9 scan at commit `682d3feeda480854af8d07954c2b6d66eb6dbef7` used
1,048,576 live rows (2^20) uniformly for all 59,979 declarations, providing headroom
above the observed 261,853-rule maximum. Entry-by-entry comparison with v8 found the
same emitted set and all 22,758 certificates byte-identical.
The 639 excluded candidates fail unfolded-body representability (386) or import-interface
representability (253). These conservative exclusions name extension requirements for the
kernel path; 28 excluded candidates still have alternate base derivations. The full scan emits
22,758 certificates, including 42 outside the candidate cohort. The remaining 37,221 entries
are outside the target by predicate (including inductive admissions); their error
strings are diagnostics of attempted reconstruction, not established causes. No target transitivity-only
failure was identified. Emitted rule rows have median 631, 90th percentile 3,166,
99th percentile 14,448 and maximum 261,853 (nearest-rank percentiles).
The final output is `target/init-certificates-v9`; its complete 59,979-entry manifest has SHA-256
`5af8ed36b563d6771a8015f6e6dff9caac2fa868c49954879c4374c38030bb74`,
with summary `docs/reports/init-certificates-v9.json`. These are independent conditional certificates, not a
closed proof of Init. The certificates pass transport, field-shape and exact ranked-premise
identity/provider/rank auditing only. The inspector does not replay structural relations,
recompute store attributes or hashes, or check freshness. Changing `d` from 1 to 0
on an `exists_true_left` defeq-eta row still passes that transport, field-shape and
ranked-premise identity/provider/rank audit; A3 must reject it.

Closed against the operational target set of decision 44, a draft choice awaiting the owner's
confirmation. This target excludes 639 kernel candidates whose kernel path needs projection or
literal nodes that certificate v1 cannot carry (386 by unfolded body, 253 by import interface); 28
nevertheless emit. Three of the four named regressions are enabled; `Std.Rci.size.eq_1` remains an
ignored success test, reclassified as such an extension requirement and not fixed. The measurements
show full coverage of that predicate, not of every base-derivable declaration.

### 11.9 Native certificate replay (A3)

`vlean-refcheck` consumes the v1 certificate and shared field inventory. It checks same-store
identifier order, recomputes attributes and axiom-set unions, and validates every structural row
against its constructor and exact structural premises. Recursive structural dependencies decrease
on input ids. The checker validates ranked rules in increasing rank, with exact messages
at each selected premise rank. Each admitted slot needs its own admission fact. Only an
import with the corresponding digest binding provides a rank-zero constant fact.

The shared intake profile uses 30-bit wire store ids and 28-bit natural fields (section 11.18). Rank width defaults to 28 bits
and can be narrowed with `check_with_rank_bits` or `--rank-bits`. Rank zero belongs to imports.
Circuit widths remain in Appendix E. The native digest walk detects cycles across admitted
slots and expressions. With valid import bindings it returns the ordered import and export
cores, the zero-seeded import chain, and the export root.
The caller authenticates imports. Opaque and
block-member address provenance stays conditional on the import core.

Phase A's ten exports, the five selected Init exports, and the two eta fixtures replay and
produce the same commitments as the importer. The complete v9 scan above contains 22,758
certificates, including all 22,688 operational targets. All replayed successfully. A3 tests
exercise incorrect types, rank cycles and width, missing ranked and structural premises,
incorrect store attributes and import bindings, and eta freshness and domain equality. The
paper context-extension argument is in the rule catalog, section 4. Section 7 documents the
open sort and pi injectivity obligations behind unique typing and subject reduction, and the
unfinished lean4lean environment model for valid inductive imports.

### 11.10 Naive kernel circuit (A4)

At A4, `vlean-circuit` registers 141 AIRs. Each of the 98 wire rule names has its own AIR and static
interactions. The three digest assertions look up facts from additional per-constructor
digest AIRs. The shared Rust helpers build polynomial constraints and fixed-position
interactions. All consumers constrain the lookup count to be Boolean. Each provider has a
multiplicity column that is zero outside its active rows. Optional judgment premises use
a constrained comparison of the actual identifiers. Judgment providers check positive
conclusion ranks, and consumers check the exact premise message at a smaller rank.

The A4 profile uses 28-bit identifiers, ranks, and naturals. A single 16-bit table checks a
low limb and a high limb, with the high limb scaled by 16 in a third lookup to enforce its
12-bit width. The resulting bounds also keep differences away from BabyBear wraparound.
Expression, level, and array store edges decrease within their own identifier spaces.
The expression store has four providers, one per arity, using `seq * 4 + tag`. The level,
array, slot, and axiom-set store buses have one provider each. Their principal messages
include the following fields.

| Bus | Message |
|---|---|
| Expression | `id, kind, x, y, z, lbr, fvb, lpb, ax` |
| Level | `id, kind, x, y, lpb` |
| Expression array | `id, snoc, prefix, entry, len, lbr, fvb` |
| Level array | `id, snoc, prefix, entry, len, lpb` |
| Slot | `id, kind, u, type, value, has_value, ax, rank, name_digest, address` |
| Axiom set | `id, length, opened, digest` |

The prover repacks certificate IDs in ascending order into the circuit's store layout.
Digest rows compute the tagged header and the payload chain using the Poseidon2 compression
table. Level lists carry the raw chain of their prefix. Axiom-set openings use a uniquely
ordered table keyed by set ID and member position. It hashes each prefix, compares successive
addresses in canonical lexicographic order, and provides membership. Set union checks
inclusion of each operand in the output and inclusion of the output in the union of the
operands. Digest equality and the empty set allow the corresponding inclusion to skip an
opening. Set ID zero denotes an explicit circuit row for the empty set.

The required import AIR absorbs every active row into the zero-seeded chain. The opening
for each import binds the slot and core to a row in that chain. It exposes a rank-zero
constant fact only when the matching type or definition body is bound by digest. Axiom,
theorem, and definition import addresses are recomputed from their openings. Opaque and
block-member addresses are commitments of the imported core. The required export AIR reads
the canonical tree over the prover-selected sequence of cores computed during admission.
Section 8.11 describes the ordering guarantee. The prover uses the spike's symbolic
interaction evaluator to generate the Poseidon2 trace and fill every multiplicity.

The Phase A, selected Init, and eta fixtures agree with A3's public commitments. The AIR
debugger rejects all A3 roadmap mutations. A native CPU proof of `idProof` verifies with the
backend test parameters. The complete Init v9 replay and import-provider audit are recorded
below. These checks operate on independent conditional batches.

All 22,758 v9 certificates passed the AIR debugger. Every export core agrees with both
the A3 result and the pinned Init export processed by `vlean-import`. The batches have
18,550 distinct import cores across 301,957 import occurrences. Checked certificates
provide 9,909 of those cores. All 8,641 remaining cores match declarations classified as
outside the v9 target predicate. Their provider evidence remains open for later linking.
The audit lists each unresolved core, its declaration and reason, and its occurrence count.
See `docs/reports/init-circuit-v9.json` for the machine-readable summary.

To reproduce, build the `vlean-circuit` release example `replay` and run it with
`--scan` followed by the emitted files from the v9 manifest. Keep a separate output file
per worker before concatenating the results. Run the same example with `--index`
followed by the pinned Init NDJSON export. Run the release `vlean-refcheck` over the same
certificate paths to produce the A3 replay log. Use per-worker output files for this log too.
Run `scripts/audit-circuit-providers.py MANIFEST REPLAY_TSV CORE_INDEX_TSV UNRESOLVED_TSV
--reference A3_REPLAY_LOG` to reproduce the complete JSON summary. The audit checks each
export against the importer and the reference replay, checks manifest coverage and import
counts, and writes the unresolved core list.

The 141-AIR inventory exceeds the app preset's stated bound of 100 AIRs. Ten checked
Init certificates also activate more than 100 AIRs, with a maximum of 105. The maximum
total padded row count is 656,840. The A4 key has 10,863 main columns in total. The
per-AIR maxima are 550 columns, 394 constraints, and 116 interactions. The A4 tests use
backend test parameters. Phase D tracks fitting a production security parameter budget.
With the inductive rules of milestones C1 and C3 the inventory grew to 313 AIRs, above the
recursion verifier's limit of 256; selector groups of the cold-path rules bring it to 195, and
198 with the AIRs of the nested seal. The natural-comparison group added one AIR. Removing the placeholder boundary AIR brought the count back to 198 (section 8.13).
The measured A5 proving baseline and its parameter assumptions are in section 8.12.

### 11.11 Constructor-free inductive admission (C1)

Selected emission via `vlean-certify --export` supports a singleton inductive with a syntactic
sort type and zero term parameters, indices, and constructors. Arbitrary scoped universe
parameters are allowed. The recorder checks the exported block with the port and publishes the
type and recursor together at one positive rank. Callers choose which member cores to export.
The transport stays at certificate v1. The reference checker and AIR derive the same member
addresses, infos and empty axiom sets under the fixed hashing specification. The kernel key
has 11 additional optional AIRs. The deployed proof parameter budget remains open.

The recursor is derived by verifying its exact binder and application structure against the
inductive's slot and by requiring the original universes shifted by one position. A closed
sort establishes the type's well-formedness. Constructor checks are vacuous and an empty
inductive always supports large elimination. Both members expose typing at their admission
rank. The existing ranked lookup enforces that any later use has a higher rank. See
`docs/rules.md` section 9.1 for the rule.

The accompanying membership and occurrence rules compute both Boolean outcomes from store
edges. Ranked Pi telescope opening records the prefix, fresh or shared locals, and the
substituted result. The block-relative digest relation computes the hash of a term with
respect to an explicit ordered array of type slots. The inductive application relation
checks shared parameters and block-free indices. Field positivity, block-free
higher-order recursive domains included, is checked by the `FamilyHyps` fold of staged
admission (the separate `Positive` and `Tele` relations of C1 were never consumed and were
removed). General admission still has to connect these facts to the certified
block metadata and construct the corresponding recursors. Unselected block
interfaces remain conditional imports. The Phase A coverage scan continues to use its simple
declaration predicate.

The pinned Lean fixture `tests/lean/InductiveAdmission.ndjson` checks native port admission
for recursive, indexed, mutual and structure cases. The circuit fixture checks the three
constructor-free types from `Init`, their recursors, and `eliminateEmpty` as a closed seven-export
batch. The native CPU proof uses the backend test parameters and is compared with the importer's
export commitment. Mutations test recursor-slot binding, the generated name and the level shift
through the native verifier. Reference replay and AIR debug also reject incorrect member ranks,
universe arities, axiom sets, values, and syntactic recursor types. Opus 5.5 review found no
soundness issue in the constructor-free rule.
Rerunning the full `Init` export through the hardened port checked 604 non-nested blocks and
57,942 simple declarations with zero failures and no theorem unfolding. One nested block
was reported unchecked.

### 11.12 Direct constructor admission (C1)

Singleton unindexed sort-valued types with no term parameters now admit ordered nullary
and unary constructors into the same kernel proof as the type and recursor.
The result sort must be uniformly positive or uniformly zero. The proposition case derives
small or large elimination from the constructor count and derives the K flag from the
sole constructor's arity. The positive-sort case supports a closed nonrecursive unary field
with an empty axiom set. Its typing and universe bounds are checked at earlier ranks. The
recursor's field domain is the original domain with shifted universe parameters. All block
members share one admission rank because the remaining shapes are established structurally.
The internal ranked AIRs `direct-nullary`, `direct-unary`, and `direct-field` range-check their
own rank and require it to be positive, like every generic rule AIR (section 12, item 6),
instead of relying on its equality with the slot's admission rank.
General telescope admission still requires the staged facts of section 8.9.

The witness provides parallel constructor and rule arrays. The AIR uses a prefix fold over
the two arrays to check the recursor's minor premises and build the spec and rule hash chains.
Constructor publication uses the completed block's context and exact array membership.
See `docs/rules.md` section 9.2 for the positional equations. The argument relies on the
standard inductive extension and the pinned Lean kernel's recursor construction
(`third_party/lean4-kernel/kernel/inductive.cpp`). The corresponding lean4lean
well-formedness model remains unfinished.

The closed fixture proves all member cores of `Nat`, `Bool`, the universe-polymorphic `Chain`,
`True`, a proposition with two constructors, and a proposition with a unary recursive
constructor. `NatBox` consumes the checked `Nat` interface from the same batch. The
universe-polymorphic `UniverseBox` exercises the shift of a nonrecursive field. Reference
and native circuit commitments are compared with the importer.
Opus 5.5 review found no soundness defect in the positive-sort admission.
Indexed, mutual, nested, and general constructor fields still require their respective
admission rules.

A separate `Init` sample emitted and replayed 21 inductive type exports with zero imports.
The batch still checked every constructor and recursor of the selected blocks. Reference
replay and AIR debug agreed on export root
`462b098029f05cc35999451d1a82e98f3880f0c455475b206589020e4cc6c812`.
The sample is reproducible by selecting the following types in the pinned export and
passing each name to `vlean-certify --export`.

```text
Nat Bool False True Ordering IO.TaskState Float.Model.UnpackedFloat.Sign
Std.Format.FlattenBehavior ByteArray.utf8DecodeChar?.FirstByte Lean.Meta.EtaStructMode
IO.Process.Stdio Lean.Meta.TransparencyMode Lean.Parser.Category Lean.Meta.ApplyNewGoals
IO.FS.Mode Empty IO.FS.FileType PEmpty Lean.Loop String.Slice.SplitIterator.PlausibleStep
Lean.Grind.NodeDef
```

### 11.13 Nested inductive admission (C3)

The recorder compiles each nested declaration into an ordinary checked mutual
family. It records discovery in Lean's traversal order, authenticates complete
source blocks, and checks specialization before restoring the original
constructor types and generated recursor types and rules. A specification fold
hashes the original types and constructors into the block address and collects
the block's axiom set. The public seal verifies the typed container recipes,
the original block address, and the axiom set, and starts two same-rank
publication chains with fixed-multiplicity links that publish every public
type, constructor, recursor, and rule (`docs/rules.md` section 9.3). The
original type facts used to type the recipes are scoped to the sealed admission
interval. Every one of these rules has an AIR, and
the proving entry point accepts nested certificates.

The private family has ordinary admission facts and its own addresses. Reference
replay permits a certificate to export those members as independently checked
declarations. The public nested types, rules, and recipes must be free of
private references, including projection owners.

**Rule form.** The seal `adm-nested-block` has constant width: it checks the
interval, the maps, the root, the recipes, and the axiom set, and looks up the
last link of the outer chain. `nested-publish-type` (an original type and its
recursor) and `nested-publish-aux` (an auxiliary recursor) are the outer steps,
one per public recursor, which also fold the specification chain that the seal
checks against the block address, so the published constructor segments are the
specification's; `nested-publish-ctor` (a rule of an original recursor,
publishing its constructor) and `nested-publish-rule` (a rule of an auxiliary
recursor) are the inner steps, one per rule. Each step reads only its own
fields, premises at smaller ranks, and the chain links. The reference checker
mirrors this: it no longer reads publication rows through global indexes, and
it requires every same-rank link to be provided and consumed exactly once after
replay (`Facts::finish_links`). It keeps each specification fact's accumulated
axiom sets next to the fact. Before replay it seeds the members' addresses from
the specification root, the constructor segments, and the recursor array of the
map seal; these are claims, like the circuit's slot address column, which every
publication row checks against the root authenticated by `NestedRoot` and the
row's position (`docs/rules.md` section 9.3). The completion fact `BlockDone`
carries the kind of seal: `adm-family-type` accepts either, `adm-family` and
`family-ctor` only a family seal.

**Measured** (2026-11-18, nested seal in rule form). The fixture
`tests/lean/NestedAdmission.lean` now also declares `SiteRose` (application
sites that are not nested occurrences: a full application with block-free
parameters, a container applied to too few parameters, a variable head, and a
lambda inside a field), `LetRose` (a `let` around a nested occurrence),
`SpecialRose` (a container whose constructor has a lambda and a `let` that its
universe instantiation walks), and two theorems that reduce by iota with
`Rose.rec` and the auxiliary `Rose.rec_1`. One batch of all 20 nested blocks
with every member (types, constructors, original and auxiliary recursors) and
the iota theorems replays in the reference checker and passes the AIR debugger
(all constraints and LogUp balance); every export core equals the importer's,
and the circuit's export root equals the importer's tree
(`nested_batches_pass_the_air_debugger_with_every_importer_core` in
`crates/vlean-circuit/src/tests/nested.rs`). Every nested rule of the catalogue
has honest rows in that batch that passed the debugger, except `linsts-proj`,
`nested-expand-proj`, and `nested-restore-proj` (elaborated constructor types
contain no primitive projection, and neither do the kernel's generated
recursors) and `limax-zero-l`, `-one-l`, `-same`, `-plain` (specializing a
container whose universe Lean accepts does not produce these `mk_imax`
branches; the relation tests cover them); the three nested blocks of the `Std`
scan reach none of these either. The batch `Rose` with `Rose.isLeaf`,
`Rose.isBare`, and the two iota theorems is proven natively on the CPU and
verified, with the export commitment of the importer (`native_proofs_match_importer_commitments`,
batch "Nested inductive with iota"). The batch has 8 imports and 9 exports and activates 107
AIRs with 80,004 padded rows, 13,693 main columns, 2,172,622 main cells, and 936,548 trace
interaction slots; the proof has 266,141 bytes. One release run with four Rayon threads took
196 ms for trace generation, 3.17 s for CPU proving, and 53 ms for native verification.

The pinned `Std` scan was re-emitted with the nested seal in rule form (1,022
blocks). The reference checker accepts all 1,022 with every export root
identical to the previous emission. The AIR replay accepts all 1,022, including
the three nested blocks `Lean.Syntax`, `Lean.Parser.Tactic.MRefinePat`, and
`Lean.Parser.Tactic.MCasesPat`, which the previous emission could only replay in
the reference checker; their circuit roots equal the reference checker's, and
every other root is unchanged. After the removal of the certificate version
(Appendix A, row 53) the scan was re-emitted again (`target/h4-std-scan`): 1,022
certificates, all accepted by the reference checker and the AIR replay, with
every export root of both identical to the previous emission.

Running the earlier nested AIRs on honest certificates for the first time found
one defect, in witness generation: the hash witness did not compute the
digests of the template tails and abstracted site bodies that
`nested-expand-reuse`, `nested-expand-new`, and `template-absent-step` look up
when those terms are not subterms of another hashed expression (exposed by the
extended fixture). No constraint of an earlier nested AIR rejected an honest
row. The negative tests mutate honest nested certificates in both checkers
(`crates/vlean-refcheck/tests/nested.rs`, `crates/vlean-circuit/src/tests/nested.rs`).

The honest recorder reproduces Lean's recursor infos. Specialization instantiates
the container's universes with the simplifying instantiation `LInstS` of
`docs/rules.md` section 3.10: one local rule per simplification of Lean's
`mk_max` and `mk_imax`, each a semantic identity, so the specialized universes
of any certificate are equivalent to the pure substitution. The honest recorder
records the branches the port takes and so reproduces the kernel's spelling. A
prover may choose another equivalent spelling. Different equivalent universe
expressions can yield distinct recursor infos at the same address. Every core
binds the address, info, and axiom set. The port recognizes unchanged universe
children (`update_max`) by hash-consed identifier, while the pinned kernel uses
pointer identity. Where the two differ, the recorder would emit a spelling that
is valid but differs from Lean's, with a different info hash. The pinned `Init`
and `Std` scans showed no such case, and every later `Std` re-emission reproduced
every export root of the first.

Before the simplifying instantiation, specializations whose universes the kernel
simplifies used the reference-only `nested-native-copy-*` rules, which reference
replay accepted by normalizing `max` and `imax` in both terms with a
hash-consing normaliser; both are gone. Before the seal in rule form the public
specification and publication rules (`nested-spec-*`, `adm-nested-block`,
`nested-publish-member`, `nested-publish-rule`) were reference-only, and the seal
replayed every member through global row indexes. An auxiliary recursor index
above 99 is rejected by both checkers, because the circuit spells `rec_k` with
at most two decimal digits. The nested block encoding is specified as
implemented in `docs/hashing.md` section 9 and proposed as final; it awaits the
owner's confirmation of decision 38 (Appendix A, row 52).

### 11.14 Adversarial certificates for inductive admission

Every other test certificate comes from the honest tracer, which emits a certificate only for a
declaration its port already accepted, or is a single-field mutation of one. A check that the
port performs but the trusted checkers lack would never be noticed. These tests build
certificates for inductive declarations **the kernel rejects** and check that the reference
checker and the circuit reject them too.

**Bad declarations.** lean4export cannot export a declaration Lean rejects, so each case appends
a hand-built block to the honest fixture `tests/lean/InductiveAdmission.ndjson`
(`vlean_trace::lenient::export`: a small term syntax written as export records; the block's
recursors are the ones the lenient port generates). The catalogue is
`vlean_trace::lenient::cases`.

**Lenient switches.** `vlean_trace::lenient::Check` names the port's acceptance checks for
inductive admission (type formation, same result universe, parameter telescopes, constructor
formation and parameters, field universe, strict positivity, constructor result
`is_valid_ind_app`, uniform occurrences, `elim_only_at_universe_zero`, the K flag, the port's
recursor-rule check, comparison of the generated members with the exported ones, fresh names,
closed nested parameters). With a switch on, the port carries on as if that check had passed and
the recorder attempts the certificate as usual. Further `Forge*` switches make the recorder write
the rows a malicious prover would write where it would otherwise refuse (a field presented as
plain, open argument domains, an index or parameter that violates `IndArgs`, rank 1 cited for a
false `LvlLeq` or `DefEq`, a type that mentions its block or does not end in a sort, the
exported instead of the constructed rule). The switches exist only with the test-only cargo
feature `lenient-admission`, which only the trusted checkers' dev-dependencies enable; no binary
or library entry point enters a lenient scope (`crates/vlean-trace/tests/lenient_unreachable.rs`,
`PORT.md`). The default behaviour is unchanged: the pinned `Std` scan re-emitted with the
release binaries is byte-identical to `target/h4-std-scan` (1,022 certificates), and a test
compares certificates emitted outside and inside an empty lenient scope.

**Classes.** For every case the ordinary port must reject the declaration with the intended
check (control K; all cases pass it, except the positive control, which the port accepts). Then:
*P*, even the lenient port cannot carry on (no recursor can be generated); *N*, the recorder
cannot write the rule rows, because a row needs the violated property (weak evidence, so every N
case has a forgery below where one could be built); *C*, a certificate is produced and must be
rejected by both checkers; *H*, a certificate is produced and accepted, but it certifies the
kernel's member: the checker recomputes the recursor's info from its construction, so the
exported (changed) recursor's core is not certified and every certified core is the honest
block's; *A*, a positive control the kernel accepts, certified as exported. **No certificate of
class C and no forgery is accepted by either checker.**

The reference outcomes are pinned in `crates/vlean-refcheck/tests/adversarial.rs`
(`bad_inductive_declarations_are_not_certified`,
`forged_certificates_are_rejected_for_the_forged_property`, `lenient_switches_are_off_by_default`;
each case is identified by its name), the circuit outcomes in
`crates/vlean-circuit/src/tests/adversarial.rs`
(`adversarial_inductive_certificates_fail_in_the_air_debugger`). The circuit replays traces from
the permissive witness generator, which keeps lookups without a provider, and asserts the
unbalanced bus or the failing AIR, besides the debugger's rejection. Only certificates are
replayed in the circuit, so P and N cases have no circuit column.

| Case | Declaration | Violated kernel check | Switches | Class | Reference checker | Circuit |
|---|---|---|---|---|---|---|
| `negative_occurrence` | inductive Bad : Type \| mk : (Bad → Nat) → Bad | strict positivity (`check_positivity`) | `Positivity` | N | recorder: nonpositive argument domain | — |
| `negative_occurrence_two_arrows_deep` | inductive Bad : Type \| mk : ((Bad → Nat) → Nat) → Bad | strict positivity (`check_positivity`) | `Positivity` | N | recorder: nonpositive argument domain | — |
| `negative_occurrence_under_definition` | def Neg (A : Type) := A → Nat; inductive Bad : Type \| mk : Neg Bad → Bad | strict positivity after head reduction (`check_positivity`, `whnf`) | `Positivity` | N | recorder: nonpositive argument domain | — |
| `positive_occurrence_under_definition` | def Pos (A : Type) := Nat → A; inductive Good : Type \| mk : Pos Good → Good | none: positive after head reduction (positive control) | none | A | accepts; certified cores = importer cores | accepts; export root = reference root |
| `occurrence_in_result_index` | inductive Bad : Type → Type \| mk : Bad (Bad Nat) | constructor result `is_valid_ind_app` (block-free indices, `check_constructors`) | `ConstructorResult` | N | recorder: block occurrence in an index | — |
| `occurrence_in_recursive_field_index` | inductive Bad : Type → Type \| mk : Bad (Bad Nat) → Bad Nat | valid recursive occurrence (`check_positivity`, `is_valid_ind_app`) | `Positivity` | N | recorder: block occurrence in an index | — |
| `non_uniform_parameter` | inductive Bad (A : Type) : Type \| mk : Bad Nat → Bad A | uniform parameters (`check_uniform_ind_occs`, `check_positivity`) | `UniformOccurrences`, `Positivity` | N | recorder: `IndApp` parameters do not match | — |
| `constructor_returns_another_type` | inductive Bad : Type \| mk : Nat | constructor result (`check_constructors`, `is_valid_ind_app`) | `ConstructorResult` | P | lenient port: no member at the result head | — |
| `constructor_result_wrong_parameter` | inductive Bad (A : Type) : Type \| mk : Bad Nat | uniform parameters and constructor result (`check_uniform_ind_occs`, `is_valid_ind_app`) | `ConstructorResult`, `UniformOccurrences`, `RecursorRules` | N | recorder: `IndApp` parameters do not match | — |
| `constructor_result_too_few_arguments` | inductive Bad (A : Type) : Type \| mk : Bad | constructor formation and result (`check_constructors`) | `ConstructorFormation`, `ConstructorResult`, `UniformOccurrences`, `RecursorRules` | P | lenient port: result shorter than the parameters | — |
| `field_universe_too_big` | inductive Bad : Type \| mk : Type → Bad | field universe (`check_constructors`, `is_geq`) | `FieldUniverse` | N | recorder: `LvlLeq` is false | — |
| `field_universe_too_big_polymorphic` | inductive Bad.{u} : Type u \| mk : Type u → Bad | field universe (`check_constructors`, `is_geq`) | `FieldUniverse` | N | recorder: `LvlLeq` is false | — |
| `mutual_field_universe_in_larger_sort` | mutual inductive A : Type \| a : A; inductive B : Type 1 \| b : Type → B end | same result universe and field universe (`check_inductive_types`, `check_constructors`) | `MutualUniverse`, `FieldUniverse` | N | recorder: `LvlLeq` is false | — |
| `mutual_different_sorts` | mutual inductive A : Type \| a : B → A; inductive B : Prop \| b : B end | same result universe (`check_inductive_types`) | `MutualUniverse` | N | recorder: `LvlLeq` is false | — |
| `type_not_a_sort` | inductive Bad : Nat (no constructors) | type formation ends in a sort (`check_inductive_types`, `ensure_sort`) | `TypeFormation`, `RecursorRules` | N | recorder: telescope does not end in a sort | — |
| `type_reduces_to_non_sort` | def NotSort := Nat → Nat; inductive Bad : NotSort \| mk : Bad Nat.zero | type formation ends in a sort (`check_inductive_types`, `ensure_sort`) | `TypeFormation`, `RecursorRules` | N | recorder: telescope does not end in a sort | — |
| `mutual_parameters_disagree` | mutual inductive A (n : Nat) : Type \| a : A n; inductive B (b : Bool) : Type \| b : B b end | parameter telescopes agree (`check_inductive_types`) | `TypeParameters`, `ConstructorParameters`, `RecursorRules` | N | recorder: no `DefEq` derivation | — |
| `constructor_parameters_disagree` | inductive Bad (n : Nat) : Type \| mk : (b : Bool) → Bad b | constructor formation and parameters (`check_constructors`); the type check fails first | `ConstructorParameters`, `ConstructorFormation`, `RecursorRules` | N | recorder: no `DefEq` derivation | — |
| `duplicate_constructor_names` | inductive Bad : Type \| mk : Bad \| mk : Bad → Bad | fresh member names (`add_inductive`, `environment::check_name`) | `FreshNames` | P | lenient port: block layout keyed by name | — |
| `prop_two_constructors_large_elimination` | inductive Bad : Prop \| a \| b, with a large-eliminating recursor | elimination universe (`elim_only_at_universe_zero`) | `ElimOnlyAtZero` | C | `adm-family-block`: incorrect elimination mode | AIR `group-admission` |
| `prop_data_field_large_elimination` | inductive Bad : Prop \| mk : Nat → Bad, with a large-eliminating recursor | elimination universe (`elim_only_at_universe_zero`) | `ElimOnlyAtZero` | C | `adm-family-block`: incorrect elimination mode | AIR `group-admission` |
| `prop_k_with_field` | inductive Bad : Prop \| mk : True → Bad, with k = true | K target (`init_K_target`) | `KTarget` | C | `adm-family`: incorrect K flag | AIR `group-family-member` |
| `mutual_prop_k` | mutual inductive A : Prop \| a : A; inductive B : Prop \| b : B end, with k = true | K target (`init_K_target`) | `KTarget` | C | `adm-family`: incorrect K flag | AIR `group-family-member` |
| `recursor_rule_differs` | inductive Good \| base \| next : Good → Good, rule rhs of `next` replaced by that of `base` | exported recursor equals the generated one (`add_inductive` / `check_rec_rules`) | `ExportedMembers` | N | recorder: constructed rule differs from the export | — |
| `recursor_num_motives_differs` | inductive Good \| base \| next : Good → Good, numMotives = 2 | exported recursor equals the generated one | `ExportedMembers` | H | accepts; certifies the kernel's `Good.rec` core, not the exported one | accepts; export root = reference root |
| `recursor_num_minors_differs` | inductive Good \| base \| next : Good → Good, numMinors = 1 | exported recursor equals the generated one | `ExportedMembers` | H | accepts; certifies the kernel's `Good.rec` core, not the exported one | accepts; export root = reference root |
| `recursor_num_indices_differs` | inductive Good \| base \| next : Good → Good, numIndices = 1 | exported recursor equals the generated one | `ExportedMembers` | H | accepts; certifies the kernel's `Good.rec` core, not the exported one | accepts; export root = reference root |
| `recursor_k_differs` | inductive Good \| base \| next : Good → Good, k = true | exported recursor equals the generated one (`init_K_target`) | `ExportedMembers` | H | accepts; certifies the kernel's `Good.rec` core, not the exported one | accepts; export root = reference root |
| `type_mentions_its_block` | inductive Bad : Bad → Type | type formation (`check_inductive_types`, `check_constant_val`) | `TypeFormation`, `RecursorRules` | N | recorder: the type mentions its block | — |
| `nested_loose_bound_variable` | inductive Bad : Type 1 \| mk : (A : Type) → List.{1} (A → Bad) → Bad | nested parameters closed (`elim_nested_inductive_fn::replace_if_nested`) | `NestedLooseBound` | P | lenient port: nested expansion does not terminate | — |
| `nested_occurrence_in_container_index` | inductive Bad : Type \| mk : @Eq Type Nat Bad → Bad | strict positivity: an index is not a nested site (`check_positivity`) | `Positivity` | N | recorder: recursive field targets another block | — |
| `nested_container_is_a_definition` | def MyList := List; inductive Bad : Type \| mk : MyList Bad → Bad | nested container is an inductive (`is_nested_inductive_app`, then `check_positivity`) | `Positivity` | N | recorder: recursive field targets another block | — |
| `nested_negative_occurrence` | inductive Bad : Type \| mk : (List Bad → Nat) → Bad | strict positivity of the auxiliary block (`check_positivity` after `elim_nested_inductive`) | `Positivity` | N | recorder: nonpositive argument domain | — |
| `nested_restored_recursor_differs` | inductive Tree : Type \| node : List Tree → Tree, auxiliary recursor rule rhs swapped | restored members equal the export (`add_inductive`, `elim_nested_inductive_result::restore`) | `ExportedMembers` | N | recorder: restored term differs from the export | — |

Forgeries take the case's export and switches, add recorder switches and possibly an edit of
the produced rows, so that the violated property is the only thing wrong:

| Forgery | Presents | Forged rows | Switches, edit | Reference checker | Circuit |
|---|---|---|---|---|---|
| `negative_field_with_open_domains` | `negative_occurrence` | `family-hyps-erased` whose opened argument domains mention the block | `Positivity`, `ForgeArgumentDomains` | `family-hyps-erased`: no `ArrayOccurs = 0` | bus `ArrayOccurs` |
| `negative_field_as_plain` | `negative_occurrence` | `family-hyps-plain` for a field that mentions the block (honest `Occurs` = 1) | `Positivity`, `ForgePlainField` | `family-hyps-plain`: no `Occurs = 0` | bus `Occurs` |
| `negative_field_as_plain_with_forged_occurs` | `negative_occurrence` | `family-hyps-plain` with the field's `Occurs` bit forged to 0 | `Positivity`, `ForgePlainField`, edit `forge_occurs_bits` | `occurs-pi`: incorrect occurrence bit | AIR `group-occurs` |
| `doubly_negative_field_with_open_domains` | `negative_occurrence_two_arrows_deep` | `family-hyps-erased` whose opened argument domains mention the block | `Positivity`, `ForgeArgumentDomains` | `family-hyps-erased`: no `ArrayOccurs = 0` | bus `ArrayOccurs` |
| `negative_definition_field_with_open_domains` | `negative_occurrence_under_definition` | `family-hyps-erased` after head reduction, argument domains mention the block | `Positivity`, `ForgeArgumentDomains` | `family-hyps-erased`: no `ArrayOccurs = 0` | bus `ArrayOccurs` |
| `negative_definition_field_as_plain_with_forged_occurs` | `negative_occurrence_under_definition` | `family-hyps-plain` with the field's `Occurs` bit forged to 0 | `Positivity`, `ForgePlainField`, edit `forge_occurs_bits` | `occurs-app`: incorrect occurrence bit | AIR `group-occurs` |
| `result_index_occurrence` | `occurrence_in_result_index` | `ind-args-snoc` appending an index that mentions the block | `ConstructorResult`, `ForgeIndexOccurrence` | `ind-args-snoc`: no `Occurs = 0` for the index | bus `Occurs` |
| `recursive_field_index_occurrence` | `occurrence_in_recursive_field_index` | `ind-args-snoc` appending an index that mentions the block | `Positivity`, `ForgeIndexOccurrence` | `ind-args-snoc`: no `Occurs = 0` for the index | bus `Occurs` |
| `non_uniform_parameter_application` | `non_uniform_parameter` | `uniform-target` / `ind-app` for `Bad Nat` with parameter `Nat` | `UniformOccurrences`, `Positivity`, `ForgeApplication`, `RecursorRules` | `ind-app`: no `IndArgs` from the shared parameters | bus `IndArgs` |
| `constructor_result_wrong_parameter_application` | `constructor_result_wrong_parameter` | `ind-app` for the constructor result `Bad Nat` with parameter `Nat` | `ForgeApplication` | `ind-app`: no `IndArgs` from the shared parameters | bus `IndArgs` |
| `mutual_parameters_forged_defeq` | `mutual_parameters_disagree` | `open-tele-snoc` reusing the `Nat` parameter for `Bool`, citing rank 1 for `DefEq` | `ForgeDefEq` | `open-tele-snoc`: no `DefEq` at the cited rank | bus `DefEq` |
| `constructor_parameters_forged_defeq` | `constructor_parameters_disagree` | `open-tele-snoc` reusing the `Nat` parameter for `Bool`, citing rank 1 for `DefEq` | `ForgeDefEq` | `open-tele-snoc`: no `DefEq` at the cited rank | bus `DefEq` |
| `field_universe_forged_leq` | `field_universe_too_big` | `family-fields-snoc` citing rank 1 for `LvlLeq(1, 0)` | `FieldUniverse`, `ForgeLevelLeq` | `ctor-field`: no `LvlLeq` at the cited rank | bus `Leq` |
| `polymorphic_field_universe_forged_leq` | `field_universe_too_big_polymorphic` | `family-fields-snoc` citing rank 1 for `LvlLeq(u+1, u)` | `FieldUniverse`, `ForgeLevelLeq` | `ctor-field`: no `LvlLeq` at the cited rank | bus `Leq` |
| `mutual_universes_forged_leq` | `mutual_different_sorts` | `adm-family` citing rank 1 for the universe equality of `Type` and `Prop` | `MutualUniverse`, `ForgeLevelLeq` | `adm-family`: no `LvlLeq` at the cited rank | bus `Leq` |
| `mutual_field_universe_forged_leq` | `mutual_field_universe_in_larger_sort` | rank 1 for the universe equality and for the field bound | `MutualUniverse`, `FieldUniverse`, `ForgeLevelLeq` | `family-fields-snoc`: no `LvlLeq` at the cited rank | bus `Leq` |
| `type_not_a_sort_at_level_zero` | `type_not_a_sort` | `adm-family` with result sort `Nat` and result level 0 | `TypeFormation`, `RecursorRules`, `ForgeSort` | `adm-family`: `result_sort` is not `Sort 0` | AIR `group-family-member` |
| `type_mentioning_its_block` | `type_mentions_its_block` | `adm-family-type` for `Bad : Bad → Type` | `TypeFormation`, `RecursorRules`, `ForgeTypeOccurrence` | no certificate: formation of `Bad → Type` needs a type fact for `Bad` below the block's first rank | — |
| `container_index_field_as_plain_with_forged_occurs` | `nested_occurrence_in_container_index` | `family-hyps-plain` for `Eq Type Nat Bad` with its `Occurs` bit forged to 0 | `Positivity`, `ForgePlainField`, edit `forge_occurs_bits` | `occurs-app`: incorrect occurrence bit | AIR `group-occurs` |
| `definition_container_field_as_plain_with_forged_occurs` | `nested_container_is_a_definition` | `family-hyps-plain` for `MyList Bad` with its `Occurs` bit forged to 0 | `Positivity`, `ForgePlainField`, edit `forge_occurs_bits` | `occurs-app`: incorrect occurrence bit | AIR `group-occurs` |
| `nested_negative_field_with_open_domains` | `nested_negative_occurrence` | auxiliary block field `(aux → Nat)` as `family-hyps-erased` with open domains | `Positivity`, `ForgeArgumentDomains` | `family-hyps-erased` (auxiliary block): no `ArrayOccurs = 0` | bus `ArrayOccurs` |
| `exported_rule_rhs` | `recursor_rule_differs` | `family-ctor` rule right-hand side replaced by the exported one | `ExportedMembers`, `ForgeRuleRhs` | `family-ctor`: the rule array entry is not the constructed rule (`Get`) | bus `Get` |
| `exported_restored_rule` | `nested_restored_recursor_differs` | `nested-restore-rule` result replaced by the exported rule | `ExportedMembers`, `ForgeRestoredTerm` | `nested-restore-rule`: no `CloseLam` for the claimed result | bus `CloseLam` |
| `nested_site_as_miss` | `honest_tree` | `nested-site-clear` (a miss) for the site `List Tree`, leaving it unexpanded | edit `site_as_miss` | `nested-site-clear`: no `ArrayOccurs = 0` for the parameters | bus `ArrayOccurs` |
| `auxiliary_copy_omits_constructor` | `honest_tree` | the auxiliary copy of `List` without its `cons` constructor (`nested-copy-ctor` row dropped) | edit `omit_constructor_copy` | `nested-ctors-step`: no `NestedCopy` for `cons` | bus `NestedCopy` |
| `duplicate_constructor_name` | `honest_pair` | the slot of `Good.next` renamed to `Good.base` | edit `duplicate_constructor_name` | `digest`: mismatch (weak: the name moves the block address) | AIR `direct-ctor-name`, bus `ExprHash` |

The C++ functions are those of `third_party/lean4-kernel/kernel/inductive.cpp`; the comparison
of generated with exported members and the recursor-rule check are the port's
(`crates/vlean-trace/PORT.md`). Not built: a forgery for the nested parameters with a loose bound
variable (the lenient expansion does not terminate, and no honest certificate has a replacement
site with a loose variable to relabel), for a container applied to too few parameters (no honest
certificate classifies a short application that mentions its block), for a constructor whose
result is another type or too short (no recursor exists to forge), and for a definition admitted
inside a block's admission interval and used in a constructor field (it needs every typing row of
the definition re-ranked). The duplicate-name forgery is weak: the name is hashed into the block
address, so renaming a slot changes every member address and the reference checker stops at the
first digest that depends on it (the circuit also flags the name table AIR `direct-ctor-name`).

**What this establishes.** The listed checks reject the listed bad declarations and forgeries in
both trusted checkers, each for the stated reason. It is not a proof that the trusted checks are
complete: other bad declarations, other forgeries of the same declarations, and kernel checks
not listed here are untested.

### 11.15 Coverage harness

The untrusted Linux driver uses Rust workers and a Python 3.11+ supervisor. Build it with
`cargo build --release -p vlean-coverage`. The baseline command is

```sh
systemd-run --user --scope -q -p Delegate=memory -p MemoryMax=20G target/release/vlean-coverage /root/vlean-ext/exports/init.ndjson target/coverage-benchmark-2/init --delegated-memory
```

The driver writes `units.ndjson` in dependency order and `summary.json` in a new directory.
Each batch checks one ordinary declaration or exports every member of one inductive block.
Later declarations may import an earlier declaration regardless of its result. Each record
lists its members. Size quantiles weight each certificate once. Declaration counts weight
each record by its member count.

| Class | Evidence |
|---|---|
| `ok` | Emission and reference replay succeeded. The export root matches the ordered importer cores, and every import core occurs in the importer. |
| `uncovered` | The refused recorder step lacks a rule (sections 12 and 13 of the catalogue), or only the theorem-unfolding retry succeeded. |
| `recorder-defect` | The opaque check accepted. Reconstruction failed at a covered step or returned an unclassified diagnostic (`other`). |
| `replay-reject` | Reference replay failed or a public commitment disagreed with the importer. |
| `resource-limit` | The recorder hit its live-row guard or the supervisor stopped the unit at its wall-time or private-memory cap. |
| `kernel-reject` | Both native attempts failed. |
| `not-attempted` | A worker exited unexpectedly. Its last reported phase is recorded. |
| `air-reject` | Trace generation, AIR debugging or the comparison of the two public digests failed. |

The native opaque check runs first, including on blocks. An opaque rejection triggers a retry
with theorem unfolding. On opaque acceptance, the worker attempts recording even when the
native path used a missing step. Successful reconstruction can find a different path. For
failed attempts the live-row guard takes precedence. Otherwise the classification
uses the typed refusal in the escaping recorder error. The iota probe preserves the
error from its failed premise when the oracle confirms that the application reduces.
A blocked projection or recursor major carries its refusal to the enclosing stuck
reduction. Native observations in `steps` are separate and include speculative search.

`--shard I/N` selects unit indices modulo N. `--air` also generates traces, runs the AIR
debugger and compares the public values with reference replay. Certificates are dropped after replay unless `--keep DIR` is given.
The defaults of 32,768 live recorder rows and 768 MiB of sampled private memory per worker
allow 16 moderately sized units to run concurrently. The 12-second deadline bounds repeated
search and rollback even with few live rows. Wall-limit outcomes depend on machine load.
Materialization adds rows after recording. The reported rule counts include those rows.

The importer and tracer read the file line by line. The loader releases importer expression
and digest tables before building the tracer arena. Long-lived Linux workers fork from that
arena, install only the preceding constants and roll back scratch after each unit. The input
expression index occupies shared pages. Workers intern scratch expressions separately.
SQLite spools out-of-order completions on disk while the supervisor continues dispatching.
The current driver streams the available ordered prefix to NDJSON. An interrupted run leaves
that prefix and the committed rows in `rows.sqlite` in the output directory.
With `--delegated-memory`, the supervisor places each fork in a separate Linux cgroup
before dispatching its first unit. Every 100 ms it reads the anonymous memory charge in
`memory.stat`. The loader retains the charge for inherited pages. A worker pays for
copy-on-write faults, its prefix and retained scratch. The whole-scope `memory.peak`
includes the loader, supervisor, all workers, kernel memory and file cache charged to the
scope. Without a delegated scope, the supervisor samples private clean and dirty pages
for the cap and sums PSS across processes for the peak. Start and end load averages
are the Linux one-, five- and fifteen-minute values. The unit deadline starts after the
worker installs its prefix. Interner inserts go into scratch tables separate from the
loaded export. Rollback removes temporary names by index.

On this host, 20 reads of `smaps_rollup` on an idle child sharing a resident 8 GiB
anonymous mapping with the parent took 111 ms at the median and 125 ms at maximum
(4 KiB pages, THP disabled for the mapping). Reading and parsing the loader cgroup's
anonymous charge took 25 µs at the median over 500 reads.

The pinned Mathlib export was written from `/root/vlean-ext/mathlib4` at
`7bf746699826b074a04d64a6144b9e50cc7f0279` with lean4export
`df81913eee5519d5a88ae5b0fd701b5298cc29ab`. The command was
`/usr/bin/time -v -o /root/vlean/target/coverage-benchmark-2/mathlib-export.time lake env /root/vlean-ext/lean4export/.lake/build/bin/lean4export Mathlib > /root/vlean-ext/exports/mathlib.ndjson`.
With no concurrent scan or build it took 509.98 seconds and peaked at 13,771,432 KiB
RSS. The file has 112,121,231 lines, 6,328,498,566 bytes and SHA-256
`e1b400ff20d16bd0146455dc09a1c984e4c6de7b9507e2a500fcca5f80e4fdfd`
(vlean checkout `62cf256`).

For the measured scans, prefix the coverage command with
`systemd-run --user --scope -q -p Delegate=memory -p MemoryMax=20G` and pass
`--delegated-memory`. To reproduce the reports, choose fresh output directories.
For each export, run the default scan into BASE. For Mathlib, select `--shard 0/50`.
For the Mathlib shard, the following commands select its capped units and combine the results.

```sh
python3 -B scripts/report-coverage-init.py BASE --select capped --output CAPPED.json
systemd-run --user --scope -q -p Delegate=memory -p MemoryMax=20G target/release/vlean-coverage EXPORT RAISED --indices CAPPED.json --delegated-memory --max-rows 1048576 --seconds 120 --private-mib 4096 --working-set-mib 20480
python3 -B scripts/report-coverage-init.py BASE --raised RAISED --output REPORT.json
```

For the raised-cap `Init` estimate, reproduce the measured prefix and the sample in
separate directories. The default scan produced 6,763 capped units. The original
raised pass drained its outstanding requests after its manifest reader was advanced
to EOF. All 967 completed units form the initial segment of that capped list.
A repeat can select the same prefix directly. Use the same raised-cap coverage command
above with PREFIX.json and SAMPLE.json as the index inputs.

```sh
python3 -B scripts/report-coverage-init.py BASE --select prefix --prefix-size 967 --output PREFIX.json
# Run the raised-cap harness into PREFIX using PREFIX.json
python3 -B scripts/report-coverage-init.py BASE --prefix PREFIX --select remaining400 --output SAMPLE.json
# For the archived partial sample, use the interrupted SAMPLE directory, including its SQLite spool and interruption metadata
python3 -B scripts/report-coverage-init.py BASE --prefix PREFIX --sample SAMPLE --output docs/reports/coverage-init.json
```

A full new run of the 400 selected indices would be a different measurement. For the archived interrupted sample, `interruption.json` records the command, resource readings and stop time. The original in-memory load averages were lost on interrupt.

The measured inputs under `target/coverage-benchmark-2/` are `init`, `init-raised`
and `init-raised-sample` for the `Init` report, `mathlib-native` and `native-retry`
for the native report, and `mathlib-shard`, `mathlib-shard-raised` and `mathlib-air`
for the emission shard.

For the Mathlib debugger selection, run the generator with
`BASE --select air200 --output AIR.json`. Run the harness with
`--indices AIR.json --air` into a third directory, and pass that directory with
`--air` when combining the scans. The generator checks the member lists of
all cap retries and checks the 200 AIR outcomes. It reads only the named directories.
Size distributions use nearest ranks among replayed certificates. The largest store
is the largest of expressions, levels, both array stores, axiom sets and slots.
Each block contributes one certificate to these distributions. Observation tables count
declarations once per observed step, weighting each block by its member count.

The superseded `Init` scan at `363dad9` reported 53,037 replayed declarations,
6,785 cap hits and 157 other failures. Its summary omitted tree cleanliness, and
its primary failure labels sometimes came from incidental native observations.
The two historical four-worker runs at a 60-second deadline matched each other.
The separate `Std` regression in section 11.13 was repeated on the retained 1,022
block certificates. Both checkers exited successfully and agreed on every export
root. The SHA-256 of sorted `path SPACE root LF` records was
`df76151835290a7a0d7648ec3bcc6e2bdf067682cfe16a5489db9c0be8116a27` for
each checker (`target/release/vlean-refcheck target/h4-std-scan/*.bin` and
`RAYON_NUM_THREADS=4 target/release/examples/replay target/h4-std-scan/*.bin`).
Run `python3 -B scripts/test-coverage.py` after building the release binary to
exercise the supervisor.

**Init default scan and raised-cap estimate from a partial sample.** The default run at `331e1aa`
classified all 59,979 declarations in 58,547 units, including 605 inductive blocks.
It used 16 workers for 1,133.128 s and peaked at 3.22 GiB. All blocks replayed.
The 51,605 certificates that also replayed in the historical scan retained identical
rule and store row counts. Nine retained certificate files also matched byte for byte.
The corrected classifier identifies all eleven default recorder defects as
structure-eta major mismatches. Their names are in the report.

At raised caps the 967-unit prefix is biased toward early `Init`. Its results are
measured separately. We drew 400 units uniformly without replacement from the other
5,796 using seed 20261119. Every default-capped unit in this export has one declaration.
The sample file was sorted by export index. Work stopped after the 268 lowest
sampled indices were contiguous in the output, ending at 41,023 of 58,546 (zero-based).
The seven additional completed rows in SQLite above 41,023 are preserved individually:
four replayed and three hit caps. The 1,840 capped units above the boundary have no
representative sample; 1,833 have no raised-cap outcome. There is no whole-export
raised-cap estimate or interval. The table estimates only the 42,450 declarations
through index 41,023. Of those, 967 plus 3,956 had hit a default cap.

For that range, the last sampled unit contributes its measured outcome. Conditional
on its index, the preceding 267 ranks of the original draw are a simple random sample
of 3,955 capped units. Expand their counts by 3,955/267, then add the boundary outcome,
the early stratum and known default non-capped outcomes within the range. The marginal
95% intervals invert exact hypergeometric tails, with a Bonferroni adjustment over all
400 possible stopping ranks. This accommodates interruption based on progress.
They quantify sampling uncertainty under the measured budgets; deadline variation is
additional. Totals and component estimates are rounded independently.

One worker exited during emission of `Int32.minValue_le`. The log recorded a stack
overflow and the scope reported zero OOM kills at interruption. Its original outcome
is included under other. The sample recorded 48 live-row hits, 37 deadline hits, one
private-memory hit and seven structure-eta major mismatches. No quotient refusal
occurred in the 268 ordered results.


| Outcome | Default measured | Raised prefix measured | Raised sample measured | In-range raised estimate [95% interval] |
|---|---:|---:|---:|---:|
| ok | 53,059 | 682 | 174 | 40,637 [40,186, 41,044] |
| resource-limit | 6,763 | 280 | 86 | 1,554 [1,160, 2,000] |
| uncovered | 146 | 0 | 0 | 126 [126, 262] |
| recorder-defect | 11 | 5 | 7 | 119 [32, 346] |
| not-attempted | 0 | 0 | 1 | 15 [1, 172] |

| Outcome | Capped remainder in range (3,956) | All default-capped in range (4,923) | All declarations in range (42,450) |
|---|---:|---:|---:|
| replayed | 2,564 [2,113, 2,971] | 3,246 [2,795, 3,653] | 40,637 [40,186, 41,044] |
| stayed_capped | 1,274 [880, 1,720] | 1,554 [1,160, 2,000] | 1,554 [1,160, 2,000] |
| refused | 104 [17, 331] | 109 [22, 336] | 245 [158, 472] |
| other | 15 [1, 172] | 15 [1, 172] | 15 [1, 172] |

The following counts identify the refused recorder step. Each raised Init column describes its measured stratum. The raised Mathlib column combines the shard and its retries.

| Refused step | Init default | Init prefix | Init sample | Mathlib default | Mathlib raised |
|---|---:|---:|---:|---:|---:|
| quotient-admission | 4 | 0 | 0 | 0 | 0 |
| quotient-import | 77 | 0 | 0 | 239 | 483 |
| quotient-reduction | 48 | 0 | 0 | 430 | 801 |
| string-literal-expansion | 4 | 0 | 0 | 0 | 0 |
| string-literal-major | 13 | 0 | 0 | 0 | 0 |
| structure-eta-major-mismatch | 11 | 5 | 7 | 0 | 1 |

Native observations count each declaration once per observed step. A declaration can contribute to several rows. The first table shows the two measured Init retry strata alongside the defaults.

| Native step | Init default ok | Init default capped | Init prefix ok | Init prefix capped | Init sample ok | Init sample capped |
|---|---:|---:|---:|---:|---:|---:|
| Nat.succ | 2,022 | 4,355 | 512 | 242 | 103 | 74 |
| beq | 1,270 | 3,888 | 431 | 229 | 85 | 68 |
| div | 7 | 296 | 13 | 29 | 0 | 5 |
| gcd | 3 | 3,220 | 370 | 207 | 73 | 53 |
| land | 174 | 132 | 13 | 6 | 2 | 6 |
| lor | 0 | 17 | 5 | 9 | 0 | 0 |
| mod | 171 | 657 | 39 | 33 | 13 | 17 |
| mul | 43 | 3,282 | 360 | 213 | 72 | 60 |
| pow | 532 | 1,123 | 56 | 51 | 29 | 21 |
| quotient-reduction | 0 | 14 | 0 | 0 | 0 | 0 |
| shiftLeft | 3 | 53 | 5 | 9 | 1 | 1 |
| shiftRight | 178 | 129 | 12 | 3 | 2 | 7 |
| string-projection-major | 1 | 2 | 0 | 0 | 0 | 0 |
| sub | 254 | 3,688 | 387 | 235 | 82 | 68 |
| xor | 0 | 19 | 0 | 0 | 0 | 0 |

| Native step | Mathlib default ok | Mathlib default capped | Mathlib raised ok | Mathlib raised capped |
|---|---:|---:|---:|---:|
| Nat.succ | 152 | 421 | 366 | 123 |
| beq | 136 | 317 | 315 | 94 |
| div | 0 | 11 | 2 | 9 |
| gcd | 0 | 107 | 64 | 43 |
| land | 44 | 40 | 72 | 12 |
| mod | 6 | 33 | 21 | 14 |
| mul | 1 | 271 | 131 | 87 |
| pow | 10 | 25 | 21 | 14 |
| quotient-reduction | 4 | 107 | 6 | 27 |
| shiftLeft | 0 | 2 | 0 | 2 |
| shiftRight | 44 | 40 | 72 | 12 |
| sub | 17 | 280 | 160 | 88 |
| xor | 0 | 1 | 0 | 1 |

Size distributions weight certificates once. For the Init raised-cap partial-sample estimate through index 41,023, the median and p99 use the inverse sampling fraction for sampled successes. The maximum in that column is the largest observed value.

| Rows per replayed certificate | Init default | Init prefix | Init sample | In-range Init raised estimate | Mathlib default | Mathlib raised |
|---|---:|---:|---:|---:|---:|---:|
| Rule median | 1,147 | 168,155 | 98,762 | 1,322 | 2,274 | 3,025 |
| Rule p99 | 26,969 | 994,277 | 916,461 | 508,996 | 29,640 | 471,614 |
| Rule maximum | 32,964 | 1,045,000 | 964,630 | 1,045,000 | 32,931 | 1,035,920 |
| Largest store median | 544 | 30,795 | 23,690 | 611 | 1,084 | 1,495 |
| Largest store p99 | 9,175 | 92,382 | 96,244 | 57,282 | 15,202 | 79,694 |
| Largest store maximum | 16,535 | 173,896 | 187,202 | 187,202 | 28,775 | 328,765 |

[Init default measurements and raised-cap estimate](docs/reports/coverage-init.json)


**Mathlib native survey.** All 722,128 units passed with opaque theorems, covering
739,452 declarations. The theorem-unfolding count is zero and the name list is empty.
The first scan at `f5739f6` took 769.550 s (11 workers, 15.75 GiB whole-scope peak).
Four declarations hit the 1 GiB private cap. All four passed in a one-worker retry
with a 12 GiB private cap at `d6271be` (465.664 s including a second load, 9.07 GiB
peak). The report contains the commands, load times, capped names and the per-step
declaration histogram. Rebuild it with `scripts/report-coverage-init.py NATIVE
--native-retry RETRY --output docs/reports/coverage-mathlib-native.json`.
[Mathlib native measurements](docs/reports/coverage-mathlib-native.json)

**Mathlib emission shard.** Unit indices divisible by 50 selected 14,443 units and
14,783 declarations from the 722,128-unit export. At default caps, 11,345 declarations
replayed (76.74%). Retrying all 2,754 capped units brought the replay total to 12,912
(87.34%). Quotient reduction blocked 801 declarations and quotient import blocked 483.
One recorder defect, `Std.IterM.forIn_filterMapWithPostcondition`, reached the
structure-eta major mismatch. Of the remaining 586 cap hits, 483 hit live rows, 101
hit time and two hit private memory. The 200-unit seeded AIR sample covered 206
declarations and passed every public-value comparison in 412.615 s.

With the loader ready, 13 workers classified 45.05 units/s at the defaults and three
workers retried 0.209 capped units/s. At the observed mix and concurrency, a full
Mathlib default scan would take about 4.55 hours. The capped-only second pass would
add about 183 hours (188 hours total). A single pass starting every unit at raised caps
would take roughly 195 hours. That last estimate uses the default non-capped
worker-seconds at raised concurrency. These are planning estimates: one systematic
shard provides no sampling-based confidence interval. Default replay shares in ten
consecutive equal-length export-index bands ranged from 72.8% to 83.4%. Large
declarations and wall deadlines make the raised-pass estimate particularly sensitive
to the selected indices and available cores. Full Mathlib emission is deferred until
accelerated Nat operations and quotients have rules.

The default shard, capped-only retry and AIR sample ran at `331e1aa` in clean trees.
Their whole-scope peaks were 11.67, 13.93 and 7.64 GiB. The loader shared a roughly
6.1 GiB resident arena. In the full native survey, prefix installation (including IPC)
took 0.392 ms at the median and 2.263 ms at p99; its maximum was 0.390 s. The sparse
native retry reached 0.545 s. Prefix construction was kept outside the checking deadline.
The release worker verified against the live shard process had SHA-256
`9560bbbef5e341e79babe1f02aeac36e17d2a73bbe1d98da3d92a5b9b88b80b8`.
[Mathlib shard measurements](docs/reports/coverage-mathlib-shard.json)

### 11.16 Literal Nat reductions

Lean v4.36.0 accelerates one unary and fourteen binary natural operations.
The recorder now covers all fifteen. The 13 additions include the forward
evaluation of `Nat.succ`. The inverse constructor rule serves a different
kernel step. `Nat.log2` reduces by its definition, including at zero.
The default numeral limit is 128 MiB. The pinned runtime charges a minimum of
one 64-bit machine word and rounds large values up to whole GMP limbs.
In the pinned x86-64 release (commit 611c117b), disassembly of
`lean_nat_size_in_bytes` in `libleanshared.so` shows an immediate return of
8 on the scalar branch. On the other branch `lean::mpz::size_in_bytes()`
loads the signed GMP limb count, takes its absolute value and shifts left
by three. The port previously divided bit length by eight and rounded down.
On the pinned executable, reduction of `Nat.pow 2 16777217` reaches the
kernel's size error. Literal typing and accelerated results and guards now
use the pinned size measure in the places specified in rules sections 6.1 and 7.1.

Two certificate conditions are stricter than kernel evaluation. The general
`red-nat-pow` rule charges the word budget even for base zero or one. The
separate `red-nat-pow-base` rule covers these bases. For forward successor,
`red-nat-succ-lit` requires a zero-endpoint carry chain of exactly
`max(len(pred), 1, len(result))` steps. The kernel computes the successor directly.

**Argued.** The new operand premises use identical expression identifiers or a
lower-rank `DefEq` proof to identify the operand with its literal. The kernel
calls `whnf` on each operand. Congruence of definitional equality permits
substitution of each certified equal literal in the primitive application.
The arithmetic relation on those literals therefore gives a definitionally
equal result for the original application. The older addition rule accepts
lower-rank reduction premises, which also imply definitional equality.

**Rule-row costs.** The formulas count the ranked reduction plus arithmetic
helpers for one call, before reuse. Expression-store, hashing, constant
premises and proofs that arguments equal literals have separate costs.
Write `n(X)` for a literal's digit count and `C` for one complete sum
(1 plus the maximum of its three digit counts). Write `P` for one complete
product. It costs one helper row when both operands and the result fit in one
digit. Otherwise, for the shorter operand's m digits, it costs
`2 + Σ(2 + max(n(U)+1, n(B), n(V)))`, where B is the inner operand and
U and V are consecutive accumulators. This is O(mn+1) for m by n digits.
Each C or P in a sum is evaluated on its own operands. For shifts,
`q = floor(B/24)`. For power, `h` is the exponent's bit length.

| Nat operation | Ranked rule after `red-nat-` | Helper rows and selector groups | Rule rows | Why the result is unique |
|---|---|---|---|---|
| succ | `succ-lit` | NatAdd in `group-nat-add`, root in `group-natural-comparison` | 1+C | The carry chain authenticates R=A+1. |
| beq | `beq-{true,less,greater}` | NatAdd in `group-nat-add`, root in `group-natural-difference` | 1 if equal, otherwise 1+C | Equal IDs authenticate equal literals and a positive difference proves unequal values. |
| sub | `sub`, `sub-trunc` | Same carry and difference groups as beq | 1+C | Either B+R=A, or a positive gap proves A<B and R is zero. |
| mul | `mul` | `nat-product-*` in `group-natural-product` | 1+P | Exact digit products with zero endpoint carries fix every accumulator. |
| div | `div`, `div-zero` | NatProduct and NatAdd in the product and add groups | 1 for divisor zero, otherwise 1+P+2C | A=BQ+T and T<B fix Q, and division by zero gives zero. |
| mod | `mod`, `mod-zero` | Same helpers and groups as div | 1 for divisor zero, otherwise 1+P+2C | Euclidean division fixes T, and modulus by zero gives A. |
| gcd | `gcd-{left,right}` | NatProduct and NatAdd in the product and add groups | 1+4P+C | G divides both inputs and its signed Bezout identity makes every common divisor divide G. |
| pow | `pow`, `pow-base` | `nat-power-*` and NatProduct in the product group | 1 for base 0 or 1, otherwise 2+h+ΣP | Each authenticated exponent bit fixes the square and optional multiplication from the preceding prefix. |
| shiftLeft | `shift-left`, `shift-left-zero` | `nat-shift-*` in `group-nat-logic-shift`, root in the difference group | 1 for zero input, otherwise 2+n(A)+q+1 | Adjacent bounded digit splits determine every output digit after the offset. |
| shiftRight | `shift-right`, `shift-right-zero` | Same shift helpers and groups | 1 when q≥n(A), otherwise 2+n(A)−q | The same splits recover all retained bits and exhaustion forces zero. |
| land | `land` | `nat-logic-*` in `group-nat-logic-shift`, root in the difference group | 2+max(n(A),n(B),n(R)) | Each output bit equals the conjunction of authenticated input bits. |
| lor | `lor` | Same logic helpers and groups | 2+max(n(A),n(B),n(R)) | Each output bit equals the disjunction of the corresponding input bits. |
| xor | `xor` | Same logic helpers and groups | 2+max(n(A),n(B),n(R)) | Each output bit equals the exclusive or of the corresponding input bits. |

**Measured coverage.** Every control used the 32,768 live-row, 12-second
and 768 MiB private-memory caps. Each AIR control used four workers. Counts
in the first three columns are admission units on Init shard 0/100. A mutual
block is one admission unit. The other columns refer to a fixed sample of
600 of the full Init baseline's 6,763 capped units. Its sorted index list and
the default-cap commands are recorded in the JSON report.

| Version | Shard ok, replay and AIR | Shard capped | Shard uncovered | Sample ok | Sample capped |
|---|---:|---:|---:|---:|---:|
| Shard at `d80892e`, sample at `331e1aa` | 515 | 68 | 3 | 0 | 600 |
| Milestone 1 | 523 | 60 | 3 | 90 | 510 |
| Milestone 2 | 524 | 59 | 3 | 103 | 497 |

With the final typing guard, all 586 classifications repeated in each shard
mode. The last 600-unit sample had 102 ok and 498 capped. One earlier success,
`BitVec.cpopNatRec_le_of_pos_le`, reached the 12-second emission deadline.
It replayed in 10.87 s in a one-worker default-cap retry with the original
11,265 rows. A combined replay and AIR retry reached the deadline during AIR.
The debugger accepted the saved certificate in a separate run. The sample
counts exclude retries.

The replay and AIR index sets agreed in all three runs. Every previously
passing unit remained in the passing set. Milestone 1 initially expanded
the same operand equalities repeatedly on `UInt64.zero_xor`. Reusing
certified equalities in the same recording scope restored that unit.
In the fixed sample (seed 20261119), 475 and then 462 units reached the row
limit. Both milestones had 35 timeouts. The harness reports completed row
counts for successful units. Recovered units had median/maximum rule counts
20,628.5/32,637 (90 observations, lower median 20,500) after milestone 1 and 6,787/32,420 after milestone 2.
Among the remaining caps, 393 and then 382 units had observed steps. The
most frequent were succ (373/367), beq (322/321), sub (315/309), gcd
(288/288) and mul (280/276). These overlapping observations record kernel
activity. They do not measure how many certificate rows each operation used.
In a follow-up sample of eight milestone 2 live-row failures (seed 20261120),
two replayed at 62,276 and 86,222 rows, five reached 131,072 live rows, and
one reached the 45-second limit. Question 9 remains open for large products.

Mathlib shard 0/50 at default caps replayed 11,405 of 14,783 declarations,
up from 11,345 at `331e1aa`. Cap hits fell from 2,769 to 2,709. The 669 uncovered
declarations comprised 430 quotient reductions and 239 quotient imports.
All 60 changed units went from capped to replayed. The scan took 746.2 s
and peaked at 11.63 GiB in its 20 GiB memory scope. It used the milestone 2
binary from a dirty checkout at `b2aefe7`, before the final literal-typing guard
at `089d2dd`. This scan ran replay only. The final Init runs recorded a dirty
checkout at `22ccbb3`. Its committed Rust changes since `089d2dd` are confined
to tests, alongside edits to `docs/rules.md`. The run metadata does not identify
the uncommitted differences.
The independent final-key regression checks included the 1,022 pinned
Std blocks. Every reference and AIR export root matched the prior corpus.
The sorted `index.bin root` list for the original 515 Init successes also retained
its step 4 SHA-256 (`d5892e58…17843567`).

The final app(24) key verified Init unit 25900 with 32,083 rule rows,
7,005,464 padded cells, maximum height 65,536 and one stacked column.
The measured pass-through had 30,007,433 padded cells, maximum height
262,144, and 15 of the leaf preset's 2,048 stacked columns. The earlier
pass-through used 13. This is the same single-unit shape used in section
10.4. The full-height and second-level measurements are scheduled in step 12.
[Measurements, sample indices and review resolutions](docs/reports/nat-accelerations.json)

### 11.17 Recorder cost

**Measured before recorder changes.** A fixed draw with Python seed 2026111909 selected
40 of the 498 remaining caps in the step 5 Init sample and 20 caps in the original
Mathlib shard. The diagnostic caps were 1,048,576 live rule rows, 120 s and 4 GiB
private memory. Counts below are pooled over the 29 Init units that replayed.
Three units hit the row cap, seven timed out, and one reached the existing
structure-eta major mismatch (index 47847, class `recorder-defect`). Their missing certificates have no final row counts.

| Cause ranked by exact duplicate rows | Duplicate rows | Share of 5,742,632 rows |
|---|---:|---:|
| Repeating a reduction, including lifting a step through an application and composing steps | 2,271,161 | 39.5% |
| Rebuilding application spines, applying argument arrays and concatenating arrays | 686,065 | 11.9% |
| Rechecking or inferring a type already derived in the same certificate | 529,244 | 9.2% |
| Repeating an oriented equality derivation | 62,467 | 1.1% |
| All other exact duplicates | 15,624 | 0.3% |

An exact match includes rule, output rank, every field and all premise ranks.
Another 3,740 nonidentical rows reached the same base judgment, ignoring its
rank. For example, in `Nat.min_assoc._f` the reduction on wire expression 3471
to 3544 occurred 984 times. The equality on expressions 7693 and 7704 occurred
126 times, with at least 298 rows in its expanded ranked premise tree. These
subtrees overlap. Expanding a shared premise once per use counts more work than
replaying the actual certificate. Section 8.2 permits one provider for any number
of identical ranked lookups. Reuse requires returning the provider's actual rank.

| Timed region ranked by worker seconds | Seconds | Share of 698.0 emission seconds |
|---|---:|---:|
| Free-variable bound traversal (`fvb`) | 371.4 | 53.2% |
| Remaining work, including reconstruction, allocation, validation and rollback | 217.6 | 31.2% |
| Universe-scope traversal in `operation_scope` | 82.1 | 11.8% |
| Materialization outside the slot scan | 16.2 | 2.3% |
| Looking for a value-opening row for each slot | 10.7 | 1.5% |

The release profile counts calls and nodes in thread-local counters. Three plain
release emissions took 11.05, 4.45 and 4.34 s against 14.98, 6.77 and 4.94 s
with counters, respectively (Init indices 3376, 4241 and 11233). The timed
regions include instrumentation overhead. A rule family has no independently
measured time share. There were 90,496,175 attempted row pushes, including
rollbacks, against 72,095 native `Stats::bump` events in these 29 declarations.
Their ratio is 1,255.2. The kernel counter covers selected checking and reduction
events. The 72,095 native events were counted during the standalone native check.
Including kernel calls during witness generation gave 358,705 events. The two
event types have different costs.

Across all 40 Init units a separate native-only run measured 52,636 infer-cache
hits, 17,216 core and 9,765 full weak-head-normal-form hits, 3,986 equality hits
and zero equal-head failure-cache hits. The inference caches distinguish modes.
The port uses unordered pairs for equality success and failed regular-head
argument comparisons. A witness cache must respect the direction of the
judgment, universe scope, and rollback of its provider.

The historical stack-overflow case `Int32.minValue_le` already replayed with the
step 5 rules before this work. It took 0.504 s to emit 17,067 rows under the
existing 1 GiB coverage-worker stack limit. Store row identifiers are assigned
from the length of an append-only vector. The measured linear search was the
`red-delta` scan over rule rows for each slot.

**Size left by exact-row reuse.** The 29 Init certificates have 2,178,071
distinct rule instances. Of these, 1,311,280 (60.2%) are `Inst` instances.
The substitution array and cutoff are part of each lookup. Even the closed
subterm case needs its own `inst-skip` provider for each distinct lookup.
There are 520,640 of those providers. On the same derivations, removing all
skip rows would reduce the distinct count by 23.9% (a factor of 1.31).
A rule design that could achieve this would let a consumer discharge an
`Inst(e,s,k)=out` lookup by checking `out=e` and `lbr(e)<=k` directly.
The consumer still needs its array and other side conditions. Additional
columns, lookups and range checks in consumers would need separate costing.
These counts describe the existing derivations. A different recorder search
can avoid creating some of the substitution requests in the first place.
Nine of the 29 certificates have at most 32,768 distinct rows.

Of 27,180 distinct unordered equality pairs, only 186 (0.68%) had an
earlier two-edge path through an intermediate expression when first emitted.
This counts graph opportunities, with no charge for typing the intermediate
expression, reversing an edge or sharing premises. It gives no measured
certificate saving for a transitivity rule. Decision 16 stays in effect.

**Measured across both exports.** The 20 raised-cap Mathlib units gave eight
replays, eight quotient refusals, two row limits and two timeouts. Pooling the
37 successful Init and Mathlib units gives the following ranking before fixes.

| Cause | Measured rows or time | Share of the corresponding total |
|---|---:|---:|
| Duplicate reduction providers | 2,679,281 rows | 34.6% |
| Duplicate typing providers | 1,118,150 rows | 14.4% |
| Duplicate Spine, Apps and Concat providers | 789,440 rows | 10.2% |
| Duplicate equality providers | 99,026 rows | 1.3% |
| Free-variable walks | 425.2 s | 53.1% |
| Remaining emission work | 232.0 s | 29.0% |
| Scope walks | 107.5 s | 13.4% |
| Materialization outside the slot scan | 21.9 s | 2.7% |
| Slot scans | 14.6 s | 1.8% |

Of 7,741,588 rows, 4,705,339 were exact repeats. Another 5,819 nonidentical
rows repeated a base judgment. Across these units there were 94,142,178
attempted row pushes and 84,565 counted native events. The archived binary
hash matched the live Init loader. The JSON includes the selected units, rule
histograms, store lengths, ranked subtree counts and native cache hits.
[Diagnostic measurements](docs/reports/recorder-cost.json)

**Measured effects.** Each row in this table uses the declarations that replayed
in both adjacent runs. All paired export roots matched. On the 37 common to the
first and final runs, rule rows fell from 7,741,588 to 2,429,745 (68.6%) and
instrumented emission fell from 801.2 to 169.5 worker-seconds (78.8%).
Times are sums of instrumented emission seconds. The profiling binary is built
with `cargo build --release -p vlean-coverage --features recorder-metrics`.
Run `cargo run --release -p vlean-coverage --example recorder-census -- CERT.bin`
on saved certificates to reproduce the per-rule census. The JSON records
the selection seeds, indices, binary hashes and per-unit results. The runs used the same
raised per-unit limits. Mathlib used one worker throughout. Init used three
workers before fixes, then three, two, one and three in the four successive builds.
The missing validation-only index also used one worker. Concurrent load varied.

| Change | Paired units | Rule rows before → after | Emission seconds before → after |
|---|---:|---:|---:|
| Scoped positive Check, Infer, Red, delta-step and oriented DefEq providers | 37 | 7,741,588 → 2,586,770 | 801.2 → 420.7 |
| Memoised Spine, Apps and Concat rows | 42 | 3,176,193 → 2,986,380 | 650.1 → 657.8 |
| Closed-subtree pruning and per-pass field validation | 42 | 2,986,380 → 2,986,380 | 657.8 → 240.2 |
| One value-opening index per materialization | 45 | 3,400,889 → 3,400,889 | 432.4 → 500.4 |

On matched units, the pruning change reduced the free-variable walk from 396.8 to
56.7 s and the scope walk from 55.4 to 3.2 s. The slot change reduced the indexed
region from 3.991 to 0.057 s. The one-worker slot control below isolates that
change from the differences in worker count. On the 37 first-to-final pairs,
attempted pushes fell from 94.14 to 43.43 million (53.9%). The final recorder attempted 17.9 pushes per retained certificate row. The
difference is about 94% of attempts. Materialization adds some rows, so the
difference gives only an approximate count of discarded pushes.

The operation cache introduced for this measurement lives for one kernel
reconstruction hook. Its key includes the ordered universe scope, arena handles and
operation mode. A checkpoint records the insertion count and rollback removes later
entries. The reduction shortcut requires a positive rank and a completed operation
without a pending refusal. Each hook starts with an empty operation cache. Section
10.20 describes the separate certificate-wide index of completed conclusions. Structural rows use the existing transaction journal. The type
and local-variable checks still run for reachable variables. Repeated field
validation shares results only while the arena, mappings and arrays are immutable.
The slot index records exactly the constants seen in committed `red-delta` rows.
There were zero native equal-head failure-cache hits in the Init sample and one
in Mathlib. No negative cache was added.

**Measured distributions.** Entries give median / p90 / p99 / maximum, using
nearest ranks on replayed certificates. The shard used the plain release binary,
and the diagnostic sample used the counters. Emission includes materialization.
The largest store is measured separately for each certificate.

| Population (certificates) | Rule rows | Largest store rows | Emission seconds |
|---|---|---|---|
| Init diagnostic before (29) | 123,184 / 510,280 / 655,481 / 655,481 | 26,880 / 81,470 / 88,633 / 88,633 | 14.976 / 80.607 / 106.247 / 106.247 |
| Init diagnostic after (34) | 49,593 / 177,960 / 308,563 / 308,563 | 24,521 / 83,622 / 142,116 / 142,116 | 3.313 / 35.287 / 99.537 / 99.537 |
| Mathlib diagnostic before (8) | 52,327 / 824,313 / 824,313 / 824,313 | 26,042 / 168,485 / 168,485 / 168,485 | 3.081 / 50.600 / 50.600 / 50.600 |
| Mathlib diagnostic after (11) | 44,708 / 106,536 / 117,639 / 117,639 | 33,042 / 51,383 / 66,906 / 66,906 | 1.325 / 2.739 / 75.370 / 75.370 |
| Combined diagnostic before (37) | 110,909 / 510,280 / 824,313 / 824,313 | 26,880 / 83,748 / 168,485 / 168,485 | 13.452 / 68.404 / 106.247 / 106.247 |
| Combined diagnostic after (45) | 48,502 / 173,638 / 308,563 / 308,563 | 26,212 / 81,407 / 142,116 / 142,116 | 1.759 / 35.287 / 99.537 / 99.537 |
| Combined diagnostic paired before (37) | 110,909 / 510,280 / 824,313 / 824,313 | 26,880 / 83,748 / 168,485 / 168,485 | 13.452 / 68.404 / 106.247 / 106.247 |
| Combined diagnostic paired after (37) | 43,363 / 163,047 / 184,951 / 184,951 | 24,521 / 77,047 / 88,330 / 88,330 | 1.504 / 10.681 / 35.287 / 35.287 |
| Init shard before (524) | 1,133 / 7,538 / 28,992 / 32,083 | 540 / 2,974 / 9,761 / 11,481 | 0.027 / 0.252 / 4.653 / 9.357 |
| Init shard after (541) | 1,038 / 6,037 / 21,292 / 30,899 | 569 / 3,372 / 11,460 / 17,177 | 0.010 / 0.082 / 2.317 / 5.043 |
| Init shard prior successes after (524) | 957 / 4,883 / 15,678 / 21,292 | 540 / 2,901 / 8,933 / 11,460 | 0.009 / 0.065 / 1.738 / 5.043 |

**Regression controls.** The unchanged four-worker Init shard replayed 524 of
586 units, with 59 cap hits and three refusals. Its first AIR run passed 523.
`Int.gcd_neg` timed out during emission and passed the isolated default-cap AIR
retry. An additional plain timing run reached the emission deadline at index
6900, which replayed in 9.34 emission seconds on retry. The shard's baseline
quantiles include that isolated timing. After the changes, both shard modes
passed the same 541 units, with 42 capped and three uncovered. All 524 prior
roots match. The 1,022 regenerated Std blocks match the archived reference and
AIR export roots. `Int32.minValue_le` passed at default caps with 10,113 rows.

Of the fixed 600 Init units, 218 replayed, 381 reached a cap and one reached
a quotient import refusal. All 102 prior successes replayed. The Mathlib
shard has 14,443 admission units containing 14,783 declarations. Replays
increased from 11,405 to 12,181 declarations. Cap hits fell from 2,709 to
1,723. Quotient refusals increased from 669 to 879 as 210 formerly capped
declarations reached that step. Every prior passing unit still replayed.
The historical Mathlib run used the dirty step 5 milestone at `b2aefe7`, before
`089d2dd` added a reference typing bound and changed refusal classification
(section 11.16). Both runs observed the same two uncovered subclasses. On
the 11,082 common Mathlib successes total rule rows fell from 57,317,641 to
41,585,740 (27.4%). The 524 common default Init successes fell from 1,577,963
to 1,032,095 rows (34.6%).
The elapsed rates were 19.35 and 17.29 admission units/s including loading,
or 39.12 and 31.98 units/s after loading. The earlier run had 13 workers and
a 20 GiB scope, the later run had 10 workers and a 14 GiB scope. Elapsed
times were 746.2 and 835.5 s. Load and concurrent work differed. These rates
do not isolate the effect of the recorder changes on throughput.

The final Mathlib run peaked at 11.50 GiB for the whole scope. Its supervisor
sampled worker-private anonymous charges every 100 ms. This includes retained
worker memory from preceding units. The sample captured 6,958 of 11,858
passing admission units, all 1,708 capped units and 743 of 877 refused units.
Shorter units can finish between samples. The per-unit table in the JSON
retains missing readings as null. Median / p90 / p99 / maximum sampled private
memory in MiB was 309.0 / 376.9 / 505.5 / 507.4 on replays and
308.4 / 376.8 / 506.2 / 590.2 on cap hits. Final Mathlib certificates had
2,167 / 13,858 / 29,458 / 33,351 rule rows. Materialization can append
opening and digest rows after the live recorder limit.

**Raised-cap tail.** From the 381 default caps in the fixed 600, a uniform draw of 200 without replacement (seed 2026111910) gave 161 ok, 3 recorder-defect, 35 resource-limit, 1 uncovered. The scan ran eight interleaved selections of 25. The JSON lists every index, outcome and completed row count. The rule-row distribution on replays was 76,525 / 177,880 / 391,362 / 444,282. A live-row cap bounds recording and a deadline bounds search. Either can precede a smaller successful derivation. A K proof at app(24) depends on padded AIR heights, stacked columns and the key’s other bounds. The number of declarations that exceed proof capacity remains unknown.

**Estimated scan times.** The default estimate charges one loader and multiplies measured post-load shard time by the shard modulus. The raised estimate replaces worker time for default caps with mean raised worker time in the sampled tail, then divides by measured worker utilization and raised concurrency. It includes prefix installation. Init uses 200 plain-release retries from the historical capped cohort. Mathlib uses the 17 instrumented diagnostic indices still capped on the final default shard. The mean raised worker costs were 30.76 and 12.81 seconds. The Mathlib estimate includes instrumentation overhead. The estimates assume those conditional tail costs apply to the full export and that worker utilization transfers across caps. Neither the systematic shards nor the concurrent timing runs supply an interval for total scan time.

| Full export | Estimated default hours (workers) | Estimated raised hours (workers) |
|---|---:|---:|
| Init | 1.04 (4) | 13.7 (3) |
| Mathlib | 6.38 (10) | 359.3 (1) |

These hours estimate classification at the stated thresholds. Work stops at a cap.
At three raised-cap workers the Mathlib estimate is 119.8 hours. One worker fit
the present 14 GiB scope after loading. The published 195-hour estimate used a
different estimator. Applying the present formula to all 2,754 historical
raised retries gives 205.8 hours at three workers (mean retry 14.34 s).
The fall in default caps from 2,754 to 1,708 contributes more than the change
in mean retry time. The new mean depends heavily on two of 17 observations:
index 302250 timed out at 120.1 s and contributed 55% of worker time, while
index 110150 took 75.5 s including its prefix. Different samples or worker
loads can materially change this estimate.

**What remains.** In the 45 final diagnostic certificates, 23,812 of
3,400,889 rows (0.7%) are still exact repeats. The scoped memo expires between
kernel hooks, and each transaction must supply all structural premises that survive
rollback. The final census has 2,070,629 distinct substitution providers
out of 3,377,077 distinct rows. Of these, 785,253
are distinct closed-subterm skip providers. On fixed final derivations, discharging only
those skips in consuming rules would lower the distinct row count by
23.3% (factor 1.30). The
consumer-side checks described above would require a rule change. The recorder uses
the existing catalogue. The final equality graph has 597 two-edge
opportunities among 44,636 distinct pairs (1.34%). Before the fixes the pooled
count was 366 among 56,074 (0.65%), and closed skips accounted for 23.4%
of distinct rows. Restricting the final numbers to the same 37 certificates gives
348 among 31,142 pairs (1.12%) and a 23.3% distinct skip share.
In the 11 final Mathlib replays the two-edge rate was 398/11,239 (3.54%). These
are candidate paths before midpoint typing or the cost of proving symmetry.

The raised-cap sample replayed 161/200 (80.5%). Of the 35 remaining cap
hits, 34 reached the deadline and
1 reached the live-row cap. Applying the observed
17.5% to the 381-unit sampling population gives an estimated
67 still capped at the higher limits. A normal approximation with the
without-replacement finite-population correction gives about 53–81 units at
95%. The 35 capped observations supplied 67.9% of all raised worker time.
These eight batches had two or three workers under variable load. Index 7269,
formerly capped in the eight-worker sample, completed in 11.20 s with 12,189
rows. Deadline outcomes depend on load. The names, phases, refusal classes,
row counts on completion and scope peaks are in the JSON. On the default Mathlib
shard, 1,647 of 1,708 capped units reached the live-row cap, 60 timed out in
emission and one timed out in replay. No final row count exists for an interrupted
emission.

**Slot timing control.** A one-worker, four-index Init control used the same profile
build settings, caps and inputs in the order before, after, after, before. Both
versions produced 529,484 rows per pass. Across the two passes per build, time
in the slot scan fell from 1.726 to 0.020 seconds and total materialization fell
from 5.000 to 3.580 seconds. Wall time outside materialization varied across
concurrent runs. The scope deadline ended the intermediate validation-only Init
run after 39 units. The remaining index (57893) ran separately at identical limits.
On the intermediate structural-only Mathlib build, `Primrec.snd` reached the
120-second emission deadline after taking 119.57 seconds on the preceding build.
The final build recorded it within the deadline.

**Measured K trace sizes.** For the smallest, median and largest final Init diagnostic
certificates, the 201-AIR app(24) trace builder gave the following dimensions. These
runs used the pinned backend's common-column stacked layout. Proof generation and
recursive verification were outside this measurement.

| Init index | Rule rows | Padded main cells | Tallest AIR (padded rows) | Common stacked columns |
|---:|---:|---:|---|---:|
| 48376 | 1,875 | 1,533,270 | range16 (65,536) | 1 |
| 42162 | 49,593 | 16,372,702 | range16 (65,536) | 1 |
| 42702 | 308,563 | 104,933,456 | expression-2 (262,144) | 7 |

During this work, the coordinator merged six step 5 review commits onto main. K now has 201 AIRs and a new verifying key. The four-worker Init
AIR gate on this key reproduced all 541 passing indices and roots. All 1,022 Std
reference roots also matched this AIR run, as did the extra raised-cap diagnostic
certificates listed in the JSON (five of 45). The default Mathlib shard ran the
reference checker only. The root comparisons verify exported commitments.
Row equality and store lengths are separately reported on matched stages.
The JSON maps binary hashes to source stages: several binaries were built
from working changes before their commits, and the summary commit identifies
the checkout at execution. The rebuilt `bb102ba` plain release reproduced all
541 final Init shard rule counts, store lengths and export roots.

The initial Opus review identified uncached structural facts, the substitution
floor, instrumentation overhead and the missing observations for timeouts.
The final review checked rank and rollback handling, refusal paths, multiplicities,
the two checks of exported commitments, and independently recomputed the
sample results. These measurements leave 29% of baseline time unattributed
within reconstruction, allocation, validation and rollback.

Release acceptance on the workspace including the link crate passed
`cargo fmt --check`, the workspace all-targets Clippy gate, and
`cargo test --workspace --release` in a 10 GiB scope. There were 331
passes and zero failures. The separate link measurement that requires a saved
K proof was marked ignored. Step 9 ran bounded selections from each export.
The scratch binaries, saved certificates, raw logs and acceptance transcript
under `target/step9/` occupy 4.7 GiB and can be removed after review.

### 11.18 Quotient and String preflight

At `ab032da`, the measured Init shard 0/100 results were 541 replayed,
42 capped and 3 uncovered out of 586 units. The four-worker AIR run
accepted the same 541 units with identical export roots. One unit each
stopped at quotient import, quotient reduction and a String literal major.

A check of the Eq admission certificate triggered the run's checker
agreement stop condition. The reference checker accepts the original
certificate. Consistently renumbering the empty axiom set from 0 to
1,073,741,824 makes it reject at the 30-bit input bound. K repacks the
identifier before constructing its trace and the table debugger accepts
both certificates with the same Eq export root. This measures a difference
in the accepted wire representation. It gives no evidence of a false
kernel judgment. The certificate and measurement report are in
`docs/reports/eq-axiom-set-id-certificate.json` and
`docs/reports/quotient-string-preflight.json`. Implementation stopped
before any rule was added.

Both public checkers now call the certificate crate's width validator before
replay or repacking. The wire limit is 30 bits for identifiers in all six
stores and references to them. This covers sparse expression, level,
expression-array, level-array, slot and axiom-set identifiers. K previously
checked only their dense replacements. The reverse difference affected ranks
and numeric payloads that K carries unchanged. Intake now bounds these to
28 bits, including slot, conclusion and premise ranks, universe indices,
store bounds and lengths, and integer fields in import openings and rules.
The reference checker can additionally request a narrower rank profile.
Both checkers use `vlean_cert::width` for intake. A prover can construct
table rows directly and bypass intake. Argued soundness therefore uses the
in-table checks. In `vlean-circuit/src/store.rs`, the store AIRs bound
sequence numbers, expression IDs, attributes, lengths and slot ranks.
`air.rs` implements sequence order and the 28-bit split with 16-bit Range
lookups. Ranked rules in `rule.rs` bound their own rank and the difference
from each required premise rank (sections 8.3 and 8.4).
The preserved Eq certificate now fails at intake with the same diagnostic in
both checkers. This change adds no AIR or bus interaction.

### 11.19 Quotients and recorder coverage

Measured on the pinned Init shard 0/100, both replay and four-worker AIR
went from 541 replayed, 42 capped and three uncovered to 543 replayed,
42 capped and one String major uncovered. All 541 prior successes retained
their export roots. By original refusal index, all four admissions, all
77 import users and 44 of 48 reducer users passed both checkers at default
caps. Four reducer users hit the row cap. The joint certificate contains
Quot, Quot.mk, Quot.lift, Quot.ind, Quot.sound and funext. Replay established
the ordinary axiom admission of Quot.sound and its singleton axiom-set
digest on funext.

Measured on Mathlib shard 0/50, 12,756 declarations replayed, 2,022
were capped and five failed reference replay out of 14,783 declarations.
No declaration stopped at an uncovered quotient or String operation.
Both checkers rejected each of the five emitted certificates. K reported
a missing provider on the Concat bus. The nullary constructor for K reduction
used native parameter representatives, while the certified family used
convertible representatives. Building the constructor from the certified
family fixed the missing `red-iota-k` premise. All five passed an indexed
replay and AIR rerun at default caps. Section 11.18 gives the intake profile. The phase-A
candidate predicate of decision 44 continues to describe the historical
base fragment. The current coverage harness executes the quotient rules
independently of that predicate. Commands, resource limits and the five
failed declaration names are in `docs/reports/quotient-string-run.json`.

The native type checker and the recorder can infer convertible expressions
for a structure's parameters and levels. The eta recorder now takes the
constructor arguments and levels from the exact family it proves for the
major premise. It checks the constructor against the native choice.
The existing `eta-major` and `red-iota-eta` rules then apply. Of the eleven
former Init failures, nine passed replay and AIR at the 32,768-row cap.
All eleven passed with a 262,144-row and 30-second diagnostic cap. The largest
certificate had 35,448 rule rows. Both shard gates retained all 543 export roots.

The previously observed Mathlib structure-eta refusal at index 156450,
`Std.IterM.forIn_filterMapWithPostcondition`, hit the row cap in the default
shard. A targeted export of this declaration from Mathlib replayed and passed
AIR. Its export root matched the 123,258-row Init certificate at index 12359.

### 11.20 String literals and the final shard gates

**Argued port comparison.** Lean v4.36.0 compares the opposing function
with `String.ofList` at empty universes. The old port checked only the name
and could accept the comparison with a nonempty universe list. Inference
rejects that ill-formed constant before declaration checking reaches equality.
In iota the C++ kernel uses core normalization for the expanded literal
only when the cheap-recursion flag is set. Neither kernel sets that flag
on this call path. The regression test reaches the old divergence by
calling the reduction directly. Both port corrections therefore preserve
declaration results on these paths.

**Measured.** Native results matched on the 586 Init units (601 declarations)
in shard 0/100 and the 17 indexed String units. The unchanged Init shard is
expected under this argument and does not distinguish the two implementations.
The reviewer’s corrected-port native-only Mathlib shard 0/50 accepted all
14,443 units, with every class matching the earlier native pass. In emission,
all 543 certificates produced on the Init shard were byte-identical. All 17
indexed units reported “no base equality rule” in both emission runs.
Adding the six certificate rules then
recovered all four literal-equality units and all 13 literal-major units at
default caps, including table-level debugging. The joint String fixture
also checks the empty literal, NUL, a repeated scalar and U+1F642 against
the export cores. Separate fixtures reach lengths 1, 6, 7, 14 and 15.

During certificate search the recorder tries the guarded equality while the
opposing application still exposes `String.ofList`. The native kernel uses
the test after lazy delta. Both paths require the same application shape and
the certificate supplies the required lower-ranked reduction and equality.
A separate right-hand head with the same address and empty universe list
is accepted.

The final Init replay and four-worker AIR gates each accepted 544 units and
capped 42. All 541 preflight export roots and all 543 post-quotient roots
were identical across the successful gates. The 157 indexed Init units from
the original six classes yielded 151 successes and six row caps. Measured
with the release build for `d26a534` and `--air`, all 157 classes and 151
successful export roots matched the earlier binary. The indexed run took
45.474 seconds and peaked at 2,035,068,928 bytes. The capped
units comprise four quotient reductions and two structure-eta applications.
All six passed both checkers in the earlier raised-cap measurements. The largest quotient reducer,
`Lean.Grind.Ring.OfSemiring.instOrderedRingQOfLawfulOrderLTOfExistsAddOfLT`,
used 335,976 rule rows and 3,164,831,744 bytes peak scope memory in isolation.

A Mathlib comparison with the step 9 shard identified one previously
successful declaration, `AlternatingMap.domCoprod._proof_3`, that exceeded
32,768 live rows during speculative quotient reduction. The native major
stayed stuck. Checking its native weak-head form before recording restored
the original 30,273 rule rows and export root in both checkers. The rule
still requires a certified reduction of the major when a quotient step fires.

Measured on Mathlib shard 0/50 at default caps with the release build for
`d26a534`, 12,765 declarations replayed
and 2,018 were capped out of 14,783. There were zero uncovered declarations
and zero replay rejections. The replay-only scan took 669.225 seconds and
peaked at 11,039,444,992 bytes in a 14 GiB scope. All 11,858 successful
step 9 unit roots and all 12,433 successful post-quotient unit roots matched.
The earlier Mathlib and default-cap indexed class measurements used the
13:45 UTC binary built before the trusted String changes in `2452629`
at 14:01 UTC. The Mathlib rerun matched all 14,443 unit classes and 12,442
successful export roots. The cap at index 165400 changed from wall time
to live rows. A unit can contain several declarations in an inductive block. The JSON
report gives both denominators and each comparison by unit index.

Release acceptance on main passed the formatting check and workspace Clippy
with warnings denied. The release workspace tests after the deletion review had 371 passes, zero failures
and 1 ignored measurement requiring a saved K proof. The recursive join
and link proof tests passed within the 10 GiB memory scope, whose measured
peak was 10,737,418,240 bytes. The JSON report contains the full table inventory,
all 157 indexed outcomes, review resolutions and scratch sizes. The allocated
footprint of the earlier step 6–8 run was 2,121,973,760 bytes. The JSON
report lists the deletion review and rerun scratch separately.

## 12. Security checklist

Items a reviewer should verify for every AIR and every rule.

1. **Field multiplicities.** Lookup counts are boolean and weighted, so keygen's per-bus height
   constraint bounds lookups below p. Provider multiplicities are free but forced to zero on
   invalid rows (section 8.2). For link's private permutation buses both counts are boolean
   with weight one. This bounds provisions as well as demands (section 10.5).
2. **Booleans.** The backend does not constrain `enabled` flags. Every selector and flag is
   constrained boolean in the AIR.
3. **Optional AIRs.** Every obligation is a lookup by the beneficiary. Every AIR that exposes
   public values is registered as required.
4. **Well-foundedness.** Identifier order in stores, ranks on judgments, admission ranks on every
   use of a constant fact. Between batches no order is needed (section 7.4).
5. **Unique identifiers.** Within a store AIR the sequence number increases strictly along valid
   rows; across AIRs that provide on the same store bus the tags differ (section 8.4).
6. **Range before compare.** Every value used in an order comparison is range-checked first, so
   differences cannot wrap around the field. For ranks this means the providing row checks its own
   rank; a range-checked difference alone does not bound either side (section 8.3).
7. **Binders.** Fresh fv-level at every opening; `lbr` zero for every substituted value and every
   judgment subject; the `fvb` check after every abstraction.
   Check freshness against every subject related by an opening. Positive id matches can witness
   equality. An id mismatch cannot establish structural inequality. The family seal discharges the
   exact-id Contains obligation through checked closing. For catalog-derived Check, Infer and
   Red judgments, support of the second operand lies within transitive structural support of
   the first. Conditional pieces may assume imported judgments pending discharge (decision 98).
8. **Declarations are closed** and use only declared universe parameters.
9. **Conditional judgments.** `Infer`, `Red`, and `DefEq` are conditional on well-typedness. A rule
   concluding `Check` may use them only under the criterion of section 8.7. No general
   transitivity.
10. **Hashing.** Tags distinguish the typed constructor inputs. The generic birthday estimate
    for forward hashing to eight BabyBear limbs is about 124 bits. Soundness requires binding
    of the structured openings used by each circuit. Section 10.9 specifies the tagged, counted import fold and paths with free sibling digests.
11. **Pinned keys.** The verifier checks the kernel, link, and join verifying-key commitments.
    For link, the parent compares the child's actual cached DAG commitment with the propagated
    K pair. A standalone link test performs that comparison itself. Check the
    actual cache at the final proof and compare the applicable pairs to trusted pins.
12. **Primitives.** The rule constraints pin primitive addresses for the Lean version (section 8.10).
13. **Constant facts** come only from import rows and admission rows, at rank 0 and at the
    admission's own rank. Every valid import row is absorbed into `imports`. Every export is
    admitted. An admission split over several rows of one rank (the staged family seal, the
    nested seal and its publication chains) uses same-rank premises only through chain links:
    either both sides of a link have fixed multiplicity one (`provide_once`), or the providing
    row looks up the seal's checked context; every row that provides a constant fact thus lies
    on a chain that reaches a valid seal of the same context and rank (`docs/rules.md`
    section 9.3).
14. **Backend limits.** Degree at most 3 including interaction expressions; messages at most 127
    fields; every `count_weight` 0 or 1, so that height constraints are implied by the global
    interaction bound.
15. **Selector groups** (section 8.13). Every member is row-local and has a silent padding row
    (`valid = 0`, every constraint satisfied, every interaction count zero), both checked at
    construction; every selector is boolean and at most one is set per row; every surviving
    member constraint is multiplied by its member's selector, directly or through an auxiliary
    product slot defined under the same selector; a constraint is dropped only if it is a
    provider's multiplicity guard `(1 - valid) * mult = 0` (checked at construction) or all its
    operands are constant and it is identically zero at `valid = 1`; every lookup and
    fixed-provider count is the selector times the member's boolean count; every provider count
    is a dedicated multiplicity column with `(1 - sel_i) * mult = 0`. Items 1 to 14 then hold for
    each member with `sel_i` as its validity flag. On an unselected row the shared columns are
    unconstrained and every multiplicity is zero. The test that the key keeps the interaction
    order protects completeness only. The kernel key stays within the recursion verifier's 256
    AIRs. The G2 inventory test bounds K at 224 AIRs.
16. **Adversarial coverage.** A new admission check in the port gets a case in section 11.14: a
    declaration that only this check rejects, the lenient switch that skips it, and the reason
    each trusted checker gives for rejecting the resulting or forged certificate.
    For quotients, verify the pinned Eq block, the member template, and both
    axiom sets on admission. Import openings bind the same package and type.
    Each reduction must certify the constructor, the major position, the exact
    three constructor arguments, parameter conversion and the ordered tail.
    Sections 8.13 and 11.19 record the mutation tests and replay results.

17. **Link (B1), earlier draft.** Superseded with section 10.5; kept for the parts that
    section 10.9 carries over. Apply items 1–6, 10, 11 and 14 to section 10.5. Check both weights on
    the private permutation buses, the required statement's fold and paired root, the bounded
    strata and path ranks, the CORE opening, all 16 K limbs and the actual cached commitment.
    Exercise the empty-root-as-singleton witness, zero-level path, mismatched strata, duplicate
    path and substituted cached DAG. **B2 precondition 1** applies to each verified link child.
    The parent receives its actual AIR 3, cache 0 commitment on CachedCommitBus (global cache 0),
    equates it to that child's advertised K cached digest, and propagates the pair for root
    pinning. Standalone link acceptance is for tests only. Items 7–9, 12, 13 and the kernel
    rule groups are inherited under the pinned K key.

18. **Join (B2), earlier draft.** Superseded with section 10.7; kept for the key and depth
    checks that section 10.9 carries over. Apply items 1–6, 10, 11, 14 and 16 to section 10.7.
    Check both child indices, all 82 authenticated limbs per child, each actual
    cache, initialized and unset pairs, the bounded maximum, anchored paths and
    both gated binary compressions and all eight unary copy equalities.
    **Recursive-key fixed point (measured in section 10.8).** Generate J0 over trusted L, J over J0
    and a rebuilt J over J using the same recursive circuit and parameters.
    Compare J0 and J frames and the complete rebuilt VK to J, including the
    pre-hash. Fail key generation on any mismatch or repeated layer pre-hash.
    J's sub-circuit uses the J0 frame even when verifying a J child with the
    committed J DAG. Include a mixed-depth J pair in both
    orders and the terminal native depth. For distinct test digests, reject
    two present proofs claiming the copied left subject and one proof claiming
    NODE(left,EMPTY). Verify a proof carrying valid all-zero traces at optional
    positions 42 and 44 as well as an otherwise identical construction omitting
    them. Both must authenticate the same S,C and issue zero interactions from
    those positions. Items 7–9, 12, 13 and 15 concerning
    kernel rules descend through pinned K.

19. **Link and join for section 7** (section 10.9). Apply items 1–6, 10, 11 and 14. Every
    opening and every fold uses the node tag, and every leaf the leaf tag. A double path
    feeds the same siblings and directions to both folds. Every export has its outer `CORE`
    opening and the export leaves follow K's tree in order. Every import has exactly one
    opening to the before root, for the core that enters the import fold. Every root used
    by a join mode is received from a verified child, and the mode fixes the number of
    children. Every Rearrange item is the empty constant or has exactly one opening to the
    child's after root. Path lengths are range-checked. From item 18 the following apply
    unchanged: both child indices, the 66 key and depth limbs of each child, each actual
    cache, initialized and unset pairs, and the recursive-key fixed point. The depth is the
    saturating value of section 10.9, not a counter: check that it is 0 under J0, 1 over J0
    children and 2 over J children, and that a long chain of joins is accepted; its checks on subjects, contexts and weakening paths do not
    apply. The fill form of a link is not a soundness check (section 7.3). Negative tests:
    an import that is not under the before root; different siblings in the two folds; a
    Rearrange item with no opening; an item flagged empty that is not the empty constant;
    an export leaf that K did not export; a two-child Replace whose middle roots differ; a
    two-child mode with one verified proof; two mutually dependent batches, and a batch
    that imports its own export, that try to close from the empty root. Section 10.13 records
    the B2 checks on both generated keys, the real Init proof tree and the native root.

    **B5 outcome.** The [independent checklist table](docs/reports/reviews/b5-soundness.md)
    marks items 1–4, 6, 11 and 14 and the applicable path, occurrence, leaf, arity,
    profile, cache and depth checks satisfied. Item 5 has no stores here. The older
    subject/context/weakening clauses do not apply. Item 10’s tags were checked. Cryptographic binding
    remains open. Fill is a placement convention. The reviewer
    recorded the negative tests by name and could not establish the long chain by
    source inspection. Section 10.13 separately records 257 verified saturated lifts.

**Judgment boundaries (G1–G5).** The slot and judgment occurrence buses use the fixed and variable multiplicities
described there. The two public AIRs retain their required positions.
Check the complete opening at both ends,
including variable identity, support, universe offsets and authenticated slots.
Audit all rank-zero providers and positive-rank export lookups. Compare each consuming rule with a local provider and the identical imported conclusion. Verify the junction of equal openings uses the same catalog and preserves both sides’ slot witnesses. Exercise both
branches of the occurrence fold and export tree, sealed block isolation, full
proof-term axiom accounting, and declaration-only publication. Section 8.14
lists the negative tests for replay, AIRs, Link and the native verifier.

For strict publication, verify the entire leaf layout against the consumer's
declaration export, both computation roots against the policy and proof, and
the initial E basis. Audit the conditional verifier separately with a closed
prior proof and an explicitly interpreted declaration-only assumption tree.
A theorem membership path alone cannot certify other leaves in the layout.

## 13. Roadmap

The work plan, the milestones with their exit criteria, and the current status are in
`ROADMAP.md`. They are kept out of this document because they change more often than the design.

One property of the design shapes the plan: kernel proofs are sequents, so the base calculus can be
proven and tested before inductive types exist. An inductive type can be an import that is never
discharged, which yields an honest conditional proof.

## 14. Open questions and risks

String replay checks each list position with `chars().nth(i)` in
`vlean-refcheck/src/ranked/string.rs`. Argued cost for a literal with n
scalars is quadratic in n because every lookup starts at the first scalar.
Measured in the pinned Init export, the longest literal has 230 scalars
(230 UTF-8 bytes, expression 157218).

1. **Theorem opacity and completeness.** All 739,452 declarations in pinned Mathlib
   `7bf7466` checked with theorems opaque. Zero needed a theorem unfolded, and the list
   of names is empty. The native survey used vlean `f5739f6`; the four memory-capped
   declarations passed in the retry at `d6271be`. Both runs read export SHA-256
   `e1b400ff20d16bd0146455dc09a1c984e4c6de7b9507e2a500fcca5f80e4fdfd`.
   Section 11.15 gives the commands and resource measurements.
2. **Are true normal forms ever required?** No for the base calculus: `docs/rules.md` section 11
   confirms it rule by rule. Still to be confirmed against the kernel's inductive module, where the
   analysis of 8.7 predicts the same.
3. **Cost of boundary hashing.** Every batch re-hashes the types of the constants it imports. If
   this dominates, options are larger batches or the serialised-stream hash of 6.2.
4. **Rows per batch and number of batches for Mathlib.** Unknown until M0.
5. **Recursion cost.** Measured for toy proofs on the CPU engine (section 10.3, item 7): about
   10 to 30 s and 1.4 to 4 GB per node, nearly independent of the child's AIR count. Still open:
   the cost with the real link logic, on the GPU engine, and with arity above two (join-for-link is
   at the internal preset's height limit with two children).
   Section 10.5 specifies the B1 relations and gives a conditional leaf estimate. Full-height K
   and unpadded second-level query measurements come first; arity remains two for B1/B2.
   Section 10.7 calculates both two-child query heights.
   The real J0 and J keys, live trace census and memory margins remain to be measured.
6. **Level rules.** Closed: case-split certificates (decision 35), with soundness and completeness
   arguments in `docs/rules.md` section 5. The system accepts every inequality Lean's `is_geq`
   accepts.
7. **Equality caching.** A2 mirrors the port's decision order without adding a rule.
   Resource-capped cases do not establish whether transitivity would reduce their size.
   No new rule is authorized.
   **Open measurement:** The kernel's union-find cache concludes equalities by transitivity. If the
   absence of a transitivity rule makes certificates much larger, a restricted rule needs design.
8. **Identifier order versus a depth attribute** for acyclicity of the expression store. The
   current scheme (section 8.4) orders identifiers. A depth attribute would allow identifiers that
   are plain row indices and compare a smaller value, at the price of a cap on term depth.
9. **Very large Nat literals.** Lean allows numerals up to 128 MB. Schoolbook multiplication is
   quadratic in rows. A size cap or a better certificate may be needed.
10. **Canonicity of derived data.** Section 8.9 requires soundness for any prover but canonicity
    only for an honest one. Whether stricter determinism is worth negative facts is undecided.
11. **Kernel keys and Lean toolchains.** A proof tree currently fixes one kernel verifying
    key. The user asked on 2026-11-19 whether every entry should be bound to the toolchain
    that checked it, whether entries of several toolchains can coexist, and what the point of
    distinguishing toolchains is when the kernel and the trusted definitions of `Init` do not
    change. Analysis by the drafting agent; deferred by the user (last item).
    - The proof system has no notion of toolchain. The kernel key is fixed by the rule
      catalogue, the hashing specification and the primitive addresses pinned in K's
      constraints (section 8.10, decision 22). A primitive address binds the name and the
      whole definition DAG of that declaration. Two toolchains with the same kernel rules and
      unchanged primitive declarations therefore give the same kernel key, and nothing
      distinguishes them. Declarations of `Init` that changed have new addresses; the others
      keep theirs and are the same entries.
    - Entries of several toolchains coexist without any tag, by the argument of section 7.4:
      validity of a core depends only on the core. Binding the toolchain into the leaf would
      make identical declarations different entries, which prevents sharing, and it would
      not say which kernel a dependency was checked by unless it were propagated like an
      axiom set.
    - What can differ is the kernel key, in two ways: a pinned primitive changed (same AIR
      list, different constants, expected to keep the frame that the link verifies), or the
      rules changed (a different AIR list). If every accepted key is a sound checker for the
      reference theory of section 5.5, its entries are valid in the same sense and may share
      a tree. The need is then mechanical: links must accept kernel proofs under more than
      one key, and the final proof must show which kernel keys were used.
    - Candidates. (A) One kernel key per tree, as now; trees of different keys do not
      compose. (B) A set of used kernel keys in the public values, combined at each join and
      left unchanged when both children agree; the verifier checks every member against the
      keys it trusts. A kernel with a different AIR list also needs its own link key, so
      join-over-links would have to accept several link keys. (C) A set of kernel keys per
      entry, propagated like axiom sets, which is needed only if a verifier must be able to
      distrust one kernel version for some theorems of a tree and not others.
    - The drafting agent's recommendation is (B), designed when a second kernel key first
      exists, with no change to the leaf.
    - Decided by the user on 2026-11-20 (Appendix A, row 82): deferred. Every entry of a
      tree is assumed to be checked by the same kernel key, which is candidate (A).
12. **Whether block members should bind their derived info in the address** instead of in the leaf.
13. **Aggregation layering.** Closed by the stack spike: two join keys, one shared AIR list of 42
    AIRs (section 10.3, item 3). The number is kept so that references stay valid.
    Section 10.7 specifies 45-AIR join keys over the 46-AIR link or 45-AIR joins. Key generation must reproduce the recursive key when rebuilt over itself.
14. **Arrays.** Closed: snoc cells with a memoised walking lookup (decision 36, `docs/rules.md`
    sections 2.2, 2.4, 3.1).
15. **Multi-provider buses in practice.** Closed by the stack spike: they work natively and
    through the recursive verifier (section 10.3, item 1).
16. **Joins of subtrees of different depth.** With OpenVM's `VerifierPvsAir`, all children of a node
    must have the same key and the same recursion depth (section 10.3, item 4), so a tree must be
    balanced with unary joins, and building on a proven library costs one recursion node per level
    of depth difference instead of one. Fix, decided by the user on 2026-11-17 (decision 28): a
    vlean variant of `VerifierPvsAir` whose depth is one plus the larger child depth. To be built
    and reviewed in milestone M2. Children of different keys (a link proof next to a join proof) still need lifting
    by unary joins.
    Section 10.7 specifies the depth and cache checks. Under decision 65 each
    unary lift preserves the subject and theorem path.
17. **Kernel AIR count exceeds the recursion verifier's limit** (review of 2026-11-18, at commit
    `0f5563e`; closed on 2026-11-18). With one AIR per rule, `KernelCircuit` registered 313 AIRs
    with 34,689 main columns, 8,363 interactions, and 7,128 constraints, and `VerifierSubCircuit`
    refuses a child key with more than 256 AIRs (section 10.2). Decided by the user (Appendix A,
    row 49): compile the cold-path rule AIRs into selector groups (section 8.13). K now has 192
    AIRs (174 standalone, 18 groups of 139 rule and block-digest AIRs), 22,745 main columns,
    8,363 interactions, and 7,360 constraints; the per-AIR maxima are 886 columns, 336
    interactions, and 471 constraints. The recursion verifier accepts the key, and a test bounds
    the inventory at 200 AIRs, which leaves room for the ten reference-only nested rules (eight
    since the `nested-native-copy-*` rules were replaced, section 11.13); with the nested seal in
    rule form K reached 198 AIRs and every rule had an AIR. Section 8.13 gives the current inventory. The
    cost is LogUp work on inductive admissions: 30% more interaction slots over the pinned `Std`
    inductive blocks (section 8.13). Splitting K into two kernel keys was not needed.
18. **Review findings on the inductive rules** (2026-11-18, same commit; open, three items
    resolved on 2026-11-18 by the nested seal in rule form). Three independent
    read-only audits found no soundness counterexample in non-nested admission, the
    inductive reduction and equality rules, or the AIRs that implement them. Measured in the same
    review: the AIR debugger accepts all 1,019 non-nested blocks of the pinned `Std` scan with the
    reference checker's export roots, and 479 of 600 declarations of a 1% `Init` shard emit,
    replay, and pass the AIR debugger (the other 121 all use Nat literals or accelerated Nat
    operations, milestone C2). Items to settle before the nested publication AIRs:
    - Resolved: `adm-nested-block` is a constant-width seal of two fixed-multiplicity
      publication chains in both checkers, without global row indexes (`docs/rules.md` 9.3,
      section 11.13).
    - Resolved: `nested-native-copy-*` compared universes with a hash-consing normaliser that
      mirrors Lean's `mk_max` and `mk_imax`; they are replaced by a
      simplifying universe instantiation with one local rule per `mk_max` and `mk_imax` case,
      each a semantic identity, with AIRs (`docs/rules.md` section 3.10, Appendix A row 51).
    - The reference checker reads same-rank state of the family seal in a fixed phase order
      (`family-ctor`, then `adm-family`, then `adm-family-block`) and keeps recursor rule items
      without a rank. Resolved: the circuit's `BlockDone` carries the kind of seal, which
      `adm-family-type` reads as a boolean column, and the reference checker's `completed`
      records it; `adm-family` and `family-ctor` accept only a family seal (through
      `FamilyGroup` in the circuit), while `adm-family-type` accepts either.
    - Closed by design (user, 2026-11-18, Appendix A row 54): the reference checker rejects
      duplicate completion, member, constructor, import, and export rows; the circuit proves
      existence only, so a trace may repeat a whole admission chain row for row (for a nested
      block: the seal and every publication row; the fixed-multiplicity links balance pairwise
      and the free provider multiplicities absorb the copies). A copy must be identical to link
      up, because every link carries the full seal context and each slot's address is pinned by
      its slot row, so no new fact results. Duplicate derivations are not a soundness property
      and get no constraint and no test.
    - Resolved: `red-iota-k` now binds the major type's inductive to the replacement constructor
      with `CtorOf(k, family_slot, 0)`, and `docs/rules.md` section 7 records why
      `DefEq(major, replacement)` implies the kernel's type equality.
    - Resolved: every nested AIR runs on honest certificates; the fixture and the `Std` scan pass
      the AIR debugger, which found one witness-generation defect and no constraint defect
      (section 11.13).
    - `docs/rules.md` sections 3.9 and 9.3 are prose. Resolved: the unconsumed `Positive` and
      `Tele` facts and their five rules are removed; section 3.9 now
      states that `FamilyHyps` alone enforces positivity, and their negative tests were ported
      to `OpenTele` and `FamilyHyps`. Resolved (2026-11-18): every rule of the inventory now
      has a formal display in `docs/rules.md` sections 3 to 10, written from the reference
      checker and cross-read against the AIRs and Lean's kernel; the cross-reading raised no
      "Note (to verify)" item.
    - Adversarial certificates (2026-11-18, section 11.14): 34 inductive declarations the kernel
      rejects or that test a boundary (one positive control), attempted with lenient port
      switches, and 26 forgeries. Neither checker accepts a certificate for a declaration the
      kernel rejects; four exported recursors with wrong counts or K flag yield accepted
      certificates that certify the kernel's recursor instead, not the exported one. Open: the
      forgeries listed there as not built.
    - Final independent review (2026-11-18, a second model, commits `a5a61f5` to `4bb9038`): no
      soundness finding in the selector groups and their later members, the K-reduction
      argument (no `DefEq` rule relates an indexed proof to a constructor of a different type),
      the seal kinds, the simplifying universe instantiation (each rule checked in both
      implementations), the nested seal (publication tied to the seal, member identities,
      infos, axiom sets, private-slot exclusion, pre-seeded addresses, reference checker
      against AIR), the lenient switches, and the altered-recursor export case. Its only
      finding was the duplicated nested chain of the bullet above. It replayed the 1,022 `Std`
      certificates through both checkers and ran the nested, simplification, group, and
      adversarial tests.

19. **Declarations too large for one proof** (2026-11-18, decision 56). Before judgment entries,
    each declaration's derivation had to fit one kernel proof. Measured on the 16-core,
    30 GB machine at stacked height 2^19: `Lean.Grind.Config.mk.injEq` alone needs 261,853 rule
    rows, 93 M padded cells, and 13.3 GiB (Lean checks it in 5 ms); the Mathlib theorem
    `Submodule.exists_linearEquiv_restrict_eq` (14 ms in Lean) exceeded 524,288 live recorder rows
    and a 180 s budget. An audit of 80 certificates found 82.7% of ranked conclusions repeated,
    motivating S3 reuse. After reuse the census recorded 221,112 rule rows for
    injEq. On 2026-11-20 the owner authorized judgment entries. Section 8.14
    specifies the split. Decision 95 makes its units finite catalog derivations.
    The strict native verifier accepted injEq with two theorem pieces from E.
    Section 10.23 gives the raised-cap recordings, padded costs, shared dependency
    requirements and remaining limits on Init coverage.

20. **Binding of structured Poseidon2 openings (S1).** For G2, the additional
    headers 27, 57, 73 and 90, their arities, first blocks and domain counts
    are specified in docs/hashing.md §§3 and 4.1. Binding is assumed for completed
    openings under the actual checks. These domain counts give no independent
    concrete security estimate. In v2 K's axiom-prefix
    AIR accepts any strictly increasing sequence of canonical address digests.
    Its address column supplies membership and has no address-opening lookup.
    In particular the set hash alone imposes only ordering on two entries.
    For a uniform pair the order test accepts with probability (1−1/p^8)/2.
    This confirms the two-address observation for the opening itself. Poseidon2 is invertible in practice. The
    v2 union and subset checks operate on the supplied opening. Thus a
    dependency may be attributed to a different axiom bound than the one
    used by the imported declaration. Some uses (for example an admission
    creating its own singleton axiom) separately constrain an address. The
    two-address result concerns a previously committed set being reopened.
    K's literal-chunk AIR absorbs raw blocks of eight base-2^24 digits in v2.
    It checks each digit, final padding and the nonzero most significant digit.
    Two blocks occur at n≥15. For 15≤n≤21 the second block has mandatory zero
    padding. At n≥22 both first blocks are full, with an additional nonzero
    check at n=22. Their digit-domain fraction (2^24/p)^16 is about 2^−110.5.
    This confirms the raw-block observation with that length qualification.
    Neither finding establishes that K accepted an invalid declaration.

    In v3 every absorption starts at a header or a carried result. A uniform
    state equals a valid INFO_REC header with probability 2(2^28)^6/p^8,
    about 2^−78.3 (the K flag is boolean). A matching state permits a restart
    wherever the remaining blocks meet the second header's arity and types.
    The fraction alone gives no probability of a completed second opening.
    The largest K domain under scalar checks is EXPR_NAT, about 2^−75.3;
    at a fixed block count the fraction is at most 2^−100.3. At a fixed
    rule count INFO_REC has fraction 2^−106.3 in K. Its type lookup is
    optional even when RecData is published. Rule items can be opaque.
    There is a further distinction between requiring a prespecified rule
    count and requiring two allowed counts to agree. The latter admits a
    birthday effect on counts. With M candidate counts and h = 2R^5
    headers per count, the expected number of equal-count pairs in q
    candidate first halves from inversions at a common truncated output is about q(q−1) M h²/(2N²), N=p^8.
    This concerns unanchored local openings whose type digest is opaque. Equal-length local openings can then have identical remaining
    rule items. For M=2^16, the pair scale N/(h sqrt(M)) is about 2^98.3.
    K does not enforce the assumed 2^16 eligible counts. Its 28-bit numRules
    check gives M=2^28 and a pair scale of 2^92.3 before trace limits. For a
    recursor info anchored by honest admission, the ideal-model work scale for
    a targeted second opening is N/h, about 2^106.3. Prescribing the same k flag also
    costs a constant factor. Neither estimate is an end-to-end measurement.
    This is an ideal-model estimate for local openings, not evidence of
    two admissible recursors or a false theorem. For authenticated infos the assumption concerns a conflicting
    opening usable in the interpretation of section 7.2. The owner accepted
    the inline layout (row 87). Moving the six non-length fields into a
    metadata payload block would cost one additional permutation per info.

21. **Open points of the accumulator of section 7** (2026-11-19; decisions 66, 69 and 71 to
    73). The statement, the single plain tree, the three rules and arbitrary before roots
    are settled by the user. Row 77 records the confirmed computational interpretation. Sections 10.12–10.17
    record the implemented layouts, recursion fit, demonstrations and completed independent
    review. The remaining choices are:
    - The drafting choices of rows 73, 76 and 78 to 81. The user accepted two of them on
      2026-11-20 and wants to revisit the others (row 85).
    - Whether object hashes and K's boundary also move to sponge mode: decided by the
      user on 2026-11-20, they do (row 83). S1 specifies the construction in section 6.1.
    - Whether one join may combine Rearrange and Replace.
    - Whether to recommend a convention for the before root of a library with several
      dependencies (none is fixed, section 7.5). Section 7.8 specifies the manifest.
      Section 10.14 records the four B3 dry runs. Section 10.15 measures independent
      libraries using N(N(R0,B),A) as their combined root; no layout convention is required.

22. **`node` does not bind two freely chosen children** (found by the B0 worker and
    confirmed by its independent reviewer, 2026-11-19; inversion finding resolved by row 75; binding remains open in question 20). The earlier `node(l, r)` was
    compress(H(83), compress(l, r)), where compress keeps the first eight limbs of the
    width-16 permutation P. For any honest node, write P(l ‖ r) = h ‖ s. For any
    s′ ≠ s, P⁻¹(h ‖ s′) = l′ ‖ r′ is a
    different pair with the same inner digest h, hence the same node digest. So the earlier
    node violates assumption (a), and Rearrange, which accepts arbitrary digests as items,
    admits such pairs: `node(E, E)` has other children that open to it. Section 10.5
    already described this inversion for the earlier link.
    - No accepted proof of an invalid declaration was produced. The children obtained this
      way are pseudorandom digests; using one needs it to equal a leaf or node output, which
      is the generic search of about 2^124 evaluations that every Merkle tree of this stack
      also faces. What is wrong is the stated assumption and the proof, not a known break.
    - Remedy A (the drafting agent's and the worker's recommendation): make the accumulator
      node bind free children, by chaining from the header:
      node(l, r) = compress(compress(H(83), l), r). The first step has a fixed first half and cannot be
      inverted this way. Section 7.4 gives the generic targeted meet-in-the-middle estimate.
      The cost remains two compressions per node. It changes decision 31 (the
      user's) for the accumulator node in B1. Row 83 subsequently applies it to all objects and K's boundary.
    - Remedy B (the reviewer's): keep `node` and require every Rearrange item to open its
      outer leaf or node tag. Section 7.4 then needs a computational argument over
      structured openings for all three rules, in the style of section 10.5.

23. **Knowledge soundness of unbounded recursive composition.** Justify layer 1 of section
    5.3 for the pinned STARK and recursion verifier, including efficient extraction of the
    whole proof tree and witnesses and the accumulated knowledge error. Reusing the same
    proof at both child positions can double the fully expanded tree in one join. The
    bound must cover extraction with shared references as in sections 5.3 and 7.4. A per-proof
    soundness estimate alone does not establish this assumption for decision 74.

24. **Single-store realization across mixed interfaces.** Decision 52 allows two
    valid nested-recursor interfaces at one address to use different universe
    spellings. Can every abstract derivation using both be realized by one
    executable certificate admitting the same declaration core? Section 8.14.3
    establishes realization for cuts of one recorded derivation and for compatible
    slot witnesses. Its soundness induction uses the local witnesses of each piece.

25. **Binder and beta witness granularity.** The native kernel can instantiate a
    whole telescope together. The current catalogue checks a substitution and
    a typing or reduction at each binder. For unit 22756, 119,677 of 204,256
    rows are inst-app alone. Retain the existing rules and keys for G7. A
    future proposal for multi-binder instantiation or multi-argument beta
    should quantify the gain on long telescopes, specify the simultaneous
    substitution judgment and justify its relation to the existing rules
    before requesting a key change.

26. **Recorder comparison-order exceptions.** Should a future recorder
    reproduce native ordering even when a shorter checked witness or the
    one-sided reduction rule changes its route? For G7 the drafter
    recommends early literal-universe congruence, the explicit String.ofList
    endpoint before delta, saturated quotient eliminators carrying surplus
    arguments through red-app, and closed Bool reflection in either
    orientation on a comparison re-entry. Section 11.3 specifies these
    choices. They preserve the current catalogue, acceptance and keys.
    Owner confirmation of the long-term preference remains open.

## Appendix A. Decision log

| # | Decision | Chosen | Decided by |
|---|---|---|---|
| 1 | Zero knowledge | Not needed; succinctness only | User |
| 2 | Identity of constants | Address binding the Lean name and the whole definition DAG (names of every mentioned constant included); no uniqueness of names across a tree | User; revised by the user on 2026-11-17 from "content only, name softly bound in the leaf" |
| 3 | Composition | Relocatable kernel proofs, linked afterwards; final environment fixed up front for parallel proving | User |
| 4 | Cold path | Pure custom AIRs, including inductive admission; OpenVM only for the proof system and recursion | User |
| 5 | Accumulator (superseded by rows 66 and 71 to 72) | Coverage statements over subject and context roots, with Join and Weaken | User |
| 6 | Theorem address | Statement only; theorems opaque (Mathlib measurement: section 14, question 1) | User |
| 7 | Binders | Typed, levelled free variables; no contexts, no shifting | User |
| 8 | Fact buses | Several rule AIRs provide on one judgment bus, with the argument of 8.2 | User |
| 9 | Expression hash | Merkle-DAG digest per node | User |
| 10 | Axioms | Per-declaration axiom sets with canonical sorted lists, shortcut when sets coincide, optional AIRs | User |
| 11 | Rule authoring | Declarative rule DSL | User |
| 12 | Final verifier | Native first | User |
| 13 | Cross-batch order (superseded by row 66) | Stratum in every leaf instead of relying on hash acyclicity | Proposed in the draft; explained to the user on 2026-11-16 and accepted without objection |
| 14 | Names and strata (strata part superseded by row 66) | Strata are link-layer data, outside the kernel proof; names moved into the address with the revision of row 2 (2026-11-17) | Proposed in the draft; confirmed by user (strata part as row 13) |
| 15 | In-batch order | Admission ranks, as a sequential kernel | Proposed in the draft; confirmed by user |
| 16 | Judgment set | Check, Infer, Red, DefEq, LvlLeq; positive facts only; no general transitivity | Proposed in the draft; confirmed by user |
| 17 | `let` | Substitution of the value | Proposed in the draft; confirmed by user |
| 18 | Tracer | A Rust port of Lean's official C++ kernel (v4.36.0, sources copied unchanged into `third_party/lean4-kernel` as the reference, not a GitHub fork) that records the successful derivation as a certificate, with a reference checker (hand-written first, generated once the DSL exists) | Proposed in the draft; confirmed by user; base changed by the user on 2026-11-17 from "structured after nanoda_lib" to the official kernel |
| 19 | Opaque constants | Value is part of the address, not of the info | Draft choice, not individually reviewed |
| 20 | Inductive blocks | Block address in block-relative mode with self-reference nodes; recursors derived and certified, not hashed into the block | Draft choice, not individually reviewed |
| 21 | Import opening | Lazy: an expression is bound to its digest only if the batch uses it | Draft choice, not individually reviewed |
| 22 | Primitives | Addresses pinned as constants in K's constraints; no primitives table, and the `prims` public value is removed. K's verifying key is therefore tied to one Lean toolchain | User, 2026-11-18 ("constants in the circuit, and prims at this point can probably be removed"); revised from the draft "table of addresses whose digest is a public value pinned per Lean toolchain" |
| 23 | Identifiers | `seq * N + tag` with strictly increasing `seq` (v0.2; replaces "disjoint id ranges", which contradicted the child order) | Draft choice, not individually reviewed |
| 24 | Import completeness | Chained hash inside a required import AIR that exposes `imports` itself (v0.2) | Draft choice, not individually reviewed |
| 25 | Soundness reference | lean4lean's theory as the target; the C++ kernel as behavioural reference (v0.2) | Draft choice, not individually reviewed |
| 26 | Axiom set semantics | An upper bound; a superset is valid (v0.2) | Draft choice, not individually reviewed |
| 27 | Closing a tree (superseded by row 66; a final proof is still a join proof) | `Cov(EMPTY, C)` rule; a final proof is always a join proof (v0.2) | Draft choice, not individually reviewed |
| 28 | Aggregation layers | Four circuits (K, link, join-for-link, recursive join) sharing one aggregation AIR list: `VerifierPvsAir`-style key propagation at index 0, vlean's statement AIR at 1, a placeholder at 2, `VerifierSubCircuit<2>` from 3; leaf preset for link, internal preset for joins; a vlean variant of `VerifierPvsAir` that accepts children of different recursion depths (v0.3, from step 1) | Draft choice from the stack spike; the depth-tolerant variant was accepted by the user on 2026-11-17 |
| 29 | Tree hashing | vlean writes its own Merkle path AIR on the recursion circuit's Poseidon2 bus instead of OpenVM's sub-AIRs (v0.3, from step 1) | Draft choice from the stack spike, not individually reviewed |
| 30 | Hash mode (superseded by row 83) | Header-last compression: `compress(header, chain of child digests)` (`docs/hashing.md` section 2) | User, 2026-11-17 |
| 31 | Tree node hash (superseded for the accumulator node only by row 75) | Tagged: `compress(NODE, compress(left, right))`, two permutations per level | User, 2026-11-17 |
| 32 | Literals in addresses | Nat as base-2^24 digits; String as Unicode scalar values | User, 2026-11-17 |
| 33 | Block-member infos | Only fields the kernel reads when checking dependents; Lean's informational fields (`isReflexive`, `numNested`, `cidx`, `all`) are not hashed | User, 2026-11-17 |
| 35 | Level order certificates | Case split on a universe parameter (zero / successor), then decomposition with offsets; positive `LZero`/`LPos` facts resolve `imax` (`docs/rules.md` section 5) | User, 2026-11-17 |
| 36 | Arrays | Snoc cells in a store (prefix sharing); entry lookup by a memoised walk from the end | User, 2026-11-17 |
| 38 | Nested inductive types | Supported later (milestone M4); until then hashed provisionally by the non-nested rules so that dependents have addresses, and kept as imports in kernel proofs. Dropping them was measured first: `Lean.Syntax` is nested and `autoParam` mentions it, so 10% of `Init` and 46% of `Lean` would lose their addresses. (See row 52 for the encoding proposed as final.) | User, 2026-11-17 |
| 37 | Rule catalog v0 details | Infer forms plus `infer-check`; `Abs` as a relation with `abs-keep` and the caller's `fvb` check; `defeq-eta` with a domain-equality premise; theorem admission via `LvlLeq(l, zero)`; slot rows binding a slot to one content; lazy binding of import types and values through flags (`docs/rules.md`) | Draft choice in step 4, not individually reviewed |
| 39 | Certificate transport v0 | One module per naive batch; shared `vlean-cert` model, JSON and fixed-width little-endian bincode, named rule fields; wire integers do not fix circuit widths (section 11.2). A2 field schemas require omission of equal-id optional premises, allow the redundant `linstl-zero`, and represent digest computations by roots checked through recomputation in A3 (`docs/rules.md` section 14) | Draft choice in A1; schema details in A2 |
| 40 | Initial rule recording | Opt-in declaration-local catalogue reconstruction after the official port accepts inference/equality; scoped arena handles until batch materialization, unsimplified structural level nodes, nested checkpoints with row/array truncation and journalled memo/metadata rollback (`PORT.md`, section 11.3) | Draft choice in A2 |
| 41 | Honest rank allocation | Judgment depth is one plus the maximum premise rank; admissions additionally exceed the previous admission rank. Sequential in-memory admission checks before publishing rank-bearing constant facts (section 11.5) | Draft choice in A2 |
| 42 | Unsupported-step observations | Optional per-declaration counts from the selected kernel-check attempt, conservative candidate/unsupported/rejected/unchecked statuses; reports do not assert certificate support (section 11.6) | Draft choice in A2 |
| 43 | Initial materialization | Certificate v1 import-only block-member kinds; strict selected batches plus independent conditional per-declaration coverage scans; primitive commitment superseded by decision 22; root digest facts await A4 expansion (section 11.8) | Draft choice in A2 |
| 44 | Init target and reconstruction boundary | Define the target by four clauses: (a) the declaration is a kernel candidate (a simple axiom, definition, theorem or opaque accepted by the pure port with theorems opaque and no excluded fragment observations); (b) its own type and value use only the eight base forms; (c) every body the kernel delta-unfolds uses only base forms; (d) its import type interfaces qualify transitively (base forms, existing constants, no quotient interface). Compute this predicate from the pure port independently of recorder errors. Reconstruct admission premises only, with isolated oracle caches/counters, literal-universe congruence and explicit live-row scan budgets. This excludes 639 candidates (386 by unfolded body, 253 by import interface), of which 28 nevertheless emit through alternate base derivations. Three named regressions are enabled; `Std.Rci.size.eq_1` stays an ignored success test, reclassified as a projection representability requirement and not fixed. Coverage is of this predicate, not of every base-derivable declaration. See sections 11.3 and 11.8. | Draft choice awaiting the owner's confirmation |
| 45 | Naive A4 circuit profile | One AIR per wire rule, 28-bit natural and rank profile over one 16-bit table, axiom prefix membership and inclusion both ways for union, required boundary AIRs (section 11.10) | Draft choice in A4 |
| 46 | First C1 admission slice | Admit constructor-free singleton sort types and their recursors with one ranked row. Check the canonical recursor syntax against the inductive slot and keep the hashing and certificate transports (section 11.11) | Draft choice in C1 |
| 47 | Direct constructor admission | Fold exact constructor and computation-rule arrays. Publish constructors only with checked block context and exact list membership. Use one rank for block members and earlier typing evidence for closed external fields (section 11.12). | Draft choice in C1 |
| 48 | Admission intervals | Reserve a disjoint rank interval for each staged inductive block. Its ordered type array identifies the interval. Provisional type facts require completion by the same block, and other admissions use point intervals (section 8.9). | Draft choice in C1 |
| 49 | Kernel AIR count | Selector groups for cold-path rules: row-local rule AIRs used only for inductive admission become members of a group AIR behind boolean selectors, sharing a column pool, with every member constraint and count scoped by its selector and no shared interaction slots; hot rules stay one AIR per rule (section 8.13). Independently reviewed by a second model on 2026-11-18 with no soundness finding; the hardening that followed (construction-time multiplicity-guard and silent-padding checks, key-level mutation tests, `nat-add-*` in their own group) is listed in section 8.13 | User, 2026-11-18 |
| 50 | Rust toolchain | Pin the exact stable release 1.100.0 (was 1.91.1, openvm's `rust-version`) in `rust-toolchain.toml` and the workspace `rust-version`. The dependency pins are unchanged (stark-backend `v2.1.0` at `a6b4761`, openvm `df4e8c5`, Plonky3 `=0.4.3`, `Cargo.lock` untouched); they declare older minimum versions and build unchanged with the newer compiler (Appendix D) | User, 2026-11-18 |
| 51 | Universe simplification in nested specialisation | One local rule per `mk_max`/`mk_imax` case, each a semantic identity (`LInstS`, `LInstLS`, `LMaxS`, `LIMaxS`, `LOffset`; `docs/rules.md` section 3.10); chosen over semantic `LvlLeq` certificates because it reproduces Lean's canonical spelling with local rules. The kernel's unchanged-children case is the plain combination, not a rule of its own; `is_not_zero` is the level store's `positive` attribute | Drafting choice by the orchestrating agent, 2026-11-18; not a user decision |
| 52 | Nested block encoding | Nested block encoding specified as implemented; proposed as final; awaiting the owner's confirmation of decision 38. The block address is that of section 5.2 of `docs/hashing.md` over the original types and constructor specs only (block-relative, ordinary header); members are the original types, constructors, and recursors at the usual roles and indices, and the auxiliary recursors `I0.rec_k` continue the recursor index after the types; their infos hash the restored recursor types and rules, with the source container constructor's address in each auxiliary rule, `k = false`, and `numMotives`/`numMinors` counting the auxiliary (private) family (`docs/hashing.md` section 9). Known non-canonicity: an equivalent but different universe spelling in a specialized container yields a different recursor info at the same address (sound for any prover, canonical for the honest one; sections 8.9, 11.13). Put to the user on 2026-11-18, who answered "leave it open, but assume for now it's fine": work proceeds on this encoding, and a root built on it is provisional until the user confirms | Draft proposal by the orchestrating agent, 2026-11-18; left open by the user on 2026-11-18 |
| 53 | Certificate version | Certificates carry no version. The `version` field of `Certificate`, the `VERSION` constant, the codec, reference-checker, circuit, and tracer version checks, and the `version` key of `docs/rule-fields.json` are removed; a certificate must be replayed with the catalogue it was emitted for. A research prototype needs no format compatibility | User, 2026-11-18 |
| 54 | Duplicate derivations | A fact on a bus is correct by induction over its providers, whatever derivation provides it and however many rows provide it. Soundness requires only that no rule row can be forged; it does not require a derivation to be unique. The circuit therefore does not reject duplicate rows or duplicate admission chains, and the reference checker's duplicate rejections are not ported. The efficiency requirement is the converse: a judgment is derived once and reused by any number of consumers through the free provider multiplicity (section 8.2) | User, 2026-11-18 |
| 55 | Target of the Init and Mathlib run | `Init`: a real CPU proof of every batch, aggregated to one root. Mathlib: every declaration emits a certificate that the reference checker replays, with the AIR debugger and real proofs on a sample and on the largest declarations; proving all of Mathlib is left as one command to launch (at the measured rate for easy theorems it takes at least 55 hours on the 16-core, 30 GB machine, before the heavy tail) | User, 2026-11-18 |
| 56 | Declarations too large for one proof | Reduce the derivation first (reuse of derived judgments in the recorder), measure the tail, then list and skip what still does not fit. Splitting one declaration across proofs (a batch exports intermediate judgment facts as accumulator leaves and a later batch imports them) is written up as a reviewed proposal only; it is not implemented before the user decides (section 14, question 19) | User, 2026-11-18 |
| 57 | Batch granularity | Batches are cut by row and memory budget, not one per module: one `Init` declaration alone reaches 261,853 rule rows and 13.3 GiB, and 160 to 256 easy theorems fill 15 to 16 GiB (measurements of 2026-11-18, in the stashed throughput report). Strata follow the dependency order of the batches | Drafting choice by the orchestrating agent, shown to the user in the plan of 2026-11-18; not a user decision |
| 58 | Coverage baseline order | Split step 2 into the `Init` baseline and the Mathlib baseline so that refusal classification could be checked on known cases before measuring the larger export. | Coordinator, 2026-11-19 |
| 59 | Full Mathlib emission | Defer it until accelerated Nat and quotients have rules. The shard implies about 4.5 hours at default caps and 195 hours at raised caps. Cap hits and quotient refusals dominated the shard failures, and 4,541 default-capped Init declarations observed accelerated Nat operations beyond succ and beq. | Coordinator, 2026-11-19 |
| 60 | Raised-cap `Init` estimate | Measure the early export-order prefix and sample 400 remaining capped units because the full retry had about 15 hours left and the planned Nat rules will change the capped population. The sorted sample was subsequently stopped early, limiting the estimate to its covered index range. | Coordinator, 2026-11-19 |
| 61 | Number moved | The recorder-priority decision is recorded in row 64. | Coordinator, 2026-11-19 |
| 62 | Accelerated Nat selector groups | Extend decision 49 beyond inductive admission to the accelerated Nat reductions and their digit helpers. Keep `nat-add-nil` and `nat-add-snoc` together in their own group. Measured in the section 11.17 diagnostic sample, all `red-nat-*` rows plus the addition, product, power, shift and logic helpers accounted for 21,071 of 5,742,632 rows (0.367%) across 29 Init certificates and 177 of 1,998,956 rows (0.0089%) across eight Mathlib certificates. These shares include the constructor reductions and standalone addition. Source: the per-unit `rules` histograms in `docs/reports/recorder-cost.json` at `3dfa1ec`. | Coordinator, 2026-11-19, pending user confirmation |
| 63 | Link milestone and sizing | Close step 12 for the B1 implementation. Assign three checks to step 14, where decision 57 fixes batch budgets. Measure an exclusive-machine K proof near one million rule rows including peak memory, its pass-through and the two-child level. Repeat the link measurement at the chosen row and memory budgets. Check B2 capacity during key generation as specified in section 10.5. | Coordinator, 2026-11-19 |
| 64 | Recorder cost priority | Run step 9 before steps 6 to 8. After step 5, 498 of 600 sampled Init units still hit a default cap. The full raised-cap Mathlib scan was estimated at 195 hours. | Coordinator, 2026-11-19 |
| 65 | Subject of a unary join (no longer applies, row 66) | With only the left proof present, pass through its subject and check its context or weakening path. The alternative N(X,EMPTY) adds a Merkle level at every lift and makes the planned root depend on key alignment. Pass-through preserves the ordered subject tree, theorem paths and R=N(M,D) through every lift. | Coordinator, 2026-11-19, pending user confirmation |
| 66 | Accumulator statement (generalised by row 72) | Sequential chain. A batch proof takes the accumulator root from A to B, the next from B to C, and a join composes A → B and B → C into A → C. Replaces the coverage statements with Join and Weaken of row 5 and the strata of rows 13 and 14; rows 27 and 65 no longer apply. Appendix F and sections 10.5 to 10.8 are the superseded draft | User, 2026-11-19 ("A batch proof takes from root A to B, then the next one takes from B to C and so on. A join proof takes A->B and B->C and proves A->C. This keeps it sequential") |
| 67 | Accumulator structure (superseded by row 71) | A sparse Merkle tree indexed by the declaration address, used as a key-value map with one entry per address. Dropped in row 71 | User, 2026-11-19 ("we should probably replace the Merkle tree with an SMT, indexed by the address. Since the hash is unique, this gives us a key-value map") |
| 68 | Map variant and update (superseded by row 71) | Path-compressed sparse Merkle tree, a leaf at the first depth where its key prefix is unique; insertion by the usual update (witness the leaf on the prefix, split, recompute the root, about log n hashes). Variable-length hash chains are witnessed in an AIR | User, 2026-11-19 |
| 69 | Initial root | A proof exposes an initial and a final root, and arbitrary initial roots are supported. `vlean-link` and `vlean-join` stay as scaffolding, the planner branch stays unmerged, and nothing is implemented while the design is open | User, 2026-11-19 |
| 70 | Tree of maps (refined by rows 71 and 72) | A dynamic Merkle tree whose leaves are tagged map roots, one map per library, so that independently proved libraries can be combined and versions can coexist; a join appends a library or updates one map in place. Considered and replaced by rows 71 and 72 (section 7.7) | Proposed by the user, 2026-11-19; replaced by the user the same day |
| 71 | One plain tree | One kind of tagged binary tree of free shape holds the proved entries; a library is a subtree. The address-keyed map of rows 67 and 68 is dropped: it is not needed for soundness, and a new version of a library then contains the old one as a subtree | User, 2026-11-19 ("Yes, I like the approach"), on the drafting agent's recommendation |
| 72 | Composition by subtree replacement | From A → B and C → D with A the root of a subtree of D, derive C → F with B in place of A; replacing the whole tree is the special case. A rearrangement rule rebuilds a tree from digests that open to the old one, for deduplication and rebalancing; pruning is allowed because checking for it would cost extra logic. Goal: core Lean infrastructure in which proofs made by others are appended without coordinating placement | User, 2026-11-19 |
| 73 | Details of section 7 and section 10.9 | The leaf keeps the `LEAF` tag with a zero packed field. Openings and replacement paths have 0 to 256 levels. A link hangs a batch's canonical export tree at one anchor, in an append form node(d, X) or a fill form X; the fill form is not gated on an empty anchor, because filling over a subtree is pruning. A library's subtree is the canonical tree over its batch export trees. A join has one mode: Replace with one or two children (left the tree being edited, right the replacement), or Rearrange on the after root of one child, with the empty constant allowed as an item. No convention is fixed for the before root of a library with several dependencies. The two new join tables take the reserved positions 42 and 44 | Drafting choices by the drafting agent when the user asked to finalise the design, 2026-11-19; not individually reviewed by the user |
| 74 | No recursion depth counter | Composition is unbounded proof-carrying data: no proof is rejected for the number of joins below it. The depth public value inherited from OpenVM saturates at 2 instead of counting (the encoding is the drafting agent's, section 10.9) | User, 2026-11-19 ("no depth counter, this is unbounded pcd") |
| 75 | Accumulator node in sponge form | P(P(H(83), left), right); K retains its existing boundary | User, 2026-11-19 ("Use Poseidon in sponge mode for hashing"; remedy A of question 22) |
| 76 | B0 circuit layout | Sections 10.10 and 10.11 fix all row layouts, zeroing and selector equations, bus indices and messages, uniform rank-zero terminal rows for both path tables, a single row for each statement with three join mode selectors, the indexed 24-bit Rearrange root size and positive free split, optional positions 42–44 in joins and 42–46 in L, and direct child/output profile equalities in AIR 0. Retain the measured presets subject to key and trace checks. If L exceeds 2,000 registered columns, narrow the layout or derive compatible parameters and recheck the affected keys (section 10.10) | Drafting choice by the B0 worker, 2026-11-19; not reviewed by the user |
| 77 | Computational accumulator claim | Interpret P → Q by reduction of exhibited invalid triples and typed openings (sections 5.2 and 7.2). Assume efficient recursive knowledge extraction at arbitrary composition depth and structured binding of declaration encodings as well as accumulator and K-boundary binding. Judge the triples in a common declaration environment: the verifier supplies the theorem statement, K's admission supplies its proof, and the proof's dependencies count against its axiom bound. A conditional verifier authenticates its complete assumption tree (section 7.6). | User, confirmed 2026-11-19 (“heuristic knowledge soundness for recursion is a fine assumption”; “collision resistance, it's a standard assumption in all these kind of recursive systems”) |
| 78 | B2 long-chain test execution | Keep six successive saturated recursive proofs in the ordinary suite. Run the chain exceeding 256 joins in timed, memory-limited segments with a verified proof carried between them. The accepted statement, pins and depth profile are the same at every saturated lift. | Drafting choice by the B2 worker, 2026-11-19; not reviewed by the user |
| 79 | Planner and publication | Section 7.8 specifies the versionless manifest with expanded before tree and ordered batches, strict and assume planning, scoped resumable proof jobs and native theorem check. | Drafting choice by the B3 worker, 2026-11-19; not reviewed by the user |
| 80 | B4 planning and publication | Use importer-only estimates from saved scan records, a configurable K memory budget, exact external assumptions, and explicit opt-in for conditional results. Publish arbitrary composed after trees in postorder with ordered whole-batch references and expanded individual entries. Retain the closed old-root proof for the stale-link demonstration. | Drafting choice by the B4 worker, 2026-11-20; not reviewed by the user |
| 81 | B5 review resolutions | Enforce K’s existing 100-bit target at link construction, use explicit conditional opening opt-in, reserve up to 1,800 MiB against the observed row-fit residual, and isolate the PhaseA workflow run and executable. Use J0 for the second compression check, read the bus indices from the registered L Path and J0 Item lookups, and use a fixed seed for four reproducible pseudo-random inputs. | Drafting choice by the B5 worker, 2026-11-20; not reviewed by the user |
| 82 | Kernel key sets deferred | One kernel verifying key per proof tree: every entry is assumed to be checked by the same kernel. Sets of kernel keys (question 11, candidates B and C) are left to the future | User, 2026-11-20 ("delegate to the future, now assume all terms same kernel") |
| 83 | Sponge form for every hash | Every object hash of `docs/hashing.md` and K's boundary (the import fold, the export tree and the core) move to sponge form: the header is the initial carried half and each payload item is absorbed in turn, as the accumulator node already does (row 75). Supersedes the header-last form of row 30. Not yet specified or implemented | User, 2026-11-20 ("everything in sponge form") |
| 84 | `Init` root in strict mode | The final accumulator of an `Init` run contains only proven declarations: no premises, before root `E` | User, 2026-11-20 ("strict, prove the final accumulator containing only proven terms of course") |
| 85 | Status of rows 73, 76 and 78 to 81 | The 256-level cap of circuit paths and the absence of a convention for the before root of a library with several dependencies are accepted. The other choices of these rows are acceptable for now and stay unresolved: the user wants to revisit them | User, 2026-11-20 ("all decisions seem ok for now, but don't mark as resolved yet, I want to revisit. For sure the max 256 and no convention are fine") |
| 86 | S1 boundary and vector format | Reserve tag 87 for the ordered import occurrences, bind their count in the initial header and absorb ZERO for zero occurrences. Open all three CORE steps at an L singleton. Add an imports vector kind. | Drafting choice by the S1 worker, not reviewed by the user |
| 87 | Inline recursor metadata | Retain the seven inline INFO_REC fields and their cost. Accept the local-opening estimate in question 20 under the scoped assumption of section 7.4(c). The original figure assumed M=2^16. User, 2026-11-20, confirmed the decision after reviewing 2^92.3 at K’s M=2^28 range, 2^98.3 at M=2^16, and about 2^106.3 for a targeted second opening of an honestly admitted info. | User, 2026-11-20 ("ok whatever, document but it's fine 2^98") |
| 88 | Greedy admission batches | “What if we construct a DAG and greedily allocate definitions that depend only on terms that are already in batches? No need to put them in order” and “I don't think there is anything wrong with checking multiple inductive declarations in the same batch”. | User, 2026-11-20 |
| 89 | S2 placement, replay and budget | Prefer a fitting current-batch user, then export index. Replay whole public units and bisect in admission order. Budget for expression-store mix and actual padded cells under the measured reserve of section 10.19. Use the missing Rose seal as the RoseBox must-reject case and check zero-import rejection at the individual limb equations. Document display-name over-exclusion in singleton recovery and retain the existing option syntax. | Drafting choice by the S2 worker, not reviewed by the user |
| 90 | Reuse derived conclusions throughout a certificate | “are we deduplicating every rule application? We should, each rule can export how many times it want in AIRs” and “this seems like an obvious optimization that saves concretely”. | User, 2026-11-20 |
| 91 | S3 recorder identities and operation shortcuts | Translate source and target fields by position, preserve distinct ambient locals, share fresh binder-opening witnesses, and compare the complete typed result before a cross-hook shortcut. Retain the fixed-rank publications and their interval checks. Reserve the largest singleton in a packing proposal and bound speculative replays against measured work. | Drafting choice by the S3 worker, not reviewed by the user |
| 92 | Implement judgment entries and test focused splits | “instead of writing to the MT the full term, we write 'ghost temporary terms' that we use for the full type checking. For example if checking def eq of two terms is a huge derivation tree, we can do it in one recursive call, record that def eq in a leaf, and then just read it in the upper layers. This plays nicely also with forgetting subtrees, we can forget about ghost terms later once we have done the full type checking of the term.” “Implement the discussed approach. My goal is to have as much as possible Init terms proven. When testing for this, do focused tests on terms that don't fit, or reduce the batch size to split small terms into multiple batches.” | User, 2026-11-20 |
| 93 | Judgment boundary | Retain CORE and the section 7 rules. Use tags 27, 57, 73 and 90, fixed INFO_FACT and empty AXSET. Authenticate every reached slot at zero on import and below the local positive provider rank on export. Exclude block admissions from judgment batches. Retain full axiom accounting and audit the whole strict after root. Extend §7.4(c) to the four typed headers. The one-key policy of row 82 prevents composing old S2/S3 proofs with G2 proofs. | Coordinator and G0 drafting choices and consequences, awaiting owner confirmation, 2026-11-20 |
| 94 | Free variables across pieces | “let's just deduplicate them and just say multiple fvar(b, type) mean the same thing”. | User, 2026-11-20 |
| 95 | Validity of a judgment entry is derivability in the rule catalog. | “Yes of course R1 is fine, we want to split rule derivation across batches, not change how things are checked”. “As a general principle: this should be equivalent of checking the whole term in one batch if we had enough room”. | User, 2026-11-21 |
| 96 | Scope of single-store realization | Accept G1 on the abstract derivation induction of §8.14.3 and its single-store result for recorded cuts and agreeing slot witnesses. Track the mixed-interface representation theorem as open question 24. | Coordinator, awaiting owner acknowledgment, 2026-11-21 |
| 97 | Kernel AIR inventory at G2 | Use separate row-local AIRs per opening direction and kind and per open expression constructor. Set the measured inventory target to 224 under the hard 256 limit. | Implementation choice by the G2 worker, awaiting owner confirmation, 2026-11-21 |
| 98 | Structural result support | Remove the explicit support-containment check from K and replay. For valid imports, inclusion follows from catalog derivability. G2 initially retained the check without recording a decision. The independent verification measured its cost and found no soundness dependence. Report this decision to the owner for acknowledgment. | Coordinator, 2026-11-21, awaiting owner acknowledgment |
| 99 | G6 sequencing | Begin G6 before G5 closes. G6 changes only the untrusted recorder and retains the same replay and export-core checks. G5 proceeds independently. | Coordinator, 2026-11-21 |
| 100 | Judgment entries | Row 92 supersedes the implementation hold of row 56. | Coordinator, 2026-11-21 |
| 34 | Hashing details | Tag values, header layout with inline packed values, canonical RFC 6962 tree shape, separate tags for the batch export tree, member enumeration (role, i, j), recursor rules naming the constructor by address, quotient package keyed by the address of `Eq` (`docs/hashing.md`) | Draft choice in step 2, not individually reviewed |
| 101 | Recorder work | I think number of rows should be comparable with number of steps of the lean kernel | User, 2026-11-21 |
| 102 | Equality emission order | Change emission to follow the kernel's order of comparison. The change is recorder only and is adopted without a separate owner decision because it does not change what is checked. | Coordinator, 2026-11-22 |
| 103 | Comparison-order exceptions | Retain early literal-universe congruence, the explicit String.ofList endpoint before delta, saturated quotient eliminators carrying surplus arguments through red-app, and closed Bool reflection in either orientation on re-entry. See §11.3 and §14 question 26. | G7 drafting choice, pending owner confirmation |
| 104 | Split test of the largest units | Try to split that, clear tmp | User, 2026-11-22 |
| 105 | Scope of the split test | Wait are you proving? Why? I was just asking what's the lowest ram possible for every term in init, given a rough estimate on row count and split | User, 2026-11-22 |
| 106 | Scope of the split test | Or I guess not the lowest ram but what's a reasonable ram that works, like 32 or 64 | User, 2026-11-22 |

Rows 19 to 21, 23 to 29, 34, 37, 39, 40, 41, 42, 43, 44, 45, 51, 52, 57, and 73 were written into the draft without being put to the user as questions. They are the
current design, but they can be revisited without the care owed to rows 1 to 18.

### A.2 Alternatives that were offered and not chosen

| # | Not chosen | Why |
|---|---|---|
| 1 | Hiding proofs behind a final SNARK wrapper; full zero knowledge at every level. Also the recommended "succinct now, ZK-ready". | The user does not care about zero knowledge at all, only succinctness. Theorem leaves still omit the proof term, but for cost, not for hiding. |
| 2 | Leaves keyed by Lean name (needs non-membership proofs, conflicts on merge); a content core plus a separately committed name map. | The user wants the key to bind the whole definition tree, with only a soft binding of names, so that two sets can be merged. |
| 3 | A fixed chain in which each batch proof carries root-in and root-out, like OpenVM segment chaining. (Overtaken on 2026-11-19: row 66 adopts statements between two roots, and Replace removes the objection, section 7.) | Ties a batch proof to its position; merging means re-proving. The user added the requirement to fix the final environment up front and prove segments in parallel, aggregated as a tree. |
| 4 | The recommended hybrid: custom AIRs for the hot path plus an OpenVM RISC-V guest running a Rust kernel for inductives and unsupported cases. Also a fragment-only prototype. | Rejected by the user: everything is designed from scratch, and OpenVM is used only for the proof system and its recursion circuit. |
| 5 | An ordered, append-only chain of roots, as the user first sketched. (Overtaken on 2026-11-19 by rows 66 and 72.) | Coverage statements make reuse and merging one hash plus one recursion node. The ordering the chain gave is kept as the stratum (row 13). |
| 6 | Theorem address includes the proof term. | Every proof term would be hashed in-circuit, and a verifier would need the proof to recompute an address. |
| 7 | Explicit contexts with pure de Bruijn indices (needs shifting tables and weakening rules); closures with an environment machine (diverges from the reference kernel). | Typed, levelled free variables give context-free, globally memoised judgments. |
| 8 | One wide AIR per judgment; a registry AIR per judgment matched to rule rows over a permutation bus. | Both conform to the documented single-table convention, but cost wide rows or an extra row and two interactions per fact. |
| 9 | A sponge over a canonical serialisation of the term (about five times fewer permutations). | Needs a serialisation spec and a decoder AIR. Kept as a fallback if hashing dominates (open question 3). |
| 10 | The recommended environment-wide axiom digest in the public values; no tracking at all. | The user wants per-declaration axiom sets, with the union logic kept cheap: skip when the two sets are the same, and keep the merge tables in optional AIRs. |
| 11 | Hand-written AIRs for every rule group. | More plumbing and more surface for soundness bugs; the catalog would be documented separately from the code. |
| 12 | Planning the root layer around OpenVM's BN254 config and the Halo2/KZG static verifier from the start. | Deferred. The EVM wrapper stays optional and must not constrain the design now. |
| 13 | Header-first Merkle-Damgard chaining; a rate-8 sponge (about 1.5 times the permutations). | Decision 30 originally chose header-last compression. Decision 83 supersedes it. |
| 14 | An untagged tree node `compress(left, right)`, one permutation per level, as OpenVM's untagged Merkle sub-AIRs compute. Sound with header-last objects, because a node can equal a leaf only through a Poseidon2 preimage. | The user preferred explicit domain separation that does not depend on how leaves are encoded (decision 31). |
| 15 | Nat as base-2^16 or base-2^8 digits; String as UTF-8 bytes. | Base 2^24 halves or thirds the permutations for large literals and recombines linearly from byte limbs; code points are what the kernel's string expansion uses (decision 32). |
| 16 | Hashing all of Lean's exported inductive, constructor, and recursor fields. | Every hashed field must be certified; informational fields are not needed (decision 33). |
| 17 | Keeping OpenVM's `VerifierPvsAir` and balancing trees with unary joins. | Building on a proven library would cost one recursion node per level of depth difference (decision 28). |
| 18 | Coverage statements Cov(S, C) with a stratum in every leaf, Join and Weaken (rows 5 and 13; Appendix F), with every link proved against the final root. | Replaced by the user on 2026-11-19. The order between batches had to be restored by strata; statements with a before and an after root carry it themselves, and weakening is not needed. |
| 19 | A sparse Merkle tree keyed by address (rows 67 and 68); a tree of such maps, one per library, with a linear merge of library trees (row 70). | Proposed and then replaced by the user on 2026-11-19. Uniqueness per address is not needed for soundness, an insertion costs about 2 log n node hashes, a map of a new version does not contain the map of the old one, and the rules never look at layers (section 7.7). |
| 20 | Forbidding pruning in Rearrange. | It needs openings in both directions and protects nothing a verifier relies on (row 72). |
| 21 | An ordered telescope with an injective correspondence to local identifiers on both sides of each judgment boundary. | Decision 94 makes identity structural. The open-term digest already commits to the full typed support. |

## Appendix B. References

- stark-backend v2.1.0, commit `a6b4761`: https://github.com/openvm-org/stark-backend
  (`docs/interactions.md`, `docs/stark-backend.md`, `crates/stark-sdk/src/config/mod.rs`)
- openvm v2.1.0, commit `df4e8c5`: https://github.com/openvm-org/openvm
  (`crates/recursion`, `crates/continuations`, `docs/vocs/docs/pages/specs/architecture/continuations.mdx`)
- zkPi: https://eprint.iacr.org/2024/267
- Ix: https://github.com/argumentcomputer/ix
- lean4lean: https://github.com/digama0/lean4lean
- nanoda_lib: https://github.com/ammkrn/nanoda_lib
- lean4export: https://github.com/leanprover/lean4export
- lean-kernel-arena: https://github.com/leanprover/lean-kernel-arena
- Lean PR #14896 (theorems opaque in the kernel): https://github.com/leanprover/lean4/pull/14896

Pins (roadmap step 3, 2026-11-17):

| What | Pin |
|---|---|
| Lean toolchain | `leanprover/lean4:v4.36.0` (githash `611c117`) |
| lean4export | `df81913` (export format 3.1.0), built with its `lean-toolchain` set to `v4.36.0` instead of its own `v4.36.0-rc1` |
| Mathlib | `leanprover-community/mathlib4` master at `7bf7466`, whose toolchain is `v4.36.0`, with the prebuilt cache |
| Rust toolchain | `1.100.0` (`rust-toolchain.toml`, workspace `rust-version`; since 2026-11-18, before that 1.91.1) |

Revisions read during the research pass. These are what the facts in this document were read from.
They are not pins; the pins for the Lean side are made in roadmap step 3.

| Repository | Revision |
|---|---|
| leanprover/lean4 | `cc15f31` |
| leanprover/lean4export | `df81913` (toolchain v4.36.0-rc1, export format 3.1.0) |
| digama0/lean4lean | `67f63b0` (toolchain v4.33.0-rc2) |
| ammkrn/nanoda_lib | `0da9f98` |
| leanprover/lean-kernel-arena | `ee0dec2` |
| leanprover/lean4checker | `91a7f0e` |
| argumentcomputer/ix | `bdd4304` |

## Appendix C. Glossary

| Term | Meaning in this document |
|---|---|
| address | For a declaration, the digest of its Lean name and content (sections 5.1 and 6.3). For a judgment, the tagged digest of its fact (section 8.14). |
| admission | checking one declaration inside a batch; an admission row provides its constant facts |
| admission rank | the rank at which a declaration is admitted; 0 for imports (sections 8.3 and 8.8) |
| batch | one kernel certificate and proof, possibly proving only intermediate judgments |
| block | a group of mutually defined inductive types with their constructors; it has an address but is not a leaf |
| certificate | the tracer's output for one batch: store contents, slots, and rule instances. Replayable without a proof system |
| constant fact | a fact about a slot (`ConstType`, `ConstValue`, and the block-member facts), carrying an admission rank |
| context root C | superseded: the tree in which a coverage statement of the earlier draft looks for imports (Appendix F) |
| core | the hash of (address, info digest, axiom set digest). Never the Lean library, which is called `Init` here |
| coverage, `Cov(S, C)` | superseded: the statement proven by link and join proofs of the earlier draft (Appendix F) |
| export | an admitted declaration or derived judgment listed in the batch exports |
| fact | a tuple asserted by one trace row as the conclusion of one rule |
| anchor | in a link, the subtree next to which, or in place of which, the batch's exports are put (section 7.3) |
| before root, after root | the two public roots of a proof above K; "P → Q" (section 7.2) |
| entry | a core in the accumulator tree (section 7.1) |
| fv-level | the de Bruijn level of a free variable. Not a universe level |
| import | a declaration interface or judgment assumed by a batch and authenticated at its before root by Link |
| info | Interface info of a declaration (section 6.3), or the fixed INFO_FACT digest for a judgment (section 8.14). |
| valid judgment entry | a typed opening with a finite derivation in the tree kernel key’s catalog from valid declaration interfaces, under structural variable identity (section 5.1) |
| judgment | one of `Check`, `Infer`, `Red`, `DefEq`, `LvlLeq`; its facts carry ranks |
| K | the kernel circuit. Lean's "K" elimination is always written "K-like" |
| leaf | a leaf of the accumulator tree: the hash of a core under the leaf tag (section 7.1). OpenVM's "leaf layer" is always written with "layer" or "preset"; store AIRs are "nullary", not "leaf" |
| level | a universe level, unless written "fv-level" |
| provider | a row that puts a fact on a bus with a multiplicity, so that others can look it up |
| rank | a number attached to a judgment fact; premises have smaller ranks |
| rule instance | one application of a rule: its name and the values of its variables; one AIR row |
| slot | per-batch handle for a declaration; constant nodes refer to slots |
| store | a table that holds objects (expressions, levels, arrays, literals, axiom sets, slots) and gives them identifiers |
| stratum | superseded: build-order number in a leaf of the earlier draft (Appendix F) |
| structural function | a function on stored terms defined by recursion on the term (section 8.6); its facts need no rank |
| subject root S | superseded: the subtree whose leaves a coverage statement of the earlier draft is about (Appendix F) |
| subtree, typed opening, path, under | the witness supplies siblings and directions from the exhibited digest to the root (section 7.1) |
| trace | AIR trace matrices. The search stage is "tracing" and its output is a certificate |
| Link, Replace, Rearrange | the three rules that produce statements (section 7.3) |
| valid core | validity of the exhibited declaration or judgment opening, section 5.1 |

## Appendix D. Stack notes for implementers

Read from the pinned sources unless marked otherwise. Paths are relative to each repository.

Dependencies

- From `https://github.com/openvm-org/stark-backend.git`, tag `v2.1.0` (commit `a6b4761`):
  `openvm-stark-backend`, `openvm-stark-sdk`, `openvm-cpu-backend`, and `openvm-cuda-backend` for
  GPU proving. This is how the openvm workspace itself depends on them.
- From `https://github.com/openvm-org/openvm`, commit `df4e8c5` (identified as v2.1.0 in the
  research pass; pin by commit): `openvm-recursion-circuit` (`crates/recursion`),
  `openvm-continuations` (`crates/continuations`), `openvm-verify-stark-host` (`crates/verify`),
  `openvm-circuit-primitives` (`crates/circuits/primitives`), `openvm-poseidon2-air`
  (`crates/circuits/poseidon2-air`).

Interactions (`crates/stark-backend/src/interaction/mod.rs`, `docs/interactions.md`)

- `InteractionBuilder::push_interaction(bus_index, fields, count, count_weight: u32)`.
- `LookupBus::lookup_key(builder, query, enabled)` pushes count `enabled` with weight 1. The caller
  must constrain `enabled` to be boolean.
- `LookupBus::add_key_with_lookups(builder, key, num_lookups)` pushes count `-num_lookups` with
  weight 0. The multiplicity is unconstrained and prover-provided.
- `PermutationCheckBus::{send, receive, interact}` push counts in {1, -1} with weight 1.
- All interactions with one bus index are combined into one balance check.
- Height constraints: for each bus, the sum over AIRs of (sum of weights on that bus) times height
  is below p; and the sum over AIRs of (number of interactions) times height is below
  `max_interaction_count`, which is the BabyBear order in the production presets
  (`crates/stark-sdk/src/config/log_up_params.rs`).
- The docs name "single lookup table" as a soundness assumption that must be checked by inspecting
  the verifying key. Section 8.2 is vlean's replacement argument.

Keygen, engines, parameters

- `add_air` registers an optional AIR and `add_required_air` a required one
  (`crates/stark-backend/src/keygen/mod.rs`).
- CPU engine: `BabyBearPoseidon2CpuEngine` (`crates/stark-sdk/src/config/baby_bear_poseidon2.rs`).
  GPU engine: `BabyBearPoseidon2GpuEngine` (`crates/cuda-backend/src/engine.rs`). `engine.keygen`
  takes the AIR list; `engine.debug(airs, &ctx)` checks constraints without proving.
- Presets in `crates/stark-sdk/src/config/mod.rs`, each with stated assumptions for 100 bits:
  - `app_params_with_100_bits_security(log_stacked_height)`: stacked height up to 2^24, at most
    100 AIRs, 5,000 constraints and 1,000 interactions per AIR, 30,000 columns, `w_stack` 2,048,
    degree 3.
  - `leaf_params_with_100_bits_security()`: heights up to 2^21, at most 50 AIRs, 1,000
    constraints and 100 interactions per AIR, 2,000 columns.
  - `internal_params_with_100_bits_security()`: as leaf, with heights up to 2^19 and `w_stack` 512.
  - Recursion presets use degree 4. The soundness calculation behind all presets is
    `test_all_production_configs` in `crates/stark-backend/tests/soundness.rs`.
- The `lean` cargo feature of `openvm-stark-backend` enables Lean constraint codegen.

Recursion (`crates/recursion`)

- `VerifierSubCircuit::<MAX_NUM_PROOFS>::new(child_mvk)` and
  `new_with_options(child_mvk, VerifierConfig { continuations_enabled, final_state_bus_enabled,
  has_cached })`. The default config is (false, false, true).
- It supports child keys with at most 256 AIRs, and at construction asserts that every child height
  constraint is implied by its own interaction-count bound (`src/system/mod.rs`).
- The child's public values arrive on `PublicValuesBus` as `(air_idx, pv_idx, value)`, a per-proof
  permutation bus (`src/bus.rs`).
- Working examples that verify non-VM AIRs: `src/tests.rs` (`run_test`,
  `test_recursion_circuit_interactions`). They use `circuit.commit_child_vk`,
  `circuit.generate_proving_ctxs_base`, and `circuit.airs()`, with fixtures such as
  `InteractionsFixture11` from `crates/stark-backend/src/test_utils/mod.rs` in stark-backend.
- Rules for keeping a verifier key independent of its child are in `crates/recursion/README.md`.
  Constant across layers: number and order of AIRs; number and location of cached traces; number,
  location, and hypercube dimension of preprocessed traces; interactions per row; number,
  location, and order of public values.

Aggregation in OpenVM, as the model for section 10

- `VerifierPvsAir` (`crates/continuations/src/circuit/inner/verifier/air.rs`) with public values
  `VerifierBasePvs` and `VkCommit { cached_commit, vk_pre_hash }` (`crates/verify/src/pvs.rs`). It
  uses `PublicValuesBus`, `CachedCommitBus`, and `PreHashBus`. `LOG_MAX_RECURSION_DEPTH` is 8.
- `VmPvsAir` and the rest of `openvm-continuations` are specific to the VM.
- Sub-AIRs in `crates/continuations/src/circuit/subair`: `merkle_tree`, `merkle_path`,
  `hash_slice`. A tree node is `poseidon2_compress_with_capacity(left, right)`, or a tagged
  compression when a tag is configured. They look hashes up on the recursion circuit's
  `Poseidon2CompressBus`.

Observed while building the stack spike (step 1)

- Build: the workspace pins Rust 1.100.0 in `rust-toolchain.toml` (since 2026-11-18; Appendix A,
  row 50). The pinned dependencies declare older minimum versions (openvm `df4e8c5`:
  `rust-version` 1.91.1; stark-backend `v2.1.0`: 1.90.0), and build unchanged with the newer
  compiler. Until 2026-11-18 the workspace used 1.91.1, openvm's `rust-version`; measurements
  dated before then (section 8.12) were taken with it. stark-backend must be referenced
  as `tag = "v2.1.0"`, exactly as the openvm workspace does, or Cargo treats it as a second source
  and the types do not unify; `Cargo.lock` pins the commit `a6b4761`. `openvm-recursion-circuit`
  pulls in `openvm-circuit` (the VM crate) as a dependency, though nothing of the VM is used.
- `VerifierSubCircuit<2>` has 39 AIRs (measured). It needs `VerifierConfig { continuations_enabled:
  true, .. }` for the cached-commit and pre-hash buses that `VerifierPvsAir` reads. With it,
  `ProofShapeAir` sends each child public value twice on `PublicValuesBus` (once for constraint
  evaluation, once for the aggregation AIRs), so the aggregation AIRs must receive every child
  public value exactly once.
- The child's constraint DAG becomes a cached trace of the parent. For the toy K it has 2^15 rows,
  more than the small test parameters' stacked height 2^12 (`LayoutHeightExceeded`); the spike's
  aggregation tests use `l_skip = 2, n_stack = 17`.
- The backend's verifier does not pin cached-trace commitments; `VerifierPvsAir` checks a child's
  cached commitment against the commitment the child's public values record, and the final
  verifier checks the top proof's own cached commitment (`trace_vdata[3].cached_commitments[0]`).
- External AIRs use the sub-circuit's Poseidon2 AIR by looking up on `Poseidon2CompressBus` and
  passing the inputs as `VerifierExternalData::poseidon2_compress_inputs`; likewise for range
  checks.
- The recursion circuit's `Poseidon2Air<F, 1>` (one S-box register, degree 3) works as the hash
  table of a degree-3 app circuit. Its compression is the first 8 elements of the permutation, the
  same as `poseidon2_compress_with_capacity(..).0`.
- The prover returns `LogupZerocheck(NonZeroRootSum)` for a trace whose buses do not balance, in
  release builds too; with `assert_zero` the root numerator is not part of the proof.
- `engine.keygen` registers every AIR as optional; required AIRs need
  `MultiStarkKeygenBuilder::add_required_air`. `engine.debug` ignores required-ness.
- The symbolic interactions in `vk.inner.per_air[i].symbolic_constraints` can be evaluated on
  concrete rows (`crates/vlean-spike/src/interactions.rs`); the spike fills all multiplicities
  this way.

From the research pass, not re-read for this revision
- A Halo2/KZG static verifier exists in the openvm repository (`crates/static-verifier`).

## Appendix E. Not yet specified

Each item is open on purpose and is decided in the roadmap step named. Do not fill these in by
assumption elsewhere.

| Item | Decided in |
|---|---|
| Confirmation of the nested block encoding (`docs/hashing.md` section 9, specified as implemented and proposed as final, Appendix A row 52) | the owner's confirmation of decision 38 (row 52; left open on 2026-11-18, assumed meanwhile) (non-nested blocks are fixed by `docs/hashing.md` section 5.2) |
| General staged admission and recursor construction, inductive reduction and equality, literals, projections, and quotients | milestones M3 and M4 (current telescope opening and closing, hashing, positivity and admission rules are specified in `docs/rules.md`) |
| Bit widths of identifiers, ranks, strata, fv-levels, and universe-parameter indices; maximum Merkle path length | real values after step 5 (the toy used 10 bits throughout, section 10.3 item 9). Strata no longer exist, and circuit paths have 0 to 256 levels (section 7.1). Section 10.5 proposed 24-bit strata and 0–256 path levels pending full-height sizing. |
| A recommended layout for several independent base libraries | open, section 14 question 21. Section 7.8 specifies the implemented manifest format. Section 10.15 demonstrates one combined layout and duplicate removal. |
| Kernel key sets for libraries checked under different kernel keys | the user (section 14, question 11) |
| Library batch budgets and padded-cell planning | Phase B measured selected batches and uses a row-fit reserve (10.15). Phase D planner measurements remain open. |
| Full Init proof and decision 63’s near-million-row K measurement | After phase B (ROADMAP.md). The published full-export planning numbers are estimates. |
| Extension of sponge hashing to objects or K’s boundary, and cryptographic assessments | Section 14 questions 20–23. Section 10.17 gives the review boundary. |
| Measured cost of judgment boundaries, strict publication and updated eligible declaration count | G2–G4, section 8.14 |
| DSL syntax | roadmap phase D |
| Licence, CI, and repository conventions | the user |

## Appendix F. Superseded accumulator draft (record only)

This appendix is not the design. It keeps the accumulator text that sections 10.5 to 10.8
were written against: coverage statements Cov(S, C) over a subject and a context root, a
stratum in every leaf, and weakening. The user replaced it on 2026-11-19 (section 7,
Appendix A rows 66 and 71 to 73). Sections 10.5 to 10.8 cite these subsections as "section
7.1" to "section 7.5"; read those citations as F.1 to F.5.

### F.1 Tree

A binary Merkle tree of arbitrary shape. A tree is one of three things: `EMPTY`, a fixed digest
that denotes the empty set; a leaf as in 6.5; or an internal node `H(NODE, left, right)`. Domain
separation keeps the three apart. The tree denotes the set of its leaves. There are no positions
and no ordering between leaves.

### F.2 Coverage statement

Write E for tagged EMPTY, LEAF(t,a) for the typed leaf of core a at stratum t,
and N(x,y) for the typed NODE with ordered children x,y (section 10.5).
A **typed opening** from LEAF(t,a) to C starts at that leaf and folds zero or more
NODE levels, each with a free sibling digest and a direction bit, to exactly C.
A “leaf under C” in a context obligation means that such an opening exists.
This definition applies even when C is a free digest.

Child order determines the root digest. Membership of a core needs only an opening.

**Specified invariant.** For each proved node n with public roots S_n,C_n there
is a set B_n of verified K proofs with stratum assignments. Keep occurrences
of (proof,stratum) in the subject construction so that reusing a proof at either
the same or a different stratum is well-defined. At link, the subject is exactly
the export tree of its proof, one LEAF(s,a) per committed export occurrence at the
assigned s, or E for zero exports. Binary join combines the complete child
subjects with N and takes the union of their batch witnesses. Unary join retains
the complete left subject and its batch witnesses. These typed constructors
account for every subject leaf and every export occurrence of the contributing
proof occurrences. For every import a of every contributing (proof,s), including
proofs with zero exports, there is a t<s and a typed opening from LEAF(t,a) to C_n.
This witnesses Cov(S_n,C_n). B_n and the paths are private.

At closure S=C=R, the subject construction gives an actual tree. Under section
10.5's structured binding assumption, each typed import opening to R puts
that same leaf among its constructor leaves. Induct on the natural stratum of
the exported leaf. Every import witness has a strictly smaller stratum and
hence a valid core by induction. The pinned kernel implication establishes
validity of the export. This proves section 5.2.

### F.3 Rules

“C is a subtree of C′” in the weakening rule means that a checked sequence
of directed NODE levels starts at C and ends at C′. Append this suffix to
each typed import opening ending at C. When C=C′ the suffix can be empty.
A free digest C with no import openings carries no independent assertion of
subtree membership. Section 10.7 gives the zero-import example.

| Rule | Premises | Conclusion | Cost |
|---|---|---|---|
| Link | One verified K batch at s and one typed opening to C at t<s for each import | Cov(X,C), where X is its complete tagged export tree | One K verification and the boundary checks in section 10.5 |
| Binary join | Two present proofs of Cov(X,C) and Cov(Y,C) | Cov(N(X,Y),C) | One join proof, two child verifications and two subject compressions |
| Weaken | Cov(X,C) and a NODE suffix from C to C′ | Cov(X,C′) | Two compressions per suffix level, folded into the join that uses this child |
| Empty right slot (unary join) | One present left proof of Cov(X,C), possibly weakened to C′ | Cov(X,C′), with C′=C for an empty suffix | One join proof, one child verification and zero subject compressions |

Both present children may weaken independently to the same parent context.
EMPTY in a missing slot contributes zero proofs, exports and imports. Presence
comes from the verified proof count. A **present** right proof with zero
exports has subject E and contributes its import obligations. The binary
output in that case is N(X,E). A unary lift of X outputs X. At an odd batch
count the planner carries the singleton subtree intact. It inserts no EMPTY
leaf to round the count up. A final proof is always a join. Close a single
batch by linking it against its own subject and lifting that link once.
As in section 7.2, the verified batches are existential witnesses. Two
different zero-export batches have the same subject E. Each proof used must
still supply typed openings for all of its own imports.

### F.4 Why strata

Content addressing makes dependency cycles between declarations infeasible, since a cycle would be
a hash cycle. That is not enough here, because a kernel proof establishes an implication for a
whole batch: all imports valid implies all exports valid. Dependencies between batches can be
cyclic even when dependencies between declarations are not. Example: batch 1 exports x and z, where
z uses y; batch 2 exports y, which uses x. Batch 1 imports y and batch 2 imports x. The two
implications "y valid implies x valid" and "x valid implies y valid" prove nothing.

Two ways out were considered:

1. Argue that a derivation about a term can only use declarations in that term's dependency cone,
   so each export depends only on its own imports. This is a property of the whole rule catalog and
   would have to be re-established for every rule added.
2. Make the order explicit. Each leaf carries a stratum, and a batch at stratum s may import only
   leaves with stratum below s.

vlean uses the second. It costs one small field per leaf and one range check per import, and it
makes the cross-batch argument a plain induction on the stratum that does not depend on the rule
catalog. The planner assigns strata from a topological order of the batch dependency graph and
splits batches when that graph has a cycle. Strata need not be dense, so leaving gaps keeps them
stable when the dependency graph changes.

### F.5 Workflows

**Proving a library from scratch.** Addresses, info digests and axiom sets are all computable from
the export without type checking: the export contains the recursors and other declarations that
Lean's kernel generated, and axiom sets follow from the dependency graph. The planner therefore
fixes all batches, strata, and the final tree R before any proving. Every batch is proven and
linked against C = R in parallel, and the results are joined pairwise up to `Cov(R, R)`.

The canonical info of a block member is the hashing spec's encoding of what Lean generated. If a
tracer derives different info, that batch's exports will not match R. This is a prover-side
failure, never a soundness problem.

**Planner root and proof count.** For a fixed ordered list of N≥1 batch
subjects (including their strata), a singleton has its batch root. Otherwise
split the list after the largest power of two strictly below N and combine
the two recursively obtained roots with the typed NODE(left,right) constructor.
Only binary joins add theorem-path levels. Proof kinds, depths and positions
of unary lifts have no input to this root computation.

Count newly produced proofs, assuming the required batch witnesses and the
path/depth limits of section 10.7. A link has kind L, a join over links J0,
and a join over J0 or recursive joins J. Both present children use one key.
One unary lift takes L to J0, another takes J0 to J. Two J proofs can be
joined directly at different depths. From scratch the counts are N kernel
proofs, N links, N−1 binary joins and U unary joins, or **3N−1+U** proofs.
For minimum lifts on the specified split, U=1 for N=1 and U=0 for N=2.
For N≥3 the values of U at residues 0,1,2,3 modulo 4 are respectively
0,2,1,1. To see the count, singleton and two-batch groups have kinds L and
J0. Larger groups have kind J. A power-of-two group of size at least four
needs no lifts. At a split with such a left group, only a singleton or pair
on the right needs new lifts (two or one). A larger right group contributes
only its own lifts. The three-batch base case lifts the singleton once.

**Building on a proven library.** Given Cov(M,M) and a new development with
subject D, fix R=H(M,D)=N(M,D). Link the new batches against R. Open the base
context M to R in one left-child step, at the final join or an earlier lift.
Existing base proofs are reused. For a single new batch, produce one K proof,
one link, and lift the link once for a J0 base or twice for a J base. One
binary join finishes. The totals are **four or five new proofs**, respectively.
For a larger D the same rule charges one final binary join and the difference
in kind (0, 1 or 2 unary lifts) between the two ready inputs.
The one recursion node in the section 1 summary counts the final binary
join. The total recursion cost also includes any lifts needed to align keys.

**Merging two developments.** Given closed proofs for X and Y, fix R=N(X,Y).
Open the two contexts through the left and right NODE positions. For equal
kinds produce one binary join, including two J children of different depths.
For J0 with J, lift J0 once and produce one binary join, or **two new proofs**.
Either child can weaken at a lift. All later lifts may retain that context.

The from-scratch convention fixes one root per ordered batch list. Reuse
fixes one root per ordered pair of supplied subtrees. These agree when the
reuse boundary is the canonical split. For four singleton batches the canonical
root is N(N(a,b),N(c,d)). Appending d to the proven three-batch root gives
N(N(N(a,b),c),d). Requiring the same digest across those two workflows would
require regrouping the old proofs or restricting reuse boundaries. Unary lifts
affect neither digest.

**Upgrading a library.** A batch whose imports and exports are unchanged keeps its kernel proof,
because the kernel proof mentions no root, name, or stratum. Only linking and joining are redone.
