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
  Its format is defined in section 11.2 and implemented by `vlean-cert`: one certificate per
  batch, holding the stores, slots, boundary openings, and rule instances.
- **Trace generation.** Turns a certificate into AIR trace matrices. In this document "trace"
  alone always means these matrices, never the tracer's output.

Everything in this pipeline is untrusted except the certificate format as the reference checker
(`vlean-refcheck`) decodes it and the replay checks themselves; the circuit checks the same
relations. A defect in the importer, tracer, recorder or materializer can make an honest
declaration fail to certify, but it cannot make a certificate acceptable that the checkers would
otherwise reject.

The tracing kernel is a function-by-function Rust port of Lean's official C++ kernel (v4.36.0,
copied into `third_party/lean4-kernel` as the reference), since emitting rule instances touches
every function of a kernel (decision 18). `nanoda_lib` and `lean4lean` remain
references; `nanoda_lib` checks the pinned `Init` export without error and serves as a second
oracle. The port is tested differentially
against the official checker on the `lean-kernel-arena` suite, which includes proofs that must be
rejected. Its divergences from the C++ kernel are listed in `crates/vlean-trace/PORT.md`.

### 11.1 Import

`crates/vlean-import` reads lean4export output (from a file or a pipe) and computes addresses,
infos, and axiom sets without type checking. Reports for the `Init`, `Std`, `Lean` and `Mathlib`
exports are in `docs/reports/import-*.json`. The design relies on the following properties of
the pinned exports.

1. **Axiom sets.** Every export has exactly nine distinct axiom sets, over the four axioms
   `propext`, `Quot.sound`, `Classical.choice`, and `sorryAx` (the last only in its own set).
   On sampled theorems of Mathlib and `Lean`, the importer's sets agree with an exact
   reachability computation in Lean that follows `CollectAxioms`' edges
   (`crates/vlean-import/scripts/check_axioms.py`). They differ from `#print axioms` once
   (`Float32.ofModel.inj`), where `#print axioms` is wrong: its cache records an inductive's
   axioms while one of its constructors is still being processed, so the inductive's set misses
   that constructor's axioms. vlean's set is the correct one for the rule of section 6.4.
2. **Recursor order.** lean4export lists the recursors of mutual and nested blocks in no fixed
   order. The importer identifies them by name (`docs/hashing.md` section 5.2). The `types` of
   every block follow its `all` list.
3. **Nested blocks** are hashed with the non-nested rules over the original types and
   constructors; their auxiliary recursors get indices after the block's types (`docs/hashing.md`
   section 9, Appendix A, row 52). Nested types reach far: `Lean.Syntax` (in `Init`) is nested
   and `autoParam` mentions it, so everything with a default-by-tactic argument depends on a
   nested block (5,964 of 59,979 `Init` declarations). Nested blocks therefore stay in scope
   (decision 38).
4. **Nothing dropped, dependency order.** lean4export omits `unsafe` declarations unless asked,
   and partial definitions appear as safe opaque constants. Every constant reference resolves to
   an earlier declaration, so the export is in dependency order.

### 11.2 Certificate format and native replay

The certificate is untrusted witness data, not evidence of kernel acceptance; only the
reference checker or K can establish that. The top-level `Certificate` contains `stores`,
`slots`, ordered `imports` and `exports`, and a flat `rules` list. Certificates carry no
version; a certificate must be replayed with the catalogue it was emitted for (Appendix A,
row 53). There is no stratum or accumulator root: those belong to linking. There is no
compression, deduplication requirement, or failed-search history. The import and export vector
orders are the hashing orders of `docs/hashing.md`.

- `stores` holds expression, level, expression-array, and level-array tables, plus axiom-set
  witnesses. Each node table declares its provider count `N`; every row holds `seq`, `tag`, and
  its node. Its identifier is `seq * N + tag`, using checked integer arithmetic. Within a tag,
  rows appear in strictly increasing `seq` order, with gaps allowed. Each reference to a
  child in the same store must be smaller than its parent. Different stores have separate id
  spaces; cross-store references do not impose an order. No id, including zero, is a sentinel.
- Expression nodes are exactly the base-calculus forms of `docs/rules.md` section 2.3.
  They carry the witness attributes `lbr`, `fvb`, `lpb`, and `ax`. Levels carry `lpb`; snoc level
  arrays carry `len`, `lpb`; snoc expression arrays carry `len`, `lbr`, `fvb`. Empty arrays are
  explicit nodes. Axiom sets have an id, digest, and optionally their sorted address list; the
  empty set is explicit too.
- The slot table uses the same provider/sequence scheme. A slot has kind, universe count `u`,
  type id, optional value id, name digest, axiom-set id, and role (`imported` or `admitted` with
  its admission rank). `None` is the wire representation of the axiom dummy value, or an
  unopened imported value. Admission of a non-axiom requires a value even for a theorem, whose
  value is checked but never exposed as `ConstValue`. Each admitted slot's rank must equal the
  rank on its admission rule instance; neither copy overrides a mismatch.
- Each import opening names a slot and carries address, info digest, axiom-set digest, the
  opened info's named scalar/digest fields, and explicit type/value binding flags. This supports
  lazy opening: absent values and false flags provide no corresponding constant fact. Each
  export names a slot; its hashes are recomputed from admitted content. Inductive, constructor
  and recursor imports provide only ConstType, with scalar fields matching the INFO_IND,
  INFO_CTOR and INFO_REC hashes; `Import.recursor_rules` opens the ordered REC_RULE digest
  payload, whose length equals `num_rules`, and all other kinds require an empty vector. These
  import kinds cannot be admitted or bind values.
- A rule instance is `(rule, fields, rank)`: `rule` is the catalogue spelling; `fields` is a
  sorted map of named integers or digests, including all instantiated variables and premise
  ranks; `rank` is `None` for structural/hash/boundary facts and `Some(r)` for
  judgment/admission facts. Field names and premise-rank keys are specified in `docs/rules.md`
  section 14 and `docs/rule-fields.json`, shared through `vlean_cert::schema::catalog()`, which
  the tracer, the reference checker and trace generation all consume. The schemas name
  anonymous intermediate node/array ids (including `[x]`, `succ l`, and `nil`); these ids cannot
  be reconstructed by content lookup because stores allow duplicate nodes. The schema API checks
  names, wire types, and rank presence; it does not check derivations.

Integers and ids are `u64` on the wire; only provider counts and tags are `u32`. Digests are
eight canonical BabyBear `u32` limbs. Wire widths do not fix the circuit range-check widths
(Appendix E); intake bounds them as in section 11.18.

JSON is serde's pretty representation (unknown struct fields rejected); bincode is 1.3 with
fixed-width little-endian integers and trailing bytes rejected. Field maps accept arbitrary key
order and duplicate keys in both codecs; the last value wins. Certificate bytes are therefore not
a canonical encoding and must not be used as content identities; the checkers validate the
decoded fields. Readers take an explicit byte limit, which is a resource control, not a proof
of validity. No hashes or acceptance claims are trusted merely because a codec round trip
succeeds.

**What replay checks, and why it suffices.** The reference checker checks same-store identifier
order, recomputes attributes and axiom-set unions, canonical digests and boundary bindings, and
validates every structural row against its constructor and exact structural premises; recursive
structural dependencies decrease on input ids. It rejects unknown rules, missing or extra fields
and wrong field types. It validates ranked rules in increasing rank, with exact messages at each
selected premise rank, so every judgment rests on strictly lower-ranked facts (section 11.5).
Each admitted slot needs its own admission fact. Only an import with the corresponding digest
binding provides a rank-zero constant fact; rank zero belongs to imports. The digest walk
detects cycles across admitted slots and expressions. With valid import bindings it returns the
ordered import and export cores, the zero-seeded import chain, and the export root. The caller
authenticates imports; opaque and block-member address provenance stays conditional on the
import core. The paper context-extension argument is in the rule catalogue, section 4; section 7
there documents the open sort and pi injectivity obligations behind unique typing and subject
reduction, and the unfinished lean4lean environment model for valid inductive imports.

### 11.3 Declaration-local rule recording

The recorder (`TypeChecker::new_recording`) records catalogue rule instances for base-calculus
operations. The ordinary port remains the acceptance oracle for checked inference, equality,
and reduction; a deliberately naive reconstruction pass expands successful operations into
catalogue-sized derivations. Inferred types and reducts are checked for definitional equality
with the port's results, after canonicalizing every universe occurrence in both expressions by
complete catalogue level ordering; these comparisons always roll back and are not witness
premises. All hooks return the port's result.

Admission first runs the pure port with hooks detached, then reconstructs the admission and its
premises in a separate oracle checker with independent caches and counters. A hook-only
reconstruction failure on an intermediate subject therefore cannot reject an otherwise
representable admission, and oracle sub-decisions cannot modify the deciding port's caches.

**Comparison order.** Emission follows the kernel's order of comparison (decision 102), with the
exceptions of decision 103: literal universe congruence is checked early, closed Bool
reflection is tried in either orientation (and again on re-entry), an explicit string literal
against `String.ofList` uses its catalogue rule before delta, and quotient eliminators use their
saturated prefix and carry surplus arguments through `red-app`. Each successful step uses the
existing catalogue and each speculative branch rolls back on failure. The audit of the
comparison order is in `docs/reports/reviews/g7-dispositions.md`.

**Universe scopes.** Facts are declaration-local because their expressions mention universe
parameters by index, and indices mean different things in different declarations. Every hook
resolves its scope independently: the current declaration context gives its exact parameter
order (including unused parameters). Without one, the hook collects the parameters reachable
from the operation's inputs and carried free-variable types, in ascending export-name-index
order; it never inherits the previous recorder scope. Every newly emitted row's references are
checked against its target/source scope before the operation commits. Rules that instantiate a
constant's universes (`linst-*`, `linstl-*`, linsta-snoc, check-const/infer-const, red-delta)
take their source fields in the constant's `source_scope` and their outputs and universe
arguments in the caller's `scope`. This keeps equal raw arena handles from conflating parameter
indices of different declarations. Structural facts and level-order certificates are memoised by
scope and arguments.

**Rollback.** Witness rollback uses nested checkpoints that save only lengths, nesting depth and
the scope, so a checkpoint's cost does not grow with the witness. Rows and snoc cells are
append-only; on failure they are truncated, memo and free-variable-map writes are undone from a
journal in reverse order, and the scope is restored. Reused cache entries therefore always
retain their provider rows. Only explicitly recoverable rule-inapplicability errors permit
another alternative; cap hits, arithmetic overflow, scope and invariant errors propagate, so a
cap hit ends the declaration. Kernel arenas, local declarations and search caches remain live
across these failures, because rolling them back separately would invalidate the port's cached
handles. Attempt/rollback backtracking is unbounded: the row budget counts live rows, so it
bounds neither search time nor total work.

**Naive cost.** Reconstruction is deliberately naive: fresh hook oracles, repeated inference
during equality and retention of structural rows emitted by admission recursion. Unused ranked
rows are rare (75 among 34,808,564 rows in a full Init scan); unranked structural rows have
implicit uses and are not candidates for deletion based on the ranked-premise graph. The
recorder does not cache failed searches. Section 11.17 gives the recorder's cost profile.

### 11.4 Typed free-variable mapping

The recorder maps each recorded kernel free-variable handle to an immutable
`FreeVariable { level: d, ty: A }`: the declaration-local representation of `fvar(d, A)`.
The type remains a kernel expression handle, interpreted in the referring event's parameter
scope, until certificate materialization assigns store ids. Distinct kernel variables retain
distinct handles during recording even if their level and carried type coincide. As in section
8.4, materialization may retain duplicate rows or deduplicate equal `fvar(d, A)` nodes; abstraction
and freshness checks still apply to the resulting certificate.

Every recorded lambda/pi opening computes `d` as exactly `fvb(e)` for its subject; the
binding-equality and eta rules use the maximum of both subjects' bounds. This is the honest
generator's choice within the catalogue's `d >= fvb(...)` condition, not a stronger circuit
rule. Neither kernel local-context indices nor the number of previously allocated variables
contributes to `d`, so unused nested binders may have equal levels on distinct recorder handles.
Under decision 94 identical carried types at that level denote the same variable; the handles
still distinguish recorder operations and id-matched structural premises.

Creation and registration require `lbr(A) = 0`, all variables reached from `A` already mapped,
`fvb(A) <= d`, and representable `d + 1`. Live mappings cannot be reassigned; this immutability
keeps the attributes underlying structural memo entries stable. Types need not be rechecked
here: the typing rule's premises or conditional interpretation establish that they are types,
and the checkers validate the completed witness. Variables created by the unrecorded port are
scratch locals and do not become witness variables. An ambient variable created outside
recording must be registered explicitly, after its type dependencies; unknown handles are
errors, with no fallback to the kernel's local index. The normal declaration path starts closed.

### 11.5 Judgment and admission ranks

Ranks order the derivation: every ranked premise of a rule instance is a fact at a strictly
smaller rank, which the checkers enforce, so the facts a certificate uses are well founded. The honest recorder assigns every judgment (including
the auxiliary `LvlEqA`) rank `1 + max(actual ranked premise ranks)`, taking the maximum of an
empty list as zero. Structural facts have no rank. Optional premises omitted by equal
identifiers contribute no rank; imported constant facts contribute rank zero. Integer addition
is checked for overflow.

Admission also has an ordering requirement. Two independent axioms with `Check(sort 0, sort 1)`
at rank 1 would both get rank 2 from premise depth alone. The recorder instead assigns
`q = 1 + max(previous admission rank, actual admission premise ranks)`, with initial previous
rank zero. The previous admission rank is an ordering bound, not a fabricated rule premise or
a new bus fact. Every judgment premise is still strictly below `q`, and admission ranks increase
strictly in batch order. This refines the naive generation policy without changing the catalogue's
soundness conditions or imposing an exact-rank requirement on the verifier.

Each admission checks the declaration through a fresh port checker, reconstructs the premises of
its admission row, assigns `q`, then publishes its constant facts at `q`; only definitions
expose `ConstValue`. Later constant uses verify their environment interface against the
recorded provider and use its rank. Unadmitted environment constants are conditional imports at
rank zero; the materializer binds one consistent interface per imported slot and rejects
conflicting mid-batch changes, and the checkers check that binding. No API can assign arbitrary
constant ranks. Only after the whole operation succeeds is the declaration added to the kernel
environment; self-references, forward references and duplicate admissions are rejected. Errors
roll back rows, memos, constant ranks, admission metadata and the previous-admission bound, so a
retry does not consume a rank. Publishing requires an outermost transaction, so it cannot
publish inside a witness attempt that might later be rolled back. The kernel arena must stay
live across a batch's admissions until the scoped raw handles are materialized; admissions
reject arena replacement or shrinkage after an earlier admission.

### 11.6 Fragment observations and materialization

**Fragment report.** The port counts successful operations by excluded category (projections,
literals, accelerated Nat operations, quotients, theorem unfolding, structure eta, unit-like
equality, inductive admission) and labels each declaration `candidate`, `unsupported`,
`rejected` or `unchecked` (`vlean-trace --unsupported-report`). These counts are diagnostics
only: they describe execution of the selected attempt, including speculative branches, and
caches can avoid executing repeated operations. An excluded node can survive without executing
a counted operation, for example when an unfolded body containing a literal is closed by pointer
equality. Materialization must therefore validate every reachable node kind, including unfolded
imported bodies. Labels are local to a declaration and do not propagate through dependencies;
materialization must require an admission provider for every batch-local constant fact, or move
the dependency to the import boundary and bind its interface there.

**Materialization.** `certificate::Batch` and `emit_selected` translate scoped recorder events
into certificates. Types, values, levels, snoc cells, slots and axiom sets receive local ids;
attributes, axiom unions and boundary hashes are recomputed. Closed parameter-free terms share
ids across scopes; snoc cells share ids by children; free variables retain typed handle
identity. The selected API admits exactly the requested declarations and errors on any emission
or materialization failure. Unselected dependencies become explicit conditional imports when
their interfaces are representable. A frozen manifest prevents conflicting interfaces for a name
across the batch; used constant facts are checked before subsequent admission, and every
materialized slot is checked against the original interface. Only definitions may bind an
imported value, and values are opened when a recorded delta step uses them.

The `--all-supported` mode of `vlean-certify` emits independent conditional certificates for a
base-fragment target predicate (decision 44: accepted with theorems opaque and no excluded
observation, own type and value, unfolded bodies and transitive import types in the base forms).
It describes the historical base fragment; the coverage harness of section 11.15 supersedes it.
Its scan is in `docs/reports/certificate-emission.md` and `docs/reports/init-certificates-v9.json`.
Those certificates pass a transport, field-shape and ranked-premise audit only, which does not
replay structural relations: changing `d` from 1 to 0 on an `exists_true_left` defeq-eta row still
passes that audit, and full replay must reject it.

### 11.10 Kernel circuit stores and boundary

Each wire rule name has its own AIR and static interactions; the three digest assertions look up
facts from additional per-constructor digest AIRs. All consumers constrain the lookup count to
be Boolean. Each provider has a multiplicity column that is zero outside its active rows.
Optional judgment premises use a constrained comparison of the actual identifiers. Judgment
providers check positive conclusion ranks, and consumers check the exact premise message at a
smaller rank.

Identifiers, ranks, and naturals are 28-bit. A single 16-bit table checks a low limb and a high
limb, with the high limb scaled by 16 in a third lookup to enforce its 12-bit width. The
resulting bounds also keep differences away from BabyBear wraparound. Expression, level, and
array store edges decrease within their own identifier spaces. The expression store has four
providers, one per arity, using `seq * 4 + tag`. The level, array, slot, and axiom-set store
buses have one provider each. Their principal messages include the following fields.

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
Section 8.11 describes the ordering guarantee.

The AIR inventory exceeds the app preset's stated bound of 100 AIRs, and without selector groups
of the cold-path rules it would also exceed the recursion verifier's limit of 256 (section 8.13).
Phase D tracks fitting a production security parameter budget.

### 11.11 Constructor-free and direct-constructor admission

These are the singleton-block admission rules of `docs/rules.md` sections 9.1 and 9.2, which give
the equations. For a constructor-free inductive, the recursor is derived by verifying its exact
binder and application structure against the inductive's slot and by requiring the original
universes shifted by one position; a closed sort establishes the type's well-formedness,
constructor checks are vacuous and an empty inductive always supports large elimination. For
nullary and unary constructors, the proposition case derives small or large elimination from
the constructor count and the K flag from the sole constructor's arity; the positive-sort case
supports a closed nonrecursive unary field whose typing and universe bounds are checked at
earlier ranks. All block members share one admission rank because the remaining shapes are
established structurally; the existing ranked lookup enforces that any later use has a higher
rank. The ranked AIRs `direct-nullary`, `direct-unary`, and `direct-field` range-check their own
rank and require it to be positive, like every generic rule AIR (section 12, item 6), instead of
relying on its equality with the slot's admission rank. General telescope admission uses the
staged facts of section 8.9. The argument relies on the standard inductive extension and the
pinned Lean kernel's recursor construction (`third_party/lean4-kernel/kernel/inductive.cpp`);
the corresponding lean4lean well-formedness model remains unfinished.

### 11.13 Nested inductive admission

The recorder compiles each nested declaration into an ordinary checked mutual family. It records
discovery in Lean's traversal order, authenticates complete source blocks, and checks
specialization before restoring the original constructor types and generated recursor types and
rules. A specification fold hashes the original types and constructors into the block address
and collects the block's axiom set. The seal `adm-nested-block` verifies the typed container
recipes, the original block address, and the axiom set, and starts two same-rank publication
chains with fixed-multiplicity links that publish every public type, constructor, recursor, and
rule (`docs/rules.md` section 9.3). Each publication step reads only its own fields, premises at
smaller ranks, and the chain links; the reference checker mirrors this and requires every
same-rank link to be provided and consumed exactly once. The original type facts used to type
the recipes are scoped to the sealed admission interval.

The private family has ordinary admission facts and its own addresses, and a certificate may
export those members as independently checked declarations. The public nested types, rules, and
recipes must be free of private references, including projection owners. An auxiliary recursor
index above 99 is rejected by both checkers, because the circuit spells `rec_k` with at most two
decimal digits.

**Universe spelling.** Specialization instantiates the container's universes with the
simplifying instantiation `LInstS` of `docs/rules.md` section 3.10: one rule per simplification
of Lean's `mk_max` and `mk_imax`, each a semantic identity, so the specialized universes of any
certificate are equivalent to the pure substitution. The honest recorder records the branches
the port takes and so reproduces the kernel's spelling; a prover may choose another equivalent
spelling, which yields a distinct recursor info at the same address. Every core binds the
address, info, and axiom set. The port recognizes unchanged universe children (`update_max`) by
hash-consed identifier, while the pinned kernel uses pointer identity; where the two differ, the
recorder would emit a spelling that is valid but differs from Lean's, with a different info hash.
The pinned `Init` and `Std` scans showed no such case.

No honest fixture reaches `linsts-proj`, `nested-expand-proj`, and `nested-restore-proj`
(elaborated constructor types contain no primitive projection, and neither do the kernel's
generated recursors) or `limax-zero-l`, `-one-l`, `-same`, `-plain` (specializing a container
whose universe Lean accepts does not produce these `mk_imax` branches); relation tests cover
them. Every other nested rule has honest rows in the fixture `tests/lean/NestedAdmission.lean`
that pass the AIR debugger. The nested block encoding is specified in `docs/hashing.md`
section 9 and awaits the owner's confirmation of decision 38 (Appendix A, row 52).

### 11.14 Adversarial certificates for inductive admission

Every other test certificate comes from the honest tracer, which emits a certificate only for a
declaration its port already accepted, or is a single-field mutation of one. A check that the
port performs but the trusted checkers lack would never be noticed. These tests build
certificates for inductive declarations **the kernel rejects** and check that the reference
checker and the circuit reject them too. Each case appends a hand-built block to
`tests/lean/InductiveAdmission.ndjson` (lean4export cannot export a declaration Lean rejects);
the catalogue of cases is `vlean_trace::lenient::cases`.

**Lenient switches.** `vlean_trace::lenient::Check` names the port's acceptance checks for
inductive admission. With a switch on, the port carries on as if that check had passed and the
recorder attempts the certificate as usual. Further `Forge*` switches make the recorder write the
rows a malicious prover would write where it would otherwise refuse. The switches exist only with
the test-only cargo feature `lenient-admission`, which only the trusted checkers'
dev-dependencies enable; no binary or library entry point enters a lenient scope
(`crates/vlean-trace/tests/lenient_unreachable.rs`, `PORT.md`), and a test compares certificates
emitted outside and inside an empty lenient scope. The default behaviour is therefore
unchanged: the pinned `Std` scan re-emitted with the release binaries is byte-identical to the
earlier emission.

**Classes.** For every case the ordinary port must reject the declaration with the intended
check. Then: *P*, even the lenient port cannot carry on; *N*, the recorder cannot write the rule
rows, because a row needs the violated property (weak evidence, so every N case has a forgery
where one could be built); *C*, a certificate is produced and both checkers must reject it;
*H*, a certificate is produced and accepted, but it certifies the kernel's member, because the
checker recomputes the recursor's info from its construction; *A*, a positive control. **No
certificate of class C and no forgery is accepted by either checker.** Outcomes, with the
violated kernel check and the rejecting rule, bus or AIR of each case, are pinned in
`crates/vlean-refcheck/tests/adversarial.rs` and `crates/vlean-circuit/src/tests/adversarial.rs`;
the circuit replays traces from a permissive witness generator that keeps lookups without a
provider.

Not built: forgeries for nested parameters with a loose bound variable, for a container applied
to too few parameters, for a constructor whose result is another type or too short, and for a
definition admitted inside a block's admission interval and used in a constructor field. The
duplicate-name forgery is weak: the name is hashed into the block address, so renaming a slot
changes every member address. These tests do not prove that the trusted checks are complete:
other bad declarations, other forgeries, and kernel checks not listed are untested.

### 11.15 Coverage harness and status

`vlean-coverage` is an untrusted driver (Rust workers, Python supervisor) that classifies every
unit of an export. Each unit checks one ordinary declaration or exports every member of one
inductive block, and writes its record to `units.ndjson` in dependency order; later units may
import an earlier one regardless of its result. These unit records are the planner's input.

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

The native opaque check runs first; an opaque rejection triggers a retry with theorem unfolding.
On opaque acceptance the worker attempts recording even when the native path used a missing
step, since reconstruction can find a different path. Classification uses the recorder's
explicit cap-hit state and the typed refusal in the escaping recorder error, not diagnostic
text. Resource-limit outcomes depend on the caps and on machine load: a live-row cap bounds
recording and a deadline bounds search, and either can precede a smaller successful derivation.

**Status.** The Mathlib native survey accepted all 739,452 declarations with opaque theorems;
none needs theorem unfolding (`docs/reports/coverage-mathlib-native.json`). At default caps, the
Init shard 0/100 replays 544 of 586 units in both reference replay and the AIR debugger, with 42
capped; on Mathlib shard 0/50, 12,765 of 14,783 declarations replayed and 2,018 were capped,
with zero uncovered declarations and zero replay rejections
(`docs/reports/quotient-string-run.json`). On these shards no declaration stops at an uncovered
step; the remaining failures are resource limits. A full Mathlib scan was estimated at about
6.4 hours at default caps and about 120 hours at raised caps with three workers
(`docs/reports/recorder-cost.json`).

### 11.16 Literal Nat reductions

Lean v4.36.0 accelerates one unary and fourteen binary natural operations; the catalogue covers
all fifteen (`docs/rules.md` section 7.1, which also states why each result is unique).
`Nat.log2` reduces by its definition, including at zero. The default numeral limit is 128 MiB.
The pinned runtime charges a minimum of one 64-bit machine word and rounds large values up to
whole GMP limbs: in the pinned x86-64 release (commit 611c117b), `lean_nat_size_in_bytes` returns
8 on the scalar branch, and otherwise `lean::mpz::size_in_bytes()` takes the absolute signed GMP
limb count shifted left by three. Literal typing and accelerated results and guards use this size
measure in the places specified in rules sections 6.1 and 7.1.

Two certificate conditions are stricter than kernel evaluation. The general `red-nat-pow` rule
charges the word budget even for base zero or one; the separate `red-nat-pow-base` rule covers
these bases. For forward successor, `red-nat-succ-lit` requires a zero-endpoint carry chain of
exactly `max(len(pred), 1, len(result))` steps, where the kernel computes the successor directly.

**Argued.** The operand premises use identical expression identifiers or a lower-rank `DefEq`
proof to identify the operand with its literal, where the kernel calls `whnf` on each operand.
Congruence of definitional equality permits substitution of each certified equal literal in the
primitive application, so the arithmetic relation on those literals gives a definitionally
equal result for the original application. Rule rows for products grow as O(mn+1) for m by n
digits; open question 9 remains open for large products
(`docs/reports/nat-accelerations.json`).

### 11.17 Recorder cost

A diagnostic sample of capped Init and Mathlib units (`docs/reports/recorder-cost.json`) found
that before reuse most rule rows were exact repeats of rows already in the certificate (mostly
reductions, typing and spine rows), and most emission time went to repeated free-variable-bound
and universe-scope traversals. Section 8.2 permits one provider for any number of identical
ranked lookups, provided reuse returns the provider's actual rank. The recorder therefore keeps
an operation cache for one kernel reconstruction hook, keyed by the ordered universe scope, arena
handles and operation mode, whose entries are removed on rollback; the reduction shortcut
requires a positive rank and a completed operation without a pending refusal. Section 10.20
describes the separate certificate-wide index of completed conclusions. No negative cache was
added: the port's equal-head failure cache was almost never hit. On the paired sample these
changes cut rule rows by 68.6% and instrumented emission time by 78.8%.

Two measurements bear on rule design. A transitivity rule would save little: few distinct
equality pairs had an earlier two-edge path through an intermediate expression when first
emitted (1.34% in the final sample, before charging for midpoint typing or symmetry), so
decision 16 stays in effect. About 23% of distinct rows are closed-subterm `inst-skip`
providers; letting a consumer discharge an `Inst(e,s,k)=out` lookup by checking `out=e` and
`lbr(e)<=k` directly would remove them, but it is a rule change whose extra consumer columns,
lookups and range checks have not been costed. The opt-in `recorder-metrics` feature reproduces
these profiles (`docs/reports/recorder-profile.md`).

### 11.18 Quotients, strings and intake widths

**Intake widths.** Both public checkers call `vlean_cert::width` before replay or repacking. Wire
identifiers in all six stores, and references to them, are bounded to 30 bits; ranks and numeric
payloads that K carries unchanged (slot, conclusion and premise ranks, universe indices, store
bounds and lengths, integer fields in import openings and rules) are bounded to 28 bits. The
reference checker can request a narrower rank profile. The bounds exist so that both checkers
accept the same wire representations: without them the reference checker rejected a
consistently renumbered axiom-set id that K accepted after repacking
(`docs/reports/eq-axiom-set-id-certificate.json`). A prover can construct table rows directly and
bypass intake, so argued soundness uses the in-table checks: the store AIRs bound sequence
numbers, expression IDs, attributes, lengths and slot ranks, and ranked rules bound their own
rank and the difference from each required premise rank (sections 8.3 and 8.4).

**Quotients.** The quotient package is admitted by the rules of `docs/rules.md` section 9.4;
`Quot.sound` is an ordinary axiom admission, and its users (such as `funext`) carry its
singleton axiom set. For K reduction and structure eta the recorder takes the constructor's
parameters and levels from the exact family it proves for the major premise, not from the
native checker's choice: the two can infer different convertible representatives, and a
constructor built from the native ones leaves premises such as `red-iota-k` without a provider. Before speculative quotient reduction the recorder checks the major's native weak-head
form, so a stuck major does not spend rows on speculative reduction; the rule still requires a certified reduction of
the major when a quotient step fires.

**Strings.** Lean v4.36.0 compares the opposing function with `String.ofList` at empty universes,
and in iota uses core normalization for the expanded literal only when the cheap-recursion flag is
set, which neither kernel sets on this call path; the port follows both, which preserves
declaration results on these paths. During certificate search the recorder tries the guarded
equality while the opposing application still exposes `String.ofList`, where the native kernel
uses the test after lazy delta. Both paths require the same application shape, and the
certificate supplies the required lower-ranked reduction and equality. A separate right-hand head
with the same address and empty universe list is accepted. Equality, iota and projection are the
three consumers of the ranked expansion fact. Measurements are in
`docs/reports/quotient-string-preflight.json` and `docs/reports/quotient-string-run.json`.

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
