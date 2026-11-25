# vlean: succinct proofs of Lean 4 kernel checking

Status as of 2026-11-22. Section 10.25 records the G7 Init census and section 11.3 the kernel-order emission search. Section 8.14 specifies judgment entries for G1–G5 and records native replay measurements. K accepts ordered declaration and judgment boundaries. Sections 8.14.5 and 10.21 record the circuit and its measurements. Section 10.22 records G3 cut planning, production proofs from E and strict publication. S1 implements hashing v3 under decision 83. Section 10.18 gives the S1 baseline and section 10.21 gives the G2 pins. Measurements through B5 used v2. Phase B and milestone M2 are complete. Sections 10.16 and 10.17
record the stock verifier interface, the independent review and its limits. A full Init root
remains open. Design draft v0.6 replaces coverage statements and strata with the section 7
accumulator. Revision v0.5 bound Lean names into addresses. Roadmap step 1 results are in
section 10.3 and the code is the throwaway crate `crates/vlean-spike`. Roadmap step 2 (hashing) has a v3 implementation and independently checked vectors. The normative encoding is in `docs/hashing.md`. Roadmap
step 3 (importer) is done: `crates/vlean-import`, results in section 11.1. The base rule catalog
is `docs/rules.md`; the tracing kernel port is in `crates/vlean-trace` (step 5 in progress). A1
is done: the certificate format and shared codec are in section 11.2 and `crates/vlean-cert`.
A3 native replay is in section 11.9 and `crates/vlean-refcheck`. The A4 kernel circuit is in
section 11.10 and `crates/vlean-circuit`. The A5 CPU proof baseline is in section 8.12.
C1's constructor-free and direct inductive admission are in sections 11.11 and 11.12. C3's
nested inductive admission, checked in the circuit since the nested seal is in rule form, is in
section 11.13. Adversarial certificates for inductive admission (declarations the kernel
rejects) are in section 11.14.

The section 7 link is implemented in `crates/vlean-link`. Section 10.12 records the B1
measurements. Section 10.13 records the section 7 join implementation and its measured fit. Decision 77 was
confirmed by the user on 2026-11-19. The planner, scoped proving pipeline and native theorem
verifier implement section 7.8. Section 10.14 records their measurements and identifies the review records.
Section 10.15 records the B4 publications on pinned Init declarations and their native checks.

This document records the architecture agreed in the initial design session. It is the single
source of truth for the design and is written to be read without access to that session. The work
plan and its status are in `ROADMAP.md`.

How to read it:

- Appendix A lists the decisions, who made each, and the alternatives that were not chosen. Do not
  reopen a row marked "User" without asking the user.
- Appendix C is a glossary. Several words ("level", "core", "leaf", "trace", "K") have a fixed
  meaning here.
- Appendix D lists the stack APIs and limits that were read from the pinned sources.
- Appendix E lists what is deliberately not specified yet and which roadmap step decides it. If
  something you need is neither in the text nor in Appendix E, treat it as a gap in this document
  and raise it. Do not guess.
- Appendix F and sections 10.5 to 10.8 hold a superseded accumulator draft (coverage statements,
  strata, weakening). They are a record and a source of measurements, not the design. The design
  is section 7 and section 10.9.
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
| App preset assumptions for 100-bit security: at most 100 AIRs, 30,000 columns, 2^24 rows per AIR, 2048 x 2^24 stacked cells. | The kernel inventory (224 AIRs at G2, sections 8.13 and 10.21) exceeds the AIR count assumption (section 11.10). Phase D tracks the production parameter budget. |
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

Components and proposed crates:

| Crate | Role | Trusted |
|---|---|---|
| `vlean-rules` | The rule catalog, written in the rule DSL (section 9). | Yes: this is the kernel. |
| `vlean-dsl` | Compiles rules to AIRs, trace generators, a reference checker, and docs. | Yes. |
| `vlean-circuit` | Kernel circuit K: generated rule AIRs plus hand-written stores and hashing. | Yes. |
| `vlean-link`, `vlean-join` | Link and join circuits on top of `openvm-recursion-circuit` (proposed as `vlean-agg`; built as two crates). | Yes. |
| `vlean-hash` | The hashing spec in plain Rust: digests, addresses, info digests, cores, leaves, tree nodes. | Yes: the verifier uses it. |
| `vlean-verify` | Hashes a consumer’s kernel statement and verifies a theorem opening against an authenticated root (sections 5.2 and 7.6). | Yes. |
| `vlean-import` | Reads lean4export output; computes addresses, info digests and axiom sets with `vlean-hash`. | No. |
| `vlean-plan` | Batch selection and ordering, roots, paths, manifest and scoped proving pipeline (section 10.14). | No. |
| `vlean-trace` | Tracing kernel that emits certificates. | No. |

## 5. Statement and trust model

### 5.1 Definitions

- **Address**: an 8-element BabyBear digest that identifies a declaration by its Lean name and its
  content, including the addresses of every declaration it mentions (section 6; decision 2 as
  revised by the user on 2026-11-17).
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
in sections 5.2–5.3 and 7.2–7.4 in this extended sense for the G2 key.

### 5.2 What the final proof asserts

Under the computational interpretation of decision 77 (confirmed on 2026-11-19) and the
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
to the authenticated public roots (section 10.14). Local verifier key generation relies on the circuit definitions in
`vlean-circuit`, `vlean-link` and `vlean-join`.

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
toolchain (the pin is made in roadmap step 3). Completeness relative to the C++ kernel is not
claimed. It is measured.

Divergences are maintained as an explicit list, in the manner of lean4lean's `divergences.md`.

| Divergence | Effect |
|---|---|
| Rules are nondeterministic: the circuit accepts any derivation built from kernel steps, with no fixed strategy. | Each rule is a step the kernel may take, so an accepted derivation corresponds to a kernel that guesses every heuristic choice correctly. Soundness is argued per rule against the reference theory, not by comparison with the C++ search. This is the source of the efficiency. |
| Theorem bodies are never unfolded. | Completeness risk only. To be measured on Mathlib (section 14). |
| `let` is typed and reduced by substituting the value, with no let-bound free variables. | Inferred types differ syntactically from the C++ kernel's but are definitionally equal. |
| Declarations are identified by name and content. Name freshness is not checked. | Two declarations with the same name and different content have different addresses and may both be leaves of one tree (after merging two developments, say). A user always verifies a full address, which fixes the content, so this is harmless; a tree is not a Lean environment with unique names. (Until v0.5 addresses were content-only, which merged structurally identical constants with different names and made `Foo = Bar` provable for such inductive types; the user rejected that.) |
| `unsafe` and `partial` declarations are not admitted: the importer drops them and no rule admits them. | A safe declaration cannot mention them (section 3.3), so nothing provable is lost. |
| Targets kernel semantics of Lean v4.35 or later. | v4.34 fixed kernel soundness bugs (reported). |

## 6. Content addressing

### 6.1 Hash primitive

Poseidon2 over BabyBear, width 16, 8-element digests, as used throughout the OpenVM stack. Every
hashed object starts with a header that fixes its kind and arity. Binding of the resulting digest is computational (section 7.4).

The tables below fix which fields are hashed. The encoding itself is fixed by the hashing spec,
`docs/hashing.md`, which is normative. In short (decisions 30 to 33):

- `compress(a, b)` is the first 8 elements of the Poseidon2 permutation of `a || b`, the
  compression OpenVM's recursion circuit provides on its `Poseidon2CompressBus`.
- Decision 83 uses the header as the initial carried digest. Absorb each child in order
  by compressing the carried digest with the child. Absorb one zero digest for an empty
  payload. This costs max(1,k) permutations for k children. The header includes the
  count whenever arity is variable. The accumulator and K export branch use headers
  83 and 85 respectively.
- Nat literals are base-2^24 digits; String literals are sequences of Unicode scalar values;
  values that fit are inlined in the header.
- Block-member infos hold only what the kernel reads when checking dependents.

OpenVM's Merkle sub-AIRs are not used (section 10.3, item 8).

### 6.2 Expressions and universe levels

Each node is hashed from its tag, its small fields, and the digests of its children. A term
therefore has exactly one digest, independent of how the prover shares sub-terms or orders its
tables. (The one exception is the block-relative mode of section 6.3, used only to compute the
address of an inductive block.) No serialisation format exists.

Addressing is syntactic. Neither terms nor universe levels are normalised before hashing, so an
address is that of the declaration exactly as exported.

| Node | Hashed fields |
|---|---|
| bound variable | de Bruijn index |
| sort | level digest |
| constant | address of the declaration, digest of the level list |
| application | digests of function and argument |
| lambda, pi | digests of domain and body. Binder names and binder info are dropped. |
| let | digests of type, value, body |
| projection | address of the structure, field index, digest of the term |
| Nat literal | digest of the limbs |
| String literal | digest of the bytes |
| self-reference (block-relative mode only) | index of the inductive within its block |

Declaration digests require closed terms. Section 8.14 extends hashing to judgment operands. Metadata nodes are stripped at
import.

Levels: `zero`, `succ l`, `max a b`, `imax a b`, `param i`. Universe parameters are positional.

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

Representation: a sorted list of axiom addresses, hashed as a chain. The order on addresses is
element-wise on canonical integers, element 0 first (`docs/hashing.md` section 6). The empty set has a fixed digest. Because the list is sorted and
duplicate-free, equal sets have equal digests.

Per-declaration axiom sets mean that the same theorem statement can appear with two different axiom
sets, as two leaves with the same address. A user picks the leaf whose axiom set they accept.

### 6.5 Core and leaf

```
core = H(CORE, address, info_digest, axiom_set_digest)
leaf = H(LEAF, core)
```

- The name is inside the address (section 6.3), so the leaf has no name field.
- The leaf has no other field. The earlier draft put a stratum here (Appendix F); section 7
  needs none.
- The kernel circuit works only with cores, so changing where an entry sits in a tree never
  invalidates a kernel proof. Renaming a declaration changes its address and the addresses of
  everything that mentions it, so their batches must be re-proven.

## 7. Accumulator

Decided by the user on 2026-11-19 (Appendix A rows 66, 69, 71 and 72). Points marked
"drafting choice" are the drafting agent's (row 73) and may be changed without the care owed to
user rows. **B1 status correction, 2026-11-19.** The link implements section 10.10 and is
measured in section 10.12. The join retains the statement from the earlier draft kept
in Appendix F and sections 10.5 to 10.8. Its shared path table uses the new node. Section 10.9 states
what the circuits must check for this section.

### 7.1 Tree

One kind of binary Merkle tree holds the proved entries. In the notation of `docs/hashing.md`,
`compress` keeps the first eight limbs of the width-16 permutation P.

```
core  = compress(compress(compress(H(81), address), info digest), axiom set digest)
leaf  = hash(LEAF; core)
node  = compress(compress(H(83), left), right)
E     = hash(EMPTY; )
```

The accumulator constructors `leaf`, `node` and `E` use an overwrite sponge on sixteen limbs: start the first eight at the tag header, overwrite the last eight with each successive eight-limb block, permute, and take the first eight limbs after the final block (one zero block for the empty tree).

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
  levels (drafting choice); the native verifier accepts any length.
- To exhibit an entry c **under** T is to supply c and a typed opening of `leaf(c)` to T.
  A challenge also supplies the triple whose core is c. Validity in section 5.1 is a
  property of that triple. An opening under `E` exhibits a leaf/empty or node/empty collision.
- Write fold(x, π) for the root obtained by folding x along a path π.

The leaf has no stratum. Drafting choice: the `LEAF` tag keeps its value and the small field
of its header, which held the stratum, is zero. **B1 status correction, 2026-11-19.** `docs/hashing.md` section 7 and
`vlean-hash` now specify and implement these leaf and node formulas.

### 7.2 Statement

Write **P → Q** for the following computational statement under the pinned keys
(decision 77, **B1 status correction:** confirmed by the user on 2026-11-19). Quantify over any fixed interpretation of the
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

(c) The G2 statement also requires structured binding of the completed open-term
and tagged-fact encodings in section 8.14 (draft choice, decision 93).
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
by the kernel in that interpretation. Section 7.2 of the design permits
arbitrary before roots. Local consistency alone cannot discharge that premise.

The owner kept the seven inline fields. The alternative H(70,numRules)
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
no stratum in the leaf (compare Appendix F.4).

**Why placement does not matter.** Under (c), an exhibited import triple binds the same
declaration and interface wherever its leaf is opened. Any witnessed occurrence can
therefore discharge the corresponding import.

**Review result.** R1 accepted the fold lemma and rule cases as a computational
argument. It found that the existential root semantics claimed more, that induction
needed the private witnesses throughout the recursion, and that equality of exported
cores alone did not bind the user's declaration. Sections 5.2–5.4, 7.1–7.2 and 7.6
now state the exhibited-opening reduction, its knowledge assumption and the complete
before-root check. Assumption (c) covers declaration binding. The targeted work estimate
above and question 20 delimit the hash claim. Sections 10.10 and 10.11 specify the
ordered node lookups and shared path columns at circuit level.

R1b found that an address alone did not supply a declaration interpretation at a K
import. Section 5.2 now evaluates the triple in a common environment, extended by
admissions, including the imports used by theorem proofs. Sections 5.3 and 7.2
distinguish extraction and rule correctness from hash violations the reduction can
exhibit. The finite graph above bounds the candidate list and yields either all
before-root openings or a single sampled candidate. The typed hash assumptions name
shared calls, header-valued inputs and the fields omitted by the encodings. Question
23 records the heuristic composition assumption for the concrete transcript. The
computational reading is marked pending in decision 77, and “under” in the summary
and verifier shorthand denotes an exhibited path as defined in section 7.1.

The R1b re-check identified the proof-only axiom example, the need to quantify explicitly
over interpretations at an arbitrary P, and the scope of the pending decision. Section
5.2 gives the joint reading of section 5.1 items 1 and 3, section 7.2 specifies the
conditional quantifier and the output at an uninterpreted root, and row 77 records the
environment and proof interpretation. These preserve the statement-only theorem address
and per-declaration axiom bound (decisions 6 and 10). The final independent re-check
at `1cc99f3` confirmed this reading and the candidate bound with shared child proofs.

### 7.5 Workflows

**Planner (untrusted).** For one library the planner orders the declarations into batches by
row and memory budget (decision 57), such that every import of a batch is exported by an
earlier batch or is under the base root. A dependency cycle between batches is removed by
splitting or merging batches. Addresses, info digests and axiom sets come from the export
without type checking (section 11.1), so the planner computes every root before any proving.

**Shape of a library (drafting choice).** The subtree of a library is the canonical tree over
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

- **No strata.** In the earlier draft every link was proved against the final root, which
  contains the batch's own exports and those of every later batch, so "the import is in the
  tree" said nothing about order, and a stratum in every leaf restored it. With a before and
  an after root the order is in the statement.
- **No map keyed by address.** The user first chose a sparse Merkle tree keyed by address
  (rows 67 and 68). Uniqueness per address is not needed for soundness, an insertion costs
  about 2 log n node hashes against about two for a plain tree, and the map of a new version
  does not contain the map of the old one, so versions would not share.
- **No second layer.** A tree of maps, one map per library (row 70), was considered. The
  rules never look at layers: a library is a subtree, and what is above the libraries is
  glue made of the same nodes.
- **Pruning** is allowed because it is the cheaper variant and removes nothing a verifier
  relies on: a verifier only ever checks that an entry is under the final root.
- **Toolchains** are not part of an entry. See section 14, question 11.

### 7.8 Planner, pipeline and manifest (B3)

The manifest is one versionless JSON object with fields `before`, `subtrees`,
`batches`, `before_root` and `after_root`, with an optional `library_base` shape for
composition. A digest is an array of eight
unsigned integers below 2,013,265,921, in limb order. Each entry has a display
string `name`, digests `address` and `info`, and `axioms`, an array of
strictly increasing axiom addresses in section 6.4 order. Hash the list, triple
and leaf as in sections 6.4–6.5. Use the recomputed theorem address and chosen
axiom bound to identify an entry. Select a batch occurrence by batch and entry index. Select
a base occurrence by its left-to-right entry index in the expanded retained
base (`library_base` when present, otherwise `before`).

The before shape is a nonempty postorder array. Push E for `"empty"`, the entry
leaf for `{"entry":entry}`, or the named subtree root for `{"subtree":digest}`.
For `"branch"` pop right then left and push node(left,right). Each referenced
digest has an expansion in `subtrees` with fields `root`, `role` (readers require
`"base"` or `"assumptions"`) and `tree` (the same postfix grammar using
only empty, entry and branch). Check the expansions against their roots and the
before shape against before_root. Reject invalid limbs, unknown tokens, missing
expansions, stack underflow and any final stack size other than one. The expansions
make base-entry paths available within this document. Require exactly one expansion
per distinct referenced digest in the two shapes together. Writers use strings
for empty and branch. Readers also accept `{"empty":null}` and `{"branch":null}`.
Only the reconstructed trees enter the commitment.

Each batch is a nonempty array of entries in K export order. Apply the canonical
split of `docs/hashing.md` section 7 (largest power of two strictly below the
length, singleton unchanged) to its leaves and then to the ordered batch roots.
For a nonempty sequence the after tree is this library tree from E, otherwise
node(base tree, library tree) from a nonempty base. Use `library_base` when present and
`before` otherwise. Check after_root. Retain
the children, select an occurrence, and read its sibling digests and direction
bits upwards (section 7.1). A zero-batch plan has equal roots, no final proof,
and cannot by itself be published as a proof. A zero-batch manifest must omit
`library_base`. The planner emits no exportless batch.

The plan records ordered export-file unit indices, display names, rule-row counts,
memory estimates, and the names, addresses and reasons for exclusions and assumptions. Each batch records its
before and after roots, ordered import cores with paths to its before root, leaf
digests, the canonical export root and the address, info and axiom-set digests of each export in K order.
Its anchor has a digest, a path and the append/fill bit of section 10.12. Batch zero
fills E or appends to the base. Successive right-child anchors maintain the
canonical library shape of section 7.5. Reject a circuit opening above 256 levels.

A split plan distinguishes physical K batches from logical declaration
batches. The optional `pieces` map indexes physical batches. Each record
contains the ordinary extended certificate with its independent stores, its
logical batch index, measured cost and ordered typed import and export
occurrences. A judgment occurrence identifies its local operands, kind,
offsets, operand digests and triple. Its map key and sequence index locate
the opening in the saved certificate. Declaration occurrences refer to its
slots. Each physical batch carries its actual Link paths. The optional
`prunes` map indexes unary Join nodes and records their postorder retained
items, bottom-up paths, path row count and padded item/path cells. Plans
without splits omit both maps. The publication manifest uses logical batch
indices throughout. Its canonical root contains the complete declared
interfaces of the selected units.

For a split logical batch B → A, plan each producer, then the admitting
piece, as consecutive ordinary Links starting from B. Reconstruct every
before root from the logical prefix and the earlier physical exports.
Rearrange the mixed output to exactly A before the next logical batch.
The right-spine siblings of the logical insertion, its retained anchor
when appending, and the newly admitted leaf suffice. If the padded item
or path table exceeds its budget, first keep B and the admitted leaf,
then rebuild the suffix bottom up with B still available for the next
opening. The final stage drops that extra copy of B. Check each stage's
openings and computed root. `--prune-rows` defaults to the internal
preset limit of 524,288 per table. The worker constructs the actual
recursive proving context and checks backend fit before proving.

Plan-time replay and cutting precede every proof. `--record-rows` sets
the separate row cap for recording an oversized unit (default 1,048,576,
hard cap 2²⁴). Supplying it also permits a recorded resource-limit unit
to be retried. Workers load saved pieces from the durable plan. A
certificate or K proof can be reused after validating its actual boundary,
and Link and Join outputs must verify under current keys at the planned
endpoints. Resume validates every Link path and every prune witness.
The ordinary theorem verifier accepts a closed prior proof of a mixed
intermediate root. For strict publication use
`vlean-verify --strict-publication MANIFEST EXPORT POLICY OPENING PROOF`.
The verifier requires an empty policy before list, a proof from E and a
complete declaration-only layout at the policy root. It recomputes address
and info for each declaration from the consumer's export. The display name
is a lookup hint and the proof authenticates the opened axiom bound. It
rejects an unknown or mislabeled judgment leaf, an unexpanded subtree
and a recomputed policy with a judgment assumption.

An admission unit is one plain declaration or a whole inductive block, including
its public types, constructors and recursors. K permits selective export because
its conclusion speaks only about the exported leaves. The planner checks the
complete public member sequence against the input so that readiness and strict
exclusion apply to the same indivisible unit. A nested block's private shadow
members stay inside K.

For an executable plan, select eligible units in export order and replay each
unit to discover implicit imports. `--first N` counts eligible units in this
order. `--name` selects the unit containing the named public member. Pack the
selected dependency graph in batches. A unit is ready once all required cores
are in the base, an earlier batch or the current batch. Among ready units that
fit the remaining budget, prefer a user of a current-batch export, then the
earliest export-file index. Close the batch when every ready unit exceeds the
remaining space. Replay each packed sequence to obtain K's exact import order
and check its public exports. If replay fails, bisect in admission order and
check each half against its actual before tree. Strict mode removes failed, missing
and oversized units and their dependents. Assume mode keeps exactly the distinct externally imported cores missing from both
the planned exports and the base, in input unit and export order. Failed or unselected
entries unused by the plan retain their exclusion reasons. If the tree A
of new assumptions is needed, start from A on an empty base or node(M,A) on a
nonempty supplied base M. With no new assumptions start from the base itself.

Join adjacent ranges at the canonical split using binary Replace with the empty
path. Record chronological child indices, layers and both roots. Lift the lower
layer with unary empty-path Replace until the keys match. Lift a single link to J0.
Check plan.json and manifest.json against the published public roots. The run
stores certificates/ and kernel/ by K boundary commitments, links/ and joins/ by
plan index, and final.proof. Execute one job at a time inside a swap-free memory
scope. Check the certificate by replay and each proof natively under local keys
against the planned statement before rename. Repeat these checks to resume.
Replan in the same directory with `--failed-unit NAME` or a revised coverage
record to reuse K proofs with matching boundaries.

The native verifier takes the consumer's selected publication root, theorem and
kernel export, allowed axioms named in that export, the opening and final proof.
The JSON policy has fields `root`, `theorem`, `allowed_axioms` and `before`.
A name is a component array from the anonymous prefix outwards, with components
`{"str":text}` or `{"num":decimal_string}`. Policy tree tokens are `"empty"`,
`"branch"` and `{"entry":{"declaration":name,"axioms":[names…]}}`. An empty
array selects E or the supplied prior proof. An opening contains `address`,
`axiom_set`, sorted `axioms` and a leaf-up `path` of objects with digest
`sibling` and boolean `current_on_right`.
Generate the four pins locally. Authenticate both roots, then hash the theorem
statement and its address closure, resolve the allowed axiom names, hash the
exhibited axiom list, form the core and leaf and fold the path to the authenticated
after root, without a depth bound. For the before root use E, the consumer's full
postorder tree of explicitly interpreted declarations and axiom bounds, or a
separately verified E → M proof for the entire before root M. The result lists its
premises. The manifest's role labels convey no authority. For a mixed node(M,A),
one can explicitly accept every entry, or use unary Replace with E → M inside
node(E,A), then Extend the resulting transition with the library proof. In the
latter publication set `before` to node(E,A), `before_root` to its digest, and
`library_base` to node(M,A). The consumer reconstructs node(E,A) from A alone.
The ordinary B3 plan emits the uncomposed transition with `library_base` omitted.

A composed publication can carry an explicit postorder `after` array in place
of the implicit library layout. Its tokens are `"empty"`, `"branch"`,
`{"entry":entry}` and `{"batch":i}`. A batch token pushes the canonical root
of batch i; indices must enumerate all batches starting at zero in order.
Every branch pops right then left. Require one final tree, matching
`after_root`, and omit `library_base` for this form. The writer retains each
whole batch occurrence it recognizes, including duplicates. Other retained
leaves carry their full entries. A composed publication may contain only
individual entries or E, with zero whole batches. The expanded before tree
remains available independently. Rebuild both roots and compute a path by
batch position, or by left-to-right leaf position with `opening MANIFEST leaf I`
for the explicit after shape. Batch indices belong to one publication. For example, a Lift
whose input describes its base as individual entries retains those entries individually.
Open them by leaf position in the lifted publication. A whole-root extension of a mixed
base can instead retain the new library’s batch indices through `library_base`.

The command lines below take publication directories containing `final.proof`
and `manifest.json`. OUT is a fresh directory. PATH selects a subtree by a
root-down string of L and R; the empty string selects the root.

```text
vlean-plan lift OUT PUBLICATION
vlean-plan replace OUT LEFT REPLACEMENT PATH
vlean-plan embed OUT REPLACEMENT CONTEXT-MANIFEST PATH
vlean-plan rearrange OUT PUBLICATION ITEM...
```

Lift is unary empty-path Replace. Embed applies unary Replace inside the
specified context. Binary Replace requires the two published proofs to have
the same child kind; lift J0 once when combining it with J. Rearrange accepts
postorder root-down paths, `empty` and `branch`. Each output includes its full
manifest. The proof worker authenticates its result under local keys. A
consumer chooses the root and before evidence separately under section 7.6.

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
exactly what derivation checking needs. The stack spike exercised it (section 10.3, item 1): two store
AIRs on one store bus and two rule AIRs on one judgment bus prove and verify natively and through
the recursive verifier, and a circular derivation is rejected only because of the rank check.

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
gaps, each below 2^w, sum to p balances the bus and proves any fact. The stack spike's first
version had this bug; an external review found it (section 10.3, item 1). They are part of the fact's message. Ranks and admission ranks
share one scale. Rank 0 is reserved for imports. With section 8.14 it can provide an imported
judgment as well as a declaration interface. Every locally derived judgment has rank at least 1. The bit width is a parameter (Appendix E).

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

The A4 expression bus message is `(id, kind, f1, f2, f3, lbr, fvb, lpb, ax)`. Arrays are
snoc cells with their prefix, entry, length, and attributes. Section 11.10 records the base
calculus store and hashing layouts.

Each expression row also carries four attributes computed from its children:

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
sets. Imported sets can stay unopened wherever the digest checks suffice. Section 11.10
describes the base-calculus union constraints.

#### Repeated store records and binary expression rows

Within one catalogue rule, each typed store field initially authenticates its full
record. Before Phase D, a later inspection allocated another payload
and consumed another copy of the tuple. For the expression, level, both array,
slot and axiom-set stores, reuse the first record when bus, payload width,
affine id and gate agree. Compare gates structurally and ids by field offset and
summed coefficient per tagged cell (local, next or public, and index). Equal
witness values alone cannot establish identity. Limit the cache to the rule's
own Spec and to these stores. Each id has a unique providing row by the strictly
increasing valid prefix in `sequence` and, for Expr, the disjoint arity tags.
The 28-bit seq bound keeps even four times seq plus tag below the modulus.

On a live lookup, §8.2 implies membership, so all old payloads for the same
id agree. Project an old witness by using that common payload and subtracting
one from the store multiplicity per removed active demand. Extend in reverse
by duplicating the payload and adding one per restored demand. Multiplicities
are field counts free on valid store rows. An inactive lookup contributes zero.
Projection on inactive rows needs uses of the payload to be scoped to its
lookup gate, including downstream uses. The reverse extension always works.
The honest witness already reads both copies from the same (bus, id) entry. On rule padding the silent witness supplies
zero counts. The first lookup retains the original boolean count, unit weight
and affine message. No provider equation changes. Reuse precedes group
construction, so each remaining slot still belongs to one member and §8.13's
multiplicity-guard and silent-padding construction checks still apply.
The standalone expression-2 inventory stays at 221 columns and 65 slots at
this step. For inst-app, red-app and red-beta the respective column/slot
counts move from 88/15, 87/17 and 119/20 to 66/12, 55/13 and 75/14.
The key has 22,560 columns and 9,232 slots. Keygen now interns some identical
field equations on the same retained columns. Across K the scalar constraint
count changes from 10,312 to 10,299. Of the 27 frozen judgment probes, the
two that change describe group-admission and group-nested-seal.
[Record reuse review](docs/reports/reviews/phase-d-store-records.md).

For arity two, `expression_air` tests each legal kind with the gated zero
test on `kind - tag` and materializes its product with boolean `valid`.
The zero test enforces `diff * z = 0` and `diff * inv = 1 - z` when valid.
Hence each selector is exactly the tag indicator on a live row and zero on
padding. Distinct tags and the constraint that their sum equals valid imply
exactly one live kind. Write G for the sum of APP, LAM and PI selectors and B
for the sum of LAM and PI selectors. Both are boolean. Replace the three copies
of the following operations by one copy under G:

- Check `id - x - 1` and `id - y - 1` with the 28-bit range gadget and
  authenticate the two full child records a and b on Expr, one lookup per child.
- Test `b.lbr = 0` under B with the same zero-test equations. Materialize
  `t = B * (1 - z)` and use `b.lbr - t` as the right lbr input. On APP,
  t is zero even when the disabled zero-test witness is arbitrary. On LAM and
  PI this is the old saturating predecessor, including when the body is closed.
- Constrain the output lbr, fvb and lpb by their three componentwise maxima,
  and consume `AxiomUnion(out.ax, a.ax, b.ax, 0)` with count G.

Keep each kind's unused-field zeroing, its recognition, and the arity-three
LET construction. On the selected kind these are the original equations and
the same messages with count one. Off the three kinds every shared lookup
has count zero. A witness in either layout extends to the other by computing
the active gadgets and filling inactive products consistently. Gate sums and
messages are affine, product definitions quadratic, and gated products at
most cubic. This sharing takes place within a standalone store AIR.
The registered expression-2 inventory is 156 columns, 39 interaction slots
and 79 scalar constraints. The preceding layout used 221 columns and 65 slots.
For K the totals are 22,495 columns, 9,206 slots and 10,268 scalar constraints
across 225 AIRs.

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

The array conventions (entry j for bound variable k + j, innermost first) are the working choice.
Rule catalog v0 may change them, in this one place.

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

The full catalog covers, by group:

- typing: free variables, sorts, constants, application, lambda, pi, let, projection, literals;
  each in a checking and an inferring variant
- reduction: beta, delta, zeta, projection of a constructor, recursor on a constructor (iota),
  K-like reduction for `Eq`-like inductives, structure eta on a recursor's major premise, quotient
  lift and induction, literal operations, literal to constructor conversion
- definitional equality: reflexivity, symmetry, reduction on either side, congruence for each node
  kind, sorts and constants up to level equality, eta, proof irrelevance, structure eta, unit-like
  types, literal offsets
- levels: the order on `zero`, `succ`, `max`, `imax`, and case splitting on a parameter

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
| quotient | `Eq` has the expected shape; the AIR pins the four type digests computed from the fixed kernel templates in `vlean-hash/src/quotient.rs` |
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
  The importer rederives them from the pinned Lean v4.36.0 exports in
  `crates/vlean-import/tests/pinned_addresses.rs`. The reference-checker test
  `primitive_addresses` exercises each primitive rule. The circuit crate's `primitive_pins` tests exercise
  both checkers on the original 20 substituted addresses. The test
  `string_primitives_require_their_own_imported_addresses` substitutes all five additional pins. For each binary rule the
  two operations agree on the selected operands. For literal types and
  constructors the tests substitute the other type or constructor and
  supply its genuine constant-type premise. Each certificate fails replay
  at the pin and leaves only the address bus unbalanced in K.

The quotient rules bind five additional constant identities, the address of
the canonical Eq block member and the four addresses derived from its quotient
package. Together with the 25 primitives, these give 30 key-bound addresses. The importer test derives all five from
the pinned export and checks each member's info digest.

### 8.11 Batch boundary and public values

**Imports.** The import AIR is required and has one row per import occurrence. For a declaration the following bindings apply. A row holds a
core and opens it into address, info digest, and axiom set digest, and opens the info into its
fields. It provides the slot's constant facts with admission rank 0. It binds a digest to a local
expression through a `Digest` fact only where the batch needs the expression: the type when it is
used, a definition's value only if the batch unfolds it, a recursor's rules only if the batch
reduces with them.

The import list is complete by construction, without relying on a bus. (In the spike an invalid
row passes the accumulator through unchanged, so valid rows need not come first; section 10.3,
item 2.) The rows form a chain: a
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

### 8.12 AIR inventory and budget

| Group | AIRs (approximate) |
|---|---|
| Stores: expression (3), level, arrays (2), Nat, String, axiom set | 9 |
| Hashing: expression, level, array, and literal digests; Poseidon2 | 5 |
| Structural functions | 7 |
| Typing, reduction, definitional equality, levels | 14 |
| Declarations: imports, simple kinds, inductive stages, nested, quotient | 10 |
| Nat arithmetic | 5 |
| Utilities: range checkers, bitwise lookup, public values, export tree | 5 |
| Total | about 55 |

Budgets per kernel proof under the app preset:

- at most 100 AIRs and 30,000 columns in total;
- at most 2^24 rows per AIR; a hot table that needs more is split into identical copies, which the
  multi-provider design allows directly;
- the sum over AIRs of interactions per row times height below p, about 2.0 x 10^9. At around ten
  interactions per row this is about 2 x 10^8 rows, well before the cell limit of 3.4 x 10^10 is
  reached. **Interactions per row are the quantity to minimise.**

Rough scale, to be replaced by measurement in milestone M0: if one rule row corresponds to between
50 and 500 instructions of an efficient native checker, Mathlib is between 10^9 and 10^10 rule
rows. At 2 x 10^8 rows per proof that is 5 to 50 proofs before counting store, hashing, and
structural rows, which this estimate leaves out. The working guess is tens to a few hundred
batches.

#### A5 CPU proving baseline

The CPU engine proved and verified the full `PhaseA.lean` batch, including `idProof`, with no
declaration imports. It also verified a two-export Phase A batch and three fixture batches from
`InitSelected`, `ExistsTrueLeft`, and `EtaDomain`. For each verified proof, the public `exports`
root matched the canonical `vlean-hash` tree over cores computed directly by `vlean-import` from
the same Lean export in the requested order. The public import chain also
matched the reference checker. The batches with imports assert the conditional statement of
section 8.11.

| Batch | Imports | Exports | Active AIRs | Padded rows | Main columns | Main cells | Trace interaction slots | LogUp slots | Stacked columns | Proof bytes |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| PhaseA | 0 | 10 | 67 | 66,300 | 5,454 | 256,644 | 82,668 | 83,604 | 1 | 128,898 |
| PhaseA with imports | 2 | 2 | 40 | 65,694 | 3,508 | 157,634 | 67,658 | 69,028 | 1 | 96,466 |
| InitSelected | 4 | 5 | 72 | 69,632 | 5,788 | 706,454 | 229,664 | 230,224 | 2 | 130,850 |
| ExistsTrueLeft | 5 | 1 | 58 | 66,118 | 4,842 | 223,354 | 86,180 | 87,168 | 1 | 113,826 |
| EtaDomain | 3 | 1 | 75 | 66,282 | 5,800 | 233,606 | 89,174 | 90,208 | 1 | 129,970 |

Rows, main columns, and main cells sum over active AIRs. Each batch includes 65,536 range-table
rows. Trace interaction slots sum `height × interactions_per_row` over active AIRs, including
zero-count slots. The pinned backend uses `max(height, 2^l_skip)` for each AIR when sizing LogUp.
Stacked column counts come from the backend layout, and proof sizes use the backend binary encoder.

Timings are medians from three serial release runs on an AMD EPYC-Rome virtual machine with
Rust 1.91.1 and four Rayon threads. Median key generation took 51.5 ms once per run. Trace
generation starts from an emitted certificate. Proving includes preparing the CPU context and
transporting the key, and verification uses the resulting in-memory proof.

| Batch | Trace generation (ms) | CPU proving (s) | Native verification (ms) |
|---|---:|---:|---:|
| PhaseA | 18.7 | 2.078 | 21.3 |
| PhaseA with imports | 9.7 | 1.985 | 14.1 |
| InitSelected | 54.8 | 2.218 | 16.9 |
| ExistsTrueLeft | 14.9 | 1.972 | 14.8 |
| EtaDomain | 17.0 | 1.997 | 21.8 |

The baseline uses the pinned CPU engine with BabyBear, the BabyBear degree-four extension, and
Poseidon2. The backend's `test_system_params_small(2, 17, 3)` sets `l_skip = 2`, `n_stack = 17`,
`w_stack = 4096`, `log_blowup = 1`, and maximum constraint degree 3. Stacked height is `2^19`.
LogUp uses an interaction bound of `2^30`, a log message-length bound of 7, and 2 bits of grinding.
WHIR uses folding arity `2^3`, final polynomial log length 1, and six query rounds with 10, 4, 2,
2, 1, and 1 queries. Query, folding, and μ grinding use 1, 2, and 3 bits respectively. The proximity
strategy is `SplitUniqueList` with `m = 3` and `list_start_round = 1`. The pinned backend's
`SoundnessCalculator::calculate_from_vk` estimates 5.15 bits using the verifier's shape bounds for
the entire key. This figure describes the correctness-test baseline. The production
planner uses the SDK application 100-bit preset at log height 24. Link uses its
leaf preset and both Join keys use its internal preset. The current VK-specific
estimates are in §10.21. Section 10.25 gives the trace ceilings and links to the census report with the key constructor locations.
Phase D tracked the production parameter budget for the registered AIRs: 141 at A5, 195 with the selector groups of section 8.13, 198
with the nested seal, 199 with the natural-comparison group, and 198 after decision 22 (section 8.13).

Reproduce the baseline from the checked-in Lean exports with the following command.

```sh
RAYON_NUM_THREADS=4 cargo test --locked --release -p vlean-circuit --lib \
  native_proofs_match_importer_commitments -- --nocapture
```

The AIR debugger rejects the A3 semantic mutation cases and the additional boundary cases. The
CPU regression tests submit the same malformed witness traces to the pinned prover. For balanced
traces that violate local constraints, the release prover produces proof objects that native
verification rejects with `SumClaimMismatch`. The CPU prover returns `NonZeroRootSum` for cases
with unbalanced lookups before it emits a proof. Native verification also rejects a changed export
root in an otherwise valid proof. Missing rule fields and duplicate wire store sequence
numbers fail trace generation, and valid interleaved store identifiers preserve the export root.
Run the circuit crate's tests with `--release` to exercise the verifier on malformed proofs.

G2 adds eleven expression-kind AIRs for open digests and five ranked opening
AIRs in each boundary direction. Existing AIRs carry the occurrence selectors,
slot counters and batch mode. The resulting 224 registered AIRs leave 32 spare
under the recursion verifier's 256-child-AIR limit. The width and cost census
is in §10.21. Each new AIR has row-local constraints.

### 8.13 Selector groups of row-local rule AIRs

`VerifierSubCircuit` refuses a child verifying key with more than 256 AIRs (section 10.2). With
one AIR per rule, K had 313 AIRs (section 14, question 17). K therefore compiles the cold-path
rule AIRs into **selector groups**: n member AIRs become one AIR in which every row belongs to at
most one member. The construction is in `crates/vlean-circuit/src/air/group.rs`; the membership
table is `GROUPS` in `crates/vlean-circuit/src/groups.rs`. Every other AIR is unchanged.

**Member form.** Every AIR of K other than the range table and Poseidon2 is a `Spec`: a list of columns; constraints
`gate * (left * right - target) = 0` in which the four operands are affine combinations of cells
(so each constraint has degree at most 3); and interactions whose message fields are affine. An
interaction is a lookup (`count_weight` 1, count constrained boolean by the AIR), a provider
(`count_weight` 0, count minus a free multiplicity column `mult` with `(1 - active) * mult = 0`),
or a fixed provider (a boolean count on a permutation bus). Column 0 is the validity flag
`valid`.

**Row-local members only.** A member may not read another row: no next-row cell anywhere (in
constraints, interactions, or witness columns), no first-row, last-row, or transition constraint,
and no public values (which also excludes the required AIRs). `Group::new` panics on any other
member. All grouped rule AIRs are row-local; the stores, hash chains, name tables
(`direct-ctor-name`, `family-member-name`), `admission-span`, axiom-set openings, and the
required `imports` and `exports` AIRs are not, and stay standalone. Grouping AIRs with next-row constraints
(by stacking members in blocks with order flags) is possible but not implemented.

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
   right operand is the constant 1, and its target the constant 0 (`(1 - valid) * mult = 0`,
   written by `Spec::provide`). The group constraint `(1 - sel_i) * mult = 0` replaces it.
   `Group::new` panics on any other constraint whose gate vanishes at `valid = 1`, naming the
   member and the constraint. The 2026-11-18 inventory had 212 such provider guards. The key-level test checks every member of every current group.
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
shared between members for that reason: a slot is constrained only on rows of the member using it. (An
earlier plan put the selector into auxiliary *gate* columns `a = sel_i * gate'` shared between
members and used `a * (left' * right' - target')` without the selector. That form evaluates
member X's constraint on member Y's rows with Y's gate value in the shared slot, so it rejects
honest traces; without sharing, it costs one column per distinct gate of every member instead of
the maximum over members.)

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
group does not. `Group::new` checks it for every member (`check_padding` in `group.rs`): the
member's witness of an empty input, which is exactly what a standalone trace of the member is
padded with, must have `valid = 0`, satisfy every standalone constraint, and give every
interaction a zero count. Tests check that a member with a non-guard constraint gated by
`1 - valid`, a member whose padding row has a non-zero lookup count, and a member whose padding
row violates a constraint (`valid = 1` forced) are refused.

**Soundness invariant.** On a row with `sel_i = 1`, the other selectors are zero, every
constraint of member i holds over the row exactly as in the standalone AIR on a row with
`valid = 1` (case 3 because `q = left' * right'`, case 1 because the dropped constraint vanishes
at `valid = 1`), and member i's interactions have the messages and counts that the standalone AIR
has on such a row. Every other member's constraints are multiplied by zero, its counts are zero,
and its multiplicities are zero. On a row with no selector set, no member constrains the shared
pool or the product slots, which are free, but every dedicated provider multiplicity is
constrained to zero by `(1 - sel_i) * mult = 0`, so every count is zero. So the bus contributions of a group trace are exactly those of a set of valid
rows of the standalone member AIRs. Because members are row-local, whether a row is a valid row of
its standalone AIR depends on that row only. Every argument of sections 8.2 and 8.3 about a rule
AIR is an argument about its valid rows and their bus contributions, so it holds unchanged for
grouped rules. A group grants no freedom the standalone AIRs lack: a standalone row with
`valid = 0` contributes nothing either.

**Witness.** A member row is built by the member's own witness function and placed into the
layout; the auxiliary products are computed from it. Padding rows are zero, which satisfies every
group constraint. A group's height is `max(n, 2)` rounded up to a power of two, where `n` is the
sum of its members' row counts, like every trace of K: a group with exactly one witness row has
height two. A group none of whose members has a row is absent from the proof, like any optional
AIR. The
multiplicity filler assigns a looked-up count to a provider of member i only on rows with
`sel_i = 1` (`assign_multiplicities_where` in `vlean-spike`), because elsewhere the provider's
message is read from another member's columns and could coincide with a looked-up message. The
filler identifies the owner of the k-th interaction of a group's key by evaluation order. A test
evaluates every interaction of every group's key on random rows and checks that its bus,
message, count, and `count_weight` are those of the builder's interaction with the same index,
so two interactions on one bus cannot trade places unnoticed. That test protects completeness
only: the filler is untrusted, and a count it put on the wrong row would be refused by the
group's constraints.

**Which rules are grouped.** A group row carries the interactions of all members, so a group's
LogUp cost per row is the sum over its members, not the maximum. The first groups covered
inductive admission (including nested inductives), its structural helpers, the direct-admission
AIRs, and the block-relative digest AIRs of inductive blocks. Arithmetic also uses selector groups. The two carry rules occupy `group-nat-add`. The logic and shift
digit chains occupy `group-nat-logic-shift`. Comparisons, differences and products use three additional arithmetic groups.
Their selectors and interactions are independent of inductive admission. The structural helpers
`concat-*` and `apps-*` and the constructor-parent opening `ctor-parent`, which the warm reduction, projection, and eta
rules consume, form `group-reduction-helpers` (until 2026-11-18 they were members of
`group-structural` and `group-direct`). The hot base calculus stays one AIR per rule: stores, expression and level digests,
`inst-*`, `abs-*`, `linst*`, `get-*`, `spine-*`, the level rules, `check-*`, `infer-*`, the base
`red-*` and `defeq-*` rules, and the admission rules of axioms, definitions, theorems, and opaque
constants. The original iota, projection and structure eta rules stay standalone.
The two reductions with a String major belong to the cold String group. The largest arithmetic group has 643 interactions. Each group preserves its members' messages.

| Group | Members | Columns | Interactions | Constraints |
|---|---|---:|---:|---:|
| `group-quotient` | four quotient admissions, two reductions and four import openings | 296 | 255 | 556 |
| `group-string` | two list suffix rules, expansion, equality, projection and iota | 297 | 213 | 139 |
| `group-family-member` | `adm-family`, `family-ctor` | 646 | 263 | 213 |
| `group-admission` | `adm-empty`, `adm-direct`, `adm-direct-prop`, `adm-family-type`, `adm-family-block`, `direct-start` | 367 | 234 | 314 |
| `group-direct` | `direct-nullary`, `direct-unary`, `direct-field`, `ctor-field` | 544 | 196 | 458 |
| `group-family-hyps` | `family-hyps-nil`, `-plain`, `-rec`, `-erased` | 304 | 155 | 86 |
| `group-telescope` | `open-tele-nil`, `open-tele-snoc` | 182 | 63 | 59 |
| `group-structural` | `close-pi-*`, `close-lam-*`, `locals-after-*`, `contains-*`, `reverse-*`, `array-occurs-*`, `pi-tail-*`, `lam-tail-*` (16) | 119 | 118 | 115 |
| `group-occurs` | `occurs-*` (7), `uniform-*` (7), `annotation-leaf`, `-const`, `-step`, `scope-clear` | 269 | 171 | 471 |
| `group-inductive-helpers` | `ind-member-*`, `lparams-*`, `lam-prefix-*`, `bvar-app-*`, `block-type`, `ind-args-*`, `ind-app` (12) | 110 | 102 | 101 |
| `group-natural-comparison` | `red-nat-ble-*`, `red-nat-zero`, `red-nat-succ`, `red-nat-succ-lit` | 200 | 162 | 151 |
| `group-natural-difference` | ranked sub, beq, shifts and bitwise operations (12) | 246 | 529 | 616 |
| `group-natural-product` | schoolbook product, division, modulus, gcd, square-and-multiply (18) | 257 | 643 | 644 |
| `group-nat-add` | `nat-add-nil`, `nat-add-snoc` | 70 | 36 | 47 |
| `group-nat-logic-shift` | `nat-logic-*`, `nat-shift-*` (5) | 158 | 171 | 360 |
| `group-reduction-helpers` | `concat-nil`, `-snoc`, `apps-nil`, `-snoc`, `ctor-parent` | 88 | 33 | 29 |
| `group-block-digest` | `bldigest`, `block-digest-*` (11), `block-index-nil`, `block-index-snoc` | 106 | 99 | 60 |
| `group-family-fields` | `family-fields-*` (3), `nested-ctors-*` (3), `template-absent-*` (2), `nested-template-*` (2) | 157 | 186 | 150 |
| `group-nested-site` | `nested-copy-type`, `-ctor`, `nested-miss-head`, `-constant`, `nested-site-short`, `-clear`, `-replace` | 165 | 171 | 83 |
| `group-nested-expand-a` | `nested-expand-leaf`, `-const`, `-shadow`, `-app`, `-lam`, `-pi` | 148 | 170 | 105 |
| `group-nested-expand-b` | `nested-expand-let`, `-proj`, `-reuse`, `-new` | 261 | 180 | 85 |
| `group-nested-visit` | `nested-visit-nil`, `-step`, `nested-group-nil`, `-step` | 306 | 155 | 72 |
| `group-nested-scan` | `nested-scan-nil`, `-original`, `-aux`, `-finish` | 177 | 138 | 63 |
| `group-nested-restore-a` | `nested-restore-plain`, `-alias`, `-type`, `-ctor`, `-rec`, `-rule` | 273 | 180 | 60 |
| `group-nested-restore-b` | `nested-restore-app`, `-lam`, `-pi`, `-let`, `-proj` | 180 | 139 | 71 |
| `group-nested-recursor` | `nested-recursor-type`, `-rule`, `nested-map-seal` | 417 | 225 | 105 |
| `group-nested-spec` | `nested-spec-nil`, `-ctor-nil`, `-ctor-step`, `-member`, `-root` | 189 | 143 | 55 |
| `group-nested-seal` | `adm-nested-block`, `nested-publish-type`, `-aux` | 442 | 239 | 170 |
| `group-nested-publish` | `nested-publish-ctor`, `-rule` | 376 | 145 | 65 |
| `group-level-simplify` | `linsts-*` (8), `linstls-*` (5), `linstas-*` (2), `loffset-*` (2), `lmax-*` (8), `limax-*` (6) | 140 | 203 | 181 |

Columns include selectors, multiplicity columns, and product slots. The `inventory` example of
`vlean-circuit` prints this table from the verifying key.

**Measured effect** (2026-11-18). K has 192 AIRs: 174 standalone (including the range table and
Poseidon2) and 18 groups with 139 members. In total 22,745 main columns (was 34,689), 8,363
interactions (unchanged, since no interaction slots are shared), and 7,360 constraints (was
7,128). The per-AIR maxima are 886 columns and 336 interactions (`group-family-member`) and 471
constraints (`group-occurs`). `VerifierSubCircuit` accepts the key, and refuses the ungrouped
313-AIR key, in the circuit crate's tests, which at that time also bounded the inventory at 200 AIRs. Over the
1,019 non-nested inductive block certificates of the pinned `Std` scan, the sum over active AIRs
of `max(height, 4) x interactions` grows from 200.4 million to 260.1 million (30%), and main
cells from 647.6 million to 689.6 million (6.5%). Moving `concat-*`, `apps-*`, and `ctor-parent`
to `group-reduction-helpers` (below) lowers the same sum over the same 1,019 certificates from
255.8 million (the grouping as of 2026-11-18 before the move, which includes the later changes
listed under "Current inventory") to 240.7 million (5.9% less), and main cells from 689.4 million
to 684.2 million; these are admission batches, which keep paying the admission groups, so the
larger saving is in batches that reduce recursors or projections without admitting an
inductive.

**Which batches pay.** A group is active in a batch exactly when the batch's certificate has a
row of one of its members, and then every row pays the group's full interaction width. Most
groups serve only inductive admission. Four buses consumed by standalone rules outside admission
are provided only by group members, so the following batches activate a group even when every
inductive they use is imported:

- `Bus::Concat` (`concat-*`), `Bus::Apps` (`apps-*`), and `Bus::CtorOf` (`ctor-parent`), all in
  `group-reduction-helpers`: `Concat` is consumed by `red-iota`, `red-iota-k`, `red-iota-eta`,
  `infer-proj`, `check-proj`, `defeq-struct`, and `eta-major`; `Apps` by the three `red-iota*`
  rules only; `CtorOf` by `red-iota-k`, `red-proj`, `infer-proj`, `check-proj`, `defeq-struct`,
  `defeq-unit`, and `eta-major`. Every batch with a recursor reduction, a projection, or
  structure or unit eta activates `group-reduction-helpers` (43 interactions: 4 for each `-nil`
  member, 10 for each `-snoc` member, 15 for `ctor-parent`). Until 2026-11-18 a `concat-*` or
  `apps-*` row paid the width of `group-structural` (199 interactions) and a `ctor-parent` row
  that of `group-direct` (229 interactions), 4.6 and 5.3 times the current width.
- `Bus::NatAdd` (`nat-add-*`, in `group-nat-add`): consumed by `red-nat-add`. A batch that reduces
  a natural-number addition activates `group-nat-add` (54 interactions).

Every other bus that a standalone rule consumes and a group member provides (`Address`,
`ConstType`, `Admitted`, `ExportCore`, `CtorData`, `IndData`, `RecData`, `RecItem`, `RecK`) also
has a standalone provider (the import openings, the recursor rule chain, or the admission rules
of axioms, definitions, theorems, and opaque constants), so it activates a group only in a batch
that admits an inductive. The test `standalone_consumers_activate_only_hot_path_groups` in
`crates/vlean-circuit/src/tests/groups.rs` recomputes this from the AIRs' interactions: every
bus that a standalone AIR looks up and only group members provide must be provided by
`group-nat-add` or `group-reduction-helpers`.

**Inventory, measured with app(24).** G2 has 224 AIRs (194 standalone and 30 selector groups). §10.21 gives the Phase D widths, interactions, security level and recursion fit alongside the earlier key inventories. The earlier B5 K had 203 AIRs (173 standalone,
30 groups with 231 members), 26,285 main columns, 12,045 interactions and
10,428 constraints. After quotients and before Strings the counts were
202 AIRs, 29 groups, 25,859 columns, 11,751 interactions and 10,275 constraints.
Before quotients they were 201, 28, 25,454, 11,434 and 9,719. The maxima per AIR are 886 columns, 948 interactions and
696 constraints. At `d80892e` K had 198 AIRs, 25 groups, 24,596 columns,
9,349 interactions and 7,920 constraints, with maxima of 886, 336 and 471.
B5 met its local 203-AIR test bound. The key-specific calculation at a
stacked height of 2^24 gives 100.08983133159032 bits, limited by WHIR’s
shift/final round term (query sampling gives 100.089841). Link construction
requires at least 100 bits from the supplied K VK, including during local join
and native verifier key generation. Section 11.16 records the
measured leaf shape. The nested
specification fold and the seal are three new groups (`group-nested-spec`, `group-nested-seal`,
`group-nested-publish`; 1,204 columns, 671 interactions, and 324 constraints in total), and
`adm-family-type` gained a boolean column for the kind of its completion (one constraint in
`group-admission`). Every nested rule has an AIR; no rule of the catalogue is reference-only.
The simplification rules are consumed only by
`nested-copy-*`, a member of `group-nested-site`, so `group-level-simplify` (203 interactions
per row) is active only in batches that admit a nested inductive, as are the
three seal groups, whose facts only nested admission consumes.
`red-iota-k` gained one `CtorOf` lookup, the three ranked direct-constructor members of
`group-direct` gained the range check and positivity constraint of their own rank (section 12,
item 6), and the five unconsumed `tele-*` and `positive-*` members left `group-telescope`. The table above shows the current groups.

The ten members of `group-quotient` share 405 columns. The group has
317 interaction slots and 556 distinct row constraints. Its maximum
power-of-two height in isolation is 2^22. Each member uses its own selector.
The isolated inventory test checks the following measured counts before
keygen deduplicates equal polynomials. Removing any single assertion or
interaction from a member changes the corresponding count. The test also
checks the post-group key totals. The two count columns cover every zero-based
assertion and interaction index from zero through the stated count minus one.
This structural check detects deletions
even when another constraint implies the removed one.

| Row or interaction | Raw constraints | Interactions | Covering tests |
|---|---:|---:|---|
| Each of the four quotient admissions | 71 | 30 | `quotient_member_constraint_and_interaction_inventory`, `quotient_admission_requires_eq_and_its_member_template`, `quotient_use_requires_an_admission_provider`, `quotient_admission_requires_empty_member_and_template_axiom_sets` |
| Lift reduction | 118 | 77 | inventory, `quotient_lift_requires_its_sixth_argument`, `quotient_lift_reduces_its_major_and_reapplies_the_tail_in_order`, `real_quotient_exports_and_axioms` |
| Ind reduction | 116 | 76 | inventory, `quotient_reduction_checks_the_whole_spine`, `quotient_parameters_require_certified_conversion`, `quotient_reduction_requires_the_eliminator_constructor_and_function` |
| Each of the four import openings | 76 | 11 | inventory, `quotient_imports_pin_the_core_and_the_slot` |
| All ten selectors, their polynomial rewrites and provider guards | 556 distinct constraints in group | 317 in group | `quotient_members_select_the_standalone_rule_on_real_rows`, `an_unselected_member_counts_nothing`, group key/standalone tests and group inventory |

The String group and both literal tables have the following deletion checks.
`string_member_constraints_and_interactions_cover_real_rows` checks each
member's raw assertion and interaction counts, the two literal keys and the
group key. Removing a single entry changes its measured count. It also
compares the standalone and selected polynomials on real rows and on individual
column changes. The following tests check the meaning of the entries.

| Row or interaction | Raw constraints | Interactions | Additional covering test |
|---|---:|---:|---|
| `string-list-nil` | 45 | 31 | `string_suffix_binds_length_and_each_scalar_to_its_position` checks the end position |
| `string-list-cons` | 80 | 53 | The same test changes one scalar and its character. `string_suffix_rejects_wrong_kinds_universes_and_disconnected_expansions` checks the literal, digit, levels and suffix link |
| `string-expand` | 38 | 28 | `string_primitives_require_their_own_imported_addresses` changes the wrapper and the four list and character pins |
| `defeq-string` | 52 | 34 | `string_expansion_is_scoped_to_its_consumers` checks the right head and rejects using expansion as a general reduction. `string_equality_requires_the_pinned_right_head_even_on_a_convertible_alias` isolates the address check |
| `red-proj-string` | 81 | 55 | `string_certificates_cover_the_three_kernel_sites` uses the constructor field certified by projection. `string_major_reductions_require_their_own_expansion` removes the matching expansion |
| `red-iota-string` | 109 | 79 | The same two tests check the minor premise selected by `String.rec` and its ranked expansion |
| Six selectors and their scoped members | 139 distinct in group | 280 in group | Standalone comparison, selector and key-count tests |
| `literal-hash`, six scalar providers | 216 distinct in table | 183 in table | `string_lists_cross_the_inline_and_chunk_boundaries` deletes each provider separately and observes the missing scalar message |
| `literal-chunk`, eight scalar providers | 252 distinct in table | 206 in table | The same test includes the last scalar in a full chunk and the first in the next |

**Measured single deletions.** The field test
`quotient_and_string_single_deletions_change_the_rule_equations_or_messages`
in `crates/vlean-circuit/src/tests/groups/quotient_string.rs` computes
expected residuals and signed bus messages directly from the member row
layout, schema field types and pinned digests. It evaluates two deterministic
malformed field rows per group. For each probe it removes one equation root
or one interaction from the generated key, compares against the same
expectation and restores the entry. Each removed root loses an expected
nonzero residual. Each removed interaction changes the balance for its
bus, weight and payload. The three expansion consumers are included in
the six String members.

| Compiled group | Equation deletions detected | Interaction deletions detected | Semantic field test |
|---|---:|---:|---|
| Quotient | 556 / 556 | 317 / 317 | Single-deletion field test above, including admissions, reductions, imports and selector guards |
| String | 139 / 139 | 280 / 280 | Same test, including list construction, expansion, equality, projection and iota |

The raw assertion totals in the preceding tables include repeated lookup
gate booleans. Grouping substitutes one for a selected member's validity
flag, replaces off-member multiplicity guards with dedicated selector
guards and discards identically zero equations. Key generation interns
repeated polynomials. The deletion totals count the resulting distinct
assertions and every registered interaction once.

| Condition | Certificate or row test | Isolated failure or implication |
|---|---|---|
| Third constructor argument, lift and ind | `quotient_element_is_the_third_constructor_argument` | Substituting either the carrier or relation and rebuilding the output leaves only Get unbalanced. Replay reports the missing structural Get. |
| Whole list at position zero | `string_expand_needs_the_whole_list_and_literal_check` | Wrapping the genuine suffix at position one leaves only StringList unbalanced. Replay reports missing premise 0. |
| Literal scalar bounds | `literal_hash_checks_unicode_scalar_boundaries` | The three invalid digits fail a literal-hash Range lookup with recomputed limbs or a literal-hash equation with bounded limbs. D7FF, E000 and 10FFFF pass with the correct flag. Replay reads a Rust String, whose characters already exclude surrogates and values above 10FFFF. |
| Typed literal | `string_expand_needs_the_whole_list_and_literal_check` | Claiming the Check at rank zero leaves only Check unbalanced. Replay reports missing premise 2. |
| Eliminator and constructor address lookups | Field test and `quotient_reduction_requires_the_eliminator_constructor_and_function` | Argued implication for each lookup. The required ConstType comes from an admission or import for this slot. Both bind a slot of the checked quotient kind to its unique package address, Q₂ or Q₃ for the eliminator and Q₁ for the constructor. |
| Inductive kind of Eq at quotient admission | Field test and `quotient_admission_requires_eq_and_its_member_template` | Argued implication. The pinned Eq address authenticates the inductive member of the fixed block, including its role and index, under the address-binding assumption. |

**Interaction capacity.** With the app(24) key, the total across active AIRs
of interaction slots times effective height must be below the BabyBear order
p = 2,013,265,921 (sections 8.12 and 12.1). Thus an AIR with n interactions
has at most floor((p−1)/n) rows even before accounting for other tables.
With 643 slots, `group-natural-product` has a maximum power-of-two height
of 2^21 under this bound. For `literal-chunk` (144), `literal-hash` (129),
`group-string` (213) and `group-quotient` (255), the corresponding heights
are 2^23, 2^23, 2^23 and 2^22. The interaction bound alone gives 2^25 for
`expression-2` (39). The leaf preset caps that table at 2^24. Other active
tables share the same budget.
The backend includes the global and per-bus bounds in its key and checks the
height inequalities in the verifier as described in section 10.2 (`stark-backend/src/keygen/mod.rs` and
`stark-backend/src/verifier/mod.rs`).

**Review** (2026-11-18). The construction was independently reviewed by a second model, with no
soundness finding. The hardening that followed: the multiplicity-guard and silent-padding checks
of `Group::new` (above); tests that pin the failing equation of each mutation by evaluating the
verifying key's constraints on the mutated row (constraints are named through the group's
constraint list, re-derived symbolically and matched to the key's nodes) and require the debugger
to reject the mutated row, including an altered product slot (only its definition fails), a wrong
target under a correct slot (only the use fails), the same two on a slot shared by two members,
two selected members whose constraints both hold (only the selector sum fails), and selectors
`(2, -1)` (only selector booleanity fails); a test that a row of one member claiming another
member's data fails only the first member's constraints and that no interaction of an unselected
member counts, on any row, once its multiplicities obey their guards; a cross-check of every honest
member row against the member's original standalone constraints, and of single-column
corruptions (standalone fails exactly when the group fails); the interaction-order test above;
and the move of `nat-add-*` into `group-nat-add`.

### 8.14 Judgment entries (G0 specification)

Judgment entries split one rule derivation across batches. The rules check the
same premises in the same way whether the provider was local or imported.
Decision 95 defines validity by derivability in the existing catalog. The
owner's criterion is “As a general principle: this should be equivalent of
checking the whole term in one batch if we had enough room”.

The independent review checked structural identity, typed judgment validity and
the boundary rules. G1–G5 implement and test this specification.
[Review and dispositions](docs/reports/reviews/g0-dispositions.md).

A kernel proof may discharge a premise of another kernel proof. For example,
one batch derives a long `DefEq(a,b)` and exports it. The batch checking the
application then needs the two operands and an authenticated import. Only the
batch admitting the declaration makes its interface available to dependents.

**Evidence.** The census cut at Check, Infer, Red, DefEq and LvlLeq. The latter
includes the catalog's two natural offsets. LvlEqA and internal helpers remain
local. In twelve saved theorem certificates (eight Init, four Mathlib), all
twelve fit a quarter of their original modeled row cost, with median total
work 1.95× (range 1.31–2.33×). At that budget the share of exported facts
containing locals ranged from about 10% to 100%, including several around 80%.
Adding Inst gave no extra fits at that budget. The cost includes re-interning
stores and hashing operands at both ends. It assigns unit weights to rows.
It does not measure padded trace memory or proving time. Section 10.21 records the subsequent K proofs of small pieces. A stratified follow-up estimated that 99.08% of Init admission units
and 99.44% of Mathlib shard 0/50 fit or split after targeted retries at the
report's κ = 1.5 conversion. Recorder deadlines account for most of the
unclassified tail. At the conservative conversion some complete terms or
blocks exceed budget. These unit estimates precede strict dependency closure, authentication of all reached slots, and rank ordering.
[Certificate measurements](docs/reports/judgment-census/twelve-certificates.md).
[Coverage and limitations](docs/reports/judgment-census/coverage.md).

**Open terms and identity (decision 94).** The following elaboration of the owner’s identification is drafting. Each store node denotes the term
it represents structurally. An identifier selects a row and carries no meaning
of its own. Interpret fvar(d,A) as the variable with fv-level d and the
recursively represented type A. Thus fvar(3,5) and fvar(3,9) denote one
variable when rows 5 and 9 represent the same type. Syntactic equality here
uses the positional parameters and addressed declarations of section 6.
Convertible but differently encoded types can distinguish variables. Determine
the keys before interpreting universe parameters. Assign one context entry to
each distinct key in the transitive support, including carried types, in order
of fv-level, quantifying over every order within ties. lbr(A)=0 and fvb(A)≤d put every
dependency strictly earlier. Well-formedness requires each carried type to be
a type in the preceding context. We quantify only over the reached support and
allow arbitrary well-formed extensions. No context data or uniqueness check
is added to K. The recorder can share equal nodes.

For example the reduction of (λ z. x) x to x may be read using different
local ids for the two occurrences of x. They still denote one variable.
Changing the second occurrence to a different level or structural type changes
the opening. Opening a binder uses a level above all old support; closing by
id succeeds only if its fvb check excludes every surviving copy at that level.
An id match always suffices for term equality. A missed match by id can cost a
derivation. In inductive admission Contains reports exact *id* membership.
The minor type contains every result index, and closing it over the fields
would leave an unmatched copy at the field level. Such a copy cannot reach a
completed seal. Section 4 of docs/rules.md gives the family-by-family argument.
The soundness argument interprets conditional rules directly in this context:
identifying variables can make a formerly ill-typed subject well-typed, so
substitution into the old conditional statement alone would not suffice.

**Encoding.** Write H(t,...) for a zero-padded eight-limb header; start there
and absorb one digest per compression, or ZERO for zero payload items. Use
normal expression encodings recursively. At a free variable the digest is
hash(H(27,d); open-digest(A)), reading d and A from that expression row.
Both expression operands have lbr=0. Lexical bound indices, addressed constants
and projection owners, and positional universe parameters retain their ordinary
encodings. One positional universe-parameter interpretation covers both operands and their local types. The
boundary neither substitutes nor normalizes. Let L,R be the operand digests
in catalog order and F = hash(H(90,k,a,b); L,R). Kind k is 1 Check, 2 Infer,
3 Red, 4 DefEq or 5 LvlLeq. The first four take expressions and a=b=0;
LvlLeq takes ordinary level digests and a,b the natural offsets. Reject other
kinds until their schemas are specified. The address is hash(H(57); F), info
is hash(H(73); empty), and the axiom field is the ordinary empty AXSET digest.
Form CORE(address,info,axioms) and LEAF as in 6.5. The outer entry format
supports additional typed facts. Use a separate OpenExprHash relation for
judgments. EXPR_FVAR provides only on that bus. Ordinary ExprHash and BlockHash
have no fvar provider, including under recursion. A bridge may consume
ExprHash for a node with checked fvb=0 to provide its open digest. Such reuse
still requires the public-slot checks below throughout the closed subtree.
Never bridge an open digest back to the closed buses.

**Binding and scope.** For every constant or projection owner reached through
either operand, including a local's type, bind the slot and address to an
authenticated public declaration. On import require a declaration import for
that slot at rank zero. Interpret the address closure in 5.2, including whole
blocks of reached members, reached quotient packages, and the pinned primitive
interfaces actually used by rules even when absent from a result. Extensions
preserve the typing and computation rules of this closure. On export permit such an import or a completed public
admission of the slot, whether or not selected for export, at a rank strictly below the exported judgment's
provider rank. The cutter may raise a provider rank consistently with its
consumers or move the piece after the declaration. This ordering also applies
when the deriving rule inspects only constant syntax. An address supplied without an import or completed admission, block-relative
self references and private nested copies cannot supply this binding. To keep the
first circuit's scope check simple, K forbids any judgment boundary in a batch
that admits an inductive block, including direct and nested blocks. Enforce the
exclusion on constrained batch data shared by all relevant providers, including
seals, independently of planner flags. Section 9.4 quotient admission uses
fixed public package members and point admissions, with no staged private
types. The block exclusion does not apply to it. A batch may use imported inductives.
No rule concluding a judgment can treat an imported conditional result as proof
of its antecedent. Premise typing and support obligations are those in 8.7 and 5.1.

**Equivalence and its limits.** In the soundness direction, substitute the
derivations along a finite chain from E. The resulting unbounded catalog
derivation admits the same declaration with the same address, info and axiom
set. The type, value, chosen declaration interfaces and attributed axiom sets
in the admitting piece are unchanged by substitution. The junction in
§8.14.3 is on equal typed openings; the unbounded derivation may retain
distinct local witnesses for one address. Literal reassembly of arbitrary
stores into an executable single-store certificate requires compatible
interfaces or a further representation argument. Native glue tests exercise
reassembly on the specified cuts of one recorded derivation. The coordinator
accepted this scope for G1. Section 14 question 24 records the remaining
representation question for independently produced pieces.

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
or AIR logic. K and the recursive pins must be regenerated and their fit checked.
Under the one-K-key policy of decision 82, existing S2/S3 proofs cannot be
children in a G2 tree; declaration addresses remain reusable.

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
Index exact ranked providers and structural dependencies. Choose cuts only at
the five allowed facts. Traverse from the admission and each selected fact
to include every premise down to another cut. Copy shared dependencies or
coalesce pieces. Schedule producers before consumers in the resulting DAG,
renumber stores with their downward closures, share structurally equal expression rows where compatible with the original binder witnesses to avoid extra optional premises, preserve each local’s level,
carried-type structure and the within-piece id sharing used by Abs, and
recompute ranks, slot bindings, boundary hashes and import order. A piece is
an ordinary replayable certificate. Its exported judgments must have local
positive-rank providers. This export policy gives the cutter a local provider
to identify; an identity implication would itself be sound. The admitting piece retains the whole declaration,
all axiom attributes and every admission premise (local or imported).
Account for duplicated store nodes, complete boundary witnesses, hashing on
both sides, padded AIR cells and measured memory reserve as well as row count.
Replay and recost each packed piece, split or repack on excess, and report an
indivisible unit if no feasible cut is found. A failed greedy search is not
a lower bound. Other units may proceed only when their dependencies are ready.
A huge single substitution, a huge term that must be resident, recorder
deadlines, indivisible inductive admissions, missing rules and fixed field or
path widths remain limits.

**Publication.** Keep temporary judgment leaves reachable while any later
piece imports them. After the last use and declaration admission, use Rearrange
to select the retained public declaration leaves or judgment-free subtrees, authenticate each
to the old root and compose the resulting proof. Omitted items impose no new
claim. A proof of the pruned root still traces every retained challenge back
through the original admissions, including their judgment imports. Keep the
ordered mixed occurrences and their typed openings in the intermediate plan.
At the section 7.8 plan boundary, each occurrence is a discriminated union:
Declaration retains its existing entry record; Judgment records kind, left and
right digests, kl, kr, the computed triple and a reference to the piece
certificate and boundary index that opens those operands. Imports additionally
carry before-tree paths. Bind the tagged records back to their certificate
occurrences and recompute each mixed batch root in order. Prefer contiguous
declaration-only subtrees when placing exports. A mixed batch remains legal;
expand it to its retained subtrees or leaves at pruning. A strict manifest
may use a whole-batch token only if its expansion is declaration-only. Track
retained-item count, path lengths and padded join cells before selecting the
prune. If the rearrangement exceeds budget, prune smaller subtrees with
composable local proofs or prune earlier in stages, checking the actual
input paths and fit at every step. Report a planning failure if no layout fits.
Publish the retained declaration layout in the manifest. For strict Init
verify E as before root and reconstruct the *whole* after root from a complete
declaration-only layout, checking a declaration-tagged interface opening
under 6.3 at each leaf and binding it to its CORE. Reject a judgment, an opaque
unexpanded subtree, an unknown kind, or a relabeled digest in this check. A
single theorem path proves membership only. For a recomputed before root the
native policy likewise accepts only explicitly interpreted declaration triples,
with the whole assumption tree checked as in 7.6. A judgment encountered in
either publication check is an error. Intermediate proof verification can
authenticate mixed roots and compose them without accepting judgment assumptions
from the publisher. Legacy declaration-only manifests can obtain the required
typed openings from the verifier's declaration inputs.

**Negative tests.** Remove a judgment occurrence or its before-root path,
open it against the after root, or let two pieces assume each other's result
from E. Export an absent fact, swap its kind, operands or LvlLeq offsets,
or re-export a rank-zero provider as a locally derived fact. Mutate a carried
type (including a type reached through another local), or use two different
levels for occurrences of one exported variable. Conversely, duplicate ids
for structurally identical variables and duplicate type rows must pass. Require
rejection of an open term at each closed digest use: declaration import type
and value binding, export binding, BlockHash, a REC_RULE right-hand side,
and nested recipe hashes (abstracted, matched and TemplateAbsent).
For a single-constructor Prop family with a non-Prop field visible as an
index, mutate that index to a duplicate id for the field. The exact-id Inst
output or the minor's ClosePi obligation must fail. With the original field id
the seal must succeed with large=1. Also accept distinct same-level locals
with different types, repeated uses of a single variable and fresh local ids
on the other side of a boundary. Substitute a
judgment opening for a declaration core and conversely, including in a
mixed export tree. These are tests of the checked preimages and domain
separation under the binding assumption. No hash collision need be found.
Try a private or provisional block type (also through a projection owner
or carried type), a block admission importing a judgment about its own type,
an unauthenticated constant slot, a missing proof value, and a false empty
axiom bound on a theorem whose proof mentions an axiom. Rebuild outer hashes
after mutations to exercise the inner checks. Test a changed occurrence count,
a loose bound index, a nonzero expression-fact offset, a level or carried
type in an EXPR_FVAR header/payload that disagrees with its store row,
a leftover or mislabeled judgment in the published layout and an assumed
judgment in a recomputed base. Distinguish replay/AIR failures from a valid
conditional K proof whose import has no Link opening.

#### 8.14.1 Conditional projection and the resolution of the validity question

The former pointwise semantic predicate did not imply the batch statement
for an arbitrary before root. Let u be a universe parameter and take the
closed expression F(u) = Nonempty.{1} (Sort u). Nonempty.{1} expects a
type in Sort 1. Its argument has type Sort (u+1), so F(u) is well-typed
only at assignments making u zero. At those assignments F(u) has type
Sort 0. Thus Infer(F(u), Sort u) satisfies the former predicate, including its support and
environment conditions. Only genuine imported declarations are needed.

Take x = fvar(0,F(u)). Check-fvar supplies Check(x,F(u)). In the catalog's
proj-result-data, the imported Infer supplies Sort u directly. A parameter's
normalizes-to-zero flag is false. The constructor cursor consumes the one
parameter and selects the first field, of type Sort u. Check-proj can
therefore conclude Check(proj(Nonempty,0,x), Sort u). At u = 0 the context
x : Nonempty Prop is well-formed. This projection would extract a proposition
from a proof. Its field type Prop has type Type, so the kernel rejects it.
The native checker compares the level's zero flag in projection_sort.
The same distinction between “not identically zero” and “positive under
this assignment” must be accounted for wherever a rule selects that branch.

Decision 95 resolves the finding by defining judgment validity as derivability.
The conditional piece may use the assumption. No derivation from the genuine
Nonempty interface supplies this Infer: infer-app returns Prop, and infer-check
would require the impossible universal comparison u+1 ≤ 1. Consequently no
chain from the empty root can discharge that leaf. The eta-data branch uses
the same negative zero test and has the same resolution. Neither consuming
rule distinguishes how its premise was supplied.

At 0cc5606 the hash encoding, mixed certificate transport, native boundary
replay and circuit intake refusal were implemented. The three native crate
suites passed 65 tests. Both vector runners passed, including all 81 original
cases and five new judgment cases (164 expected fields total). Lean v4.36.0
reported `(kernel) invalid projection` on the concrete u = 0 case. The catalog
derivation above was checked by inspection. The split fixtures, mutation gate,
corpus and release workspace regressions were unfinished at the stop. Sections 8.14.4 and 8.14.5 record the subsequent work.

#### 8.14.2 An unsplit reduction under universe specialization

The table in rules §4 includes directed head reachability in the meaning of
Red. That clause fails under the numeric assignments of §5.1 even for an
ordinary derivation with only declaration imports. Let x : PUnit.{u} and set

```lean
def G1UnitWitness (x : PUnit.{u}) : PUnit.rec (motive := fun _ => Type) Nat x := (0 : Nat)
```

Lean v4.36.0 accepted this definition. The exporter and native recorder
produced one legacy certificate with 144 rule rows and seven declaration
imports. Native replay accepted its sole export. Write e for the recursor
application in the displayed type. With u symbolic, Infer on PUnit.{u}
returns Sort u. Its level has zero flag false. EtaData holds, the field list
is empty, and EtaMajor relates x to PUnit.unit.{u}. The recursor's ordinary
rule for that constructor selects its minor Nat. In the emitted certificate
(zero-based row indices), eta-data is row 105 at rank 2, eta-major is row
108 at rank 3, red-iota-eta is row 121 at rank 4 and red-trans is row 129
at rank 5, concluding Red(e, Nat). Every premise is local or comes from
the genuine PUnit and other declaration interfaces.

Specialize to u = 0, retaining an arbitrary local x : PUnit.{0}. The pinned
kernel type-checked e at both levels. Its Kernel.whnf returned Nat at the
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

**Derivability (R1, decision 95).** The following elaboration is drafting. Define validity relative to the tree's pinned catalog, one key per
tree (row 82). In the common environment there must exist a finite
well-founded derivation of the opened judgment. Its basis consists of valid
declaration interfaces supporting its constant facts, including the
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
premises. The G1 disjoint-store experiment in §8.14.4 checks one such case.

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
does not establish that stronger representation theorem. The G3 cutter
starts from a single recorded derivation and has its original slot witnesses.

**Alternative R2.** Keeping the numeric validity predicate requires justification of a
data branch at every assignment at which it is used. Requiring a universally
positive level is a conservative option. The counts below are occurrences
in the 541 saved Init shard certificates in target/step9/shard-certs,
decoded without replay. This sample is separate from G1's corpus regression.

| Rule or use | R2 audit and observed use |
|---|---|
| proj-result-data | A negative zero flag on conditional Infer/Red selects the data path. Require uniform evidence. All 63 occurrences (25 certificates) had a universally positive level. |
| proj-cursor-field | The selected data mode bypasses the proof-mode dependency check. Bind it to an eligible result mode. The sample had 41 cursor-field rows. |
| eta-data | The same negative test authorizes an eta expansion. All 20 occurrences (10 certificates) had universally positive levels. |
| eta-major and red-iota-eta | Both consume that authorization transitively. The sample had 20 rows of each. Section 8.14.2 gives a valid symbolic use excluded by a uniformly positive gate. |
| proj-result-proof, proj-cursor-proof, defeq-irrel, adm-thm | Positive zero evidence is valid at every assignment. Observed respectively 9, 0, 77 and 372 rows. |
| defeq-struct, defeq-unit, red-iota-k | Use typed equality and genuine structure, constructor and recursor interfaces. They impose no independent negative sort test. Observed 92, 0 and 0 rows. |
| infer-app, defeq-eta, red-iota, red-proj | Inversion, typed conversion and authenticated constructor shapes justify conditional premises for typed subjects. Observed 1,194, 4, 889 and 2,111 rows. |
| FamilyFields, large and K flags | Block admission establishes these locally. The exclusion prevents judgment imports reaching provisional block checks. Six adm-family rows occurred. |

The owner chose R1. A numeric R2 would also need a route from pointwise
typing to a declaration judgment at a symbolic parameter count. The sample
does not establish the coverage cost of R2 across all of Init.

The pair review proposes **R3**, generic semantic validity. Interpret each
conditional judgment in well-formed telescopes at a fixed symbolic parameter
count. A consumer must preserve that positional interpretation. Substitution
of levels into an arbitrary conditional assumption can make its formerly
ill-formed context well formed. Under R3 the Nonempty data-projection and
eta examples both have an empty set of eligible generic contexts. R3 would
compose by semantic implication, using the data-owner lemma in rules §6.2,
without requiring a syntactic gluing theorem. R1 would additionally exclude
nonderivable assumptions. Its junction must preserve Contains, loop equality,
type inequality and block Member tests in their own local witnesses; arbitrary
quotienting of store ids could change their answers. Neither proposal licenses
instantiation of a judgment boundary, and numeric level comparison retains
its universal quantifier under both. The pair recommends R3, the independent
verifier recommends R1. Both require the generic catalog metatheory. Decision 95 selects R1.

#### 8.14.4 G1 native implementation and regression measurements

The hash library implements the four headers. Both vector runners retain all
81 original cases and check five new cases. The Python comparison covers
164 expected fields with zero mismatches. Extended JSON and binary certificates
carry ordered discriminated imports and exports. Legacy decoding retains its
five-field layout. Replay recomputes opened judgment cores, binds operands and
their transitive declaration slots, looks up exact positive-rank export
providers and, at G1, checked structural support on Check, Infer and Red exports.
Decision 98 removed the latter check from replay and K.
CheckedBatch exposes the typed openings at their sequence indices. The G1 circuit accepted extended declaration-only transport and refused judgment
occurrences. Section 8.14.5 records the subsequent kernel implementation.

The small split-and-glue helper checks complete final cores and reconstructs
the local premise from the producing certificate. Its fixtures exercise all five
kinds, a polymorphic definition, a theorem statement and an axiom used in a
proof region. The conditional Nonempty fixture and its honest proof-mode
control replay the cases in §8.14.1. Native replay refuses the data field in
proof mode. The historical Lean experiment separately checked its refusal at
u=0. Seventeen native source mutations each failed their selected test.
[Check and test table](docs/reports/reviews/g1-dispositions.md).

In a separate native experiment, the throughDelta producer and consumer
had disjoint expression, level, array, slot and axiom-set ids. The join
matched imported cores, mapped structural keys, raised consumer ranks and
replayed red-delta from producer slot 704 using consumer slot 1. The local
premise edge was rank 7 to 9 and the admission rank was 11. The producer's
singleton core matched the independent Python encoding. Both ordinary and
glued declaration roots were
262c0ea44cf5218040a747e7478323812be23173321002761967d3b3022d8938.

For the corpus regression, the pre-G1 v3 emitter regenerated the 1,022 pinned
Std indices and the 544 passing Init shard-0/100 units. The Std manifest
matches the saved index, name and filename triples. Init emission used the
coverage worker's unit indices; every class, member list and root matches the
existing v3 full-coverage record at the same index. The 544 units comprise
559 declarations. On those identical inputs the pre-G1 and G1 release native
checkers gave byte-identical results. SHA-256 of the complete stdout was
770a502467094642a1985a7c5b0cf0c044678abb564eab788c606605bcabe79b for Std and
d90509b1dc572c0a0a0428d73aa50aa61164cd8ceb6ecf1c90c80ba968d05250 for Init.
The old step-9 files use the preceding hashing epoch. Both v3 binaries gave
identical refusals on all 1,563 retained files. Both accepted all 29 retained
v3 certificates from the selected S1 certificates and the final S2 theorem
corpus, with identical output (SHA-256
86ac17be4982a34d529115222836d38e226887f790776fca890740aa4b45729e).
The current four-key report
reproduced the pinned file byte for byte (SHA-256
ae8946cd4b062761d693f94d964c5d6fed626055833fd966ba501e76b112bf82).

The native package suite passed 94 tests. The judgment_boundary filter
selected 28 tests in refcheck, three in cert, one in hash and one in circuit.
The isolated release workspace suite at the final code revision 5c6070a ran
once in 2,324.06 seconds: 472 passed, zero failed and one ignored. The
ignored measure_link test requires an emitted Init certificate and its K
proof. The run used the §10.20 settings with a 40-minute time limit.
[Commands and output tails](docs/reports/reviews/g1-dispositions.md#acceptance-results).

#### 8.14.5 G2 kernel implementation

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
AIRs consume their original local tuples. Every judgment opening looks up
mode one from the single valid row of the required exports AIR. Every
admitted inductive, constructor or recursor slot and both staged seal AIRs
require mode zero. This covers orphan seals, helpers requiring completion,
direct blocks and private nested copies. The slot condition applies only to
admitted members. Quotient point admissions retain their existing checks.

An OpenExprHash record contains the node id, a slot-rank bound and eight digest limbs. Each child bound is at most the
parent bound, including the carried type child of a free variable. A constant
or projection additionally reads its authenticated slot rank and address.
An import demands a root bound of zero. An export at rank q demands a bound
at most q−1. All bounds are 28-bit naturals. The witness chooses the maximum
reached rank and shares a node across occurrences with different thresholds.
An admitted public slot need not be selected for export in the producing
piece. The consuming piece needs the matching declaration available for import.
Only BVAR, SORT, NAT and STR leaves consume a closed expression digest, with
a checked zero free-variable bound. Open traversal continues through every
compound node, even a closed one. No closed derivation consumes an open
record. Level and level-array digest relations retain their existing schemas.

For derivations from valid declarations, result support inclusion follows from
the catalog induction in rules §4. An arbitrary conditional piece can assume
an underivable Check and use infer-check to export its corresponding Infer.
Link must discharge the Check before a composition from E can use the result.
Decision 98 removed the redundant check and the witness's internal fvar-key
sets. Each declaration still walks the axiom attributes of
its complete stored terms. The C1 condition in the native review concerns
publication scheduling, which is separate from completion of a slot.

The parity tests replay the same certificate fixtures through both checkers.
Independent sparse-store pieces also glue by matching imported triples and
translating rule fields. The local provider of a recorded open red-app cuts
at the defeq-red consumer. Negative certificate tests exercise conditional
projection, carried types and slot scope. Trace mutations rebuild hash
and range tables and provider counts after changing openings. An inventory fingerprint detects changes to registered equations and interactions
in the affected tables, including the two seal groups. Behavioral mutation checks
use concrete invalid traces. After decision 98, concrete rejected matrices
give a nonzero residual at every one of the 733 nonconstant equations and
all 992 interaction slots across the 27 affected AIRs. The remaining equation
is a literal zero in the imports VK. A residual demonstrates the particular
witness fails at that index. Separate one-line source deletions test whether
a weaker circuit accepts the witness. The annotated test table
and the scope of each check are in the [G2 dispositions](docs/reports/reviews/g2-dispositions.md).

The positive control for declaration occurrences admits the same PhaseA baseP
axiom in two different slots and exports each once. Both core values agree in
all three fields. A second occurrence of the same slot fails the occurrence
bus. The distinction matters when interpreting decision 54.

## 9. The rule DSL

Rules are written once, as inference rules, in a small Rust DSL. A rule declares its conclusion,
its premises with their buses, its side conditions as polynomial constraints, and how its witness
columns are computed from a rule instance. A **rule instance** is one application of a rule: the
rule's name plus the values of its variables (identifiers, ranks, small fields). It becomes one row
of that rule's AIR.

The DSL's syntax is not designed. Roadmap phase D derives it from the hand-written rule AIRs of the naive kernel circuit (roadmap A4; user decision of 2026-11-17 to build naive solutions first).
Until the DSL exists, the rule catalog is a paper document and the reference checker is written by
hand against it. Once the DSL exists it is the source of truth and generates both.

From the catalog the DSL generates:

1. **AIRs.** Rules are grouped; a group shares columns and interaction slots behind a rule
   selector, so that the number of interactions per row is the maximum over the group's rules
   rather than the sum. Allocation of columns and slots is done by the compiler under the degree-3
   limit. The hand-written circuit already groups the cold-path rules behind selectors, without
   sharing interaction slots (section 8.13).
2. **Trace generation** from certificates.
3. **A reference checker**: a plain Rust program that replays a certificate against the same rules.
   It is the executable specification, the fast debugging tool, and the oracle for differential
   testing of the AIRs.
4. **A rule catalog document** in inference-rule notation, for review and audit.
5. **Lean output** through stark-backend's constraint extraction, for later formal verification
   that each AIR implements its rule.

The DSL also enforces the conventions of sections 8.1 to 8.3 mechanically: boolean lookup counts,
zero multiplicity on invalid rows, a rank comparison for every judgment premise, and an admission
rank comparison wherever a constant fact is used. Hand-written AIRs are limited to the stores,
hashing, arithmetic, and the aggregation layer.

## 10. Recursion and aggregation

**Read section 10.9 first.** The accumulator was replaced on 2026-11-19 (section 7). Sections
10.5 to 10.8 specify and measure the link and join of the earlier draft (subject, context,
strata, weakening; Appendix F) and are kept as a record. Section 10.9 states what the link
and join must check now and what carries over. Unaffected: the key layering and propagation
of sections 10.1 to 10.3, the fit and cost measurements of sections 10.4, 10.6 and 10.8, and
the recursive-key fixed point. Where sections 10.1 to 10.4 speak of the subject S and the
context C, the two public roots are now `before` and `after` (section 7.2), and the closing
condition "S=C=R" is now "`before` is the empty tree and `after` is R".

Three circuits, all on BabyBear with Poseidon2.

| Layer | Verifies | Own logic | Public values |
|---|---|---|---|
| Kernel K | nothing | section 8 | `imports`, `exports` |
| Link | one K proof, with `VerifierSubCircuit` for K's verifying key | rebuilds the import list and export tree from witness cores and checks them against K's public values; opens every import leaf to `before`; hangs the export leaves at an anchor to obtain `after` (section 10.9) | `before`, `after`, verifying-key commitments |
| Join | one or two proofs under one child key (link, join-over-links or recursive join) | Replace: a path takes the right child's `before` to the left child's `after`, and the same path takes its `after` to the output. Or Rearrange: the output is rebuilt from subtrees of the child's `after`. Each actual cache and pre-hash follows the section 10.7 key profile. | `before`, `after`, verifying-key commitments, layer flag, recursion depth |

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
directly above link proofs (join-for-link) and one for all higher joins (recursive join), as in
OpenVM. The stack spike confirmed the two-key construction (section 10.3).
Section 10.7 specifies the production layout.

Known constraints:

- Join-over-links verifies the 46-AIR link. Recursive join verifies either join kind using
  one child frame and one cached DAG per node. Both join keys therefore have the same
  45-AIR frame, including cached-trace and public-value layouts. Key generation must
  reproduce the recursive VK, including its pre-hash, when rebuilt over itself (section 10.7).
  A required AIR exposes the layer flag (section 12, item 3).
- A child may have at most 256 AIRs. K has 224 at G2, including the grouped cold-path rules and judgment boundary AIRs (sections 8.13 and 10.21).
- The recursion circuit enforces one bound on its child: the sum over AIRs of interactions per row
  times max(height, 2^l_skip) is below `max_interaction_count`. At construction it panics on any
  child key with a height constraint this bound does not imply. Every per-bus constraint of K is
  implied as long as no interaction has a `count_weight` above 1, which section 8.2 guarantees.
- The SDK's leaf and internal presets assume at most 50 AIRs. `VerifierSubCircuit<2>` has 39
  (measured), and the spike's aggregation circuit has 42, which leaves 8 for vlean's own link and
  join logic, unless vlean derives its own parameters with the backend's soundness calculator.

Reuse from OpenVM:

- `VerifierSubCircuit` verifies the child proofs. It delivers the child's public values on its
  `PublicValuesBus`, which our aggregation AIRs receive. This is the same hook `VmPvsAir` uses.
- The Poseidon2 AIR of the recursion circuit serves the link and join logic through its
  `Poseidon2CompressBus`; our AIRs pass their compression inputs to the sub-circuit's trace
  generator as external data. The Merkle sub-AIRs of `openvm-continuations` do not fit vlean's tree
  (section 10.3, item 8).
- `VerifierPvsAir` can be reused unchanged for the spike, but not for vlean (section 10.3, item 4).
- Layer parameters start from the SDK's leaf and internal presets.

The final proof is a join proof with S=C=expected R. The native verifier uses the
locally generated join VK selected by flag and depth. This authenticates the root pre-hash.
It checks the actual root cache, and compares all propagated and unset pairs as in section 10.7. No root layer
or SNARK wrapper is planned for now.

### 10.3 Stack spike results (roadmap step 1)

The spike is the crate `crates/vlean-spike`; its tests are the evidence for each item. Parameters:
small test parameters for the functional tests (`tests/kernel.rs`, `tests/negative.rs`,
`tests/tree.rs`, `tests/recursion_keys.rs`); the production presets for the measurements
(`src/bin/measure.rs`): K with `app_params_with_100_bits_security(24)`, link with the leaf
preset, joins with the internal preset.

**What was built.** A toy K with 9 AIRs: a range table; the recursion circuit's Poseidon2 AIR
(degree 3, one S-box register) as K's hash table; a required import AIR with a chained hash that
exposes `imports`; a required export AIR that exposes `exports`; two expression store AIRs
(nullary and binary) providing on one store bus with `id = seq * 2 + tag`; the structural function
`Inst` for one variable with its `lbr` shortcut; and one ranked judgment `Red` provided by two rule
AIRs (`red-beta` alone, and a group of `red-trans`, `red-head`, `red-delta` behind a selector with
shared interaction slots). Rule AIRs are optional. Provider multiplicities are filled by
evaluating each AIR's symbolic interactions from the verifying key (`src/interactions.rs`), so the
trace generator never restates an interaction formula. One aggregation circuit serves the link
layer and both join layers. The toy link logic passes K's digests through: S = H(S_0, S_1 or
EMPTY), C = the children's common context, with K's `exports` as a link child's S and K's
`imports` as its C. The tree test proves four kernel batches, links each, joins them pairwise,
joins the two results with the recursive join key, then joins that proof with itself twice more
(recursion depths 1, 2, and 3), and verifies all three roots natively against the expected key
commitments.

**Answers.**

1. **Several providers on one bus work** (open question 15, now closed). Two store AIRs on the
   expression bus and two rule AIRs on the `Red` bus prove and verify natively and through the
   recursive verifier, with no special handling. Negative tests: a circular pair of `red-trans`
   facts, a lookup of a fact nobody provides (directly and as a rule premise), a non-zero
   multiplicity on an invalid row, a duplicated store identifier, and an import row left out of the
   chain (as a valid row that is not absorbed, and as a row marked invalid that still provides).
   All five fail under `engine.debug`. A broken variant of the rule AIR without the rank check
   accepts the circular pair and proves the false fact, which shows the test exercises the rank
   check. A review of the spike found that the first version checked only the rank gaps of
   `RedStepAir`, not its own rank, which lets a cycle of about 2 million rows wrap around the field
   (section 8.3). The fix adds the width check, and `rank_above_range_width` tests it with a
   control circuit that omits it. The full wrap-around cycle is too large to run as a test. The
   measurements in item 7 were taken before the fix, which adds one interaction to one K AIR.
   With real proofs, the four bus imbalances never reach the verifier: the prover refuses with
   `LogupZerocheck(NonZeroRootSum)` in release builds too. The protocol does not transmit the root
   numerator of the fractional sum; the verifier assumes it is zero, so a proof of an imbalanced
   trace needs a modified prover and is then rejected by GKR soundness. That case was not tested
   with a modified prover. The constraint violations (an invalid row that provides, an invalid
   import row) do yield proofs, and the verifier rejects them (`BatchConstraintError::
   InconsistentClaims`).
2. **The import chain.** `acc = compress(prev, core)` on a valid row, `acc = prev` on an invalid
   row, `prev = 0` on the first row, `next.prev = acc`, and the last `acc` is the public value.
   Every valid row is absorbed in row order, so valid rows need not come first.
3. **Keys and layout** (open question 13, now closed). The circuits are K, link, join-for-link,
   and recursive join. Their keys are all distinct, and the recursive join key is a fixed point:
   building the recursive join over its own key gives the same pre-hash. That is two join keys,
   four expected key commitments. Link and join share one AIR list:

   | AIR index | AIR | public values |
   |---|---|---|
   | 0 | `VerifierPvsAir` from `openvm-continuations`, deferrals disabled | `VerifierBasePvs`, 66 elements: layer flag, K commitment, link commitment, join-for-link commitment, recursion depth, recursive-join commitment (each commitment is a cached-trace commitment and a key pre-hash, 16 elements) |
   | 1 | `VleanPvsAir` | S (8), C (8) |
   | 2 | `UnsetPvsAir` with no public values | none; a placeholder |
   | 3 to 41 | `VerifierSubCircuit<2>` | none |

   `VerifierPvsAir` hardcodes its own index 0 and the index 3 of the child's constraint-evaluation
   AIR, so exactly three AIRs precede the sub-circuit. The layer is read from `has_verifier_pvs`,
   which `VerifierPvsAir` provides on a consistency bus; `VleanPvsAir` uses it to select which
   child AIR and public-value indices to read, as `VmPvsAir` does, so its constraints are the same
   in every layer. With `continuations_enabled`, the sub-circuit sends every public value of every
   child AIR on `PublicValuesBus` a second time, and the aggregation AIRs must receive each exactly
   once. The real link layer must therefore consume both of K's public digests.
4. **Constraints on the shape of the tree.** All children of one node are verified against one
   child key (one cached constraint-DAG trace per node), so a node cannot mix a link proof and a
   join proof, or a join-for-link proof and a recursive-join proof. In addition `VerifierPvsAir`
   requires all children of a node to carry the same recursion depth. Trees are therefore
   balanced: a shallower subtree must be lifted with unary joins, one recursion node per level.
   This contradicts "building on Mathlib costs one recursion node" (section 7.5) whenever the
   Mathlib proof and the new development have different depths. The equal-depth rule is OpenVM's
   choice, not a backend limit: a vlean variant of `VerifierPvsAir` can set the depth to one plus
   the larger child depth and compare the recursive-join commitment only on children that have it
   set. Mixing kinds of child in one node stays impossible. This is recorded as open question 16
   and decision 28.
5. **`VerifierSubCircuit::new` accepts K's key**, padded to 56 AIRs as well. The exact criterion
   (`tests/recursion_keys.rs`): every per-bus height constraint is implied by the
   interaction-count bound if, for every AIR and bus, the sum of `count_weight` over the AIR's
   interactions on that bus is at most the AIR's total number of interactions, and
   `max_interaction_count <= p`. One interaction of weight 2 alone in its AIR is refused. "Every
   `count_weight` is 0 or 1" is sufficient and is what vlean keeps; nothing in K breaks it. The
   sub-circuit also requires at most 256 child AIRs.
6. **Budget of the aggregation layers.** Measured from the keys and proofs:

   | Layer | AIRs | columns | max interactions per AIR | max constraints per AIR | max log height | proof size |
   |---|---|---|---|---|---|---|
   | link (child K) | 42 | 1,638 to 1,648 | 78 (`ProofShapeAir`) | 282 | 17 | 416 KiB |
   | join-for-link (2 link children) | 42 | 1,642 | 78 | 282 | 19 (`FinalPolyQueryEvalAir`) | 522 KiB |
   | recursive join (2 children) | 42 | 1,642 | 78 | 282 | 15 | 286 KiB |

   `VerifierPvsAir` has 70 interactions per row. All of this fits the leaf and internal presets
   (at most 50 AIRs, 2,000 columns, 100 interactions and 1,000 constraints per AIR, heights 2^21
   and 2^19), with 8 AIRs and about 350 columns of headroom for the real link and join logic. The
   join-for-link layer is exactly at the internal preset's height limit with two children, because
   it verifies leaf-preset proofs. Its arity cannot grow under that preset; a wider join-for-link
   node needs its own parameters from the soundness calculator. The recursive join has room (2^15).
   Columns grow by under 1% from a 9-AIR to a 100-AIR child.
7. **Cost of one recursion node** (open question 5, partly closed). CPU engine, 16 cores, minimum of
   three runs. The machine was shared with unrelated jobs (load average 40 to 60), so the times are
   upper bounds; memory is the peak resident set size during the proving call.

   | Node | K with 9 AIRs | K with 56 AIRs | K with 100 AIRs |
   |---|---|---|---|
   | link, one kernel child | 9.6 s, 1.4 GB | 12.8 s, 1.4 GB | 18.1 s, 1.3 GB |
   | join-for-link, two link children | 21.9 s, 4.1 GB | 25.5 s, 4.0 GB | 28.7 s, 4.1 GB |
   | recursive join, two join-for-link children | 14.7 s, 2.6 GB | 16.2 s, 2.6 GB | 21.2 s, 2.6 GB |

   The child's AIR count matters little. The link node's memory does not change, and its time
   rises from 9.6 to 18.1 s between 9 and 100 child AIRs. But the recursive join, whose input does
   not depend on K at all, varied just as much (14.7 to 21.2 s), so most of that rise is noise from
   the shared machine. Repeat on an idle machine before relying on the times. Proving the toy
   K itself took 20 to 40 s at stacked height 2^24, dominated by the fixed stacked height rather
   than the toy's tiny traces, so it says nothing about real batches. Not measured: the GPU
   engine, and nodes of arity above two.
8. **OpenVM's Merkle sub-AIRs** (input to step 2). They are usable outside the VM: they depend only
   on the recursion circuit's `Poseidon2CompressBus` (and on `openvm-circuit` for one constant).
   They compute a node as `compress(left, right)`, the first 8 elements of the Poseidon2
   permutation of `left || right` (`poseidon2_compress_with_capacity`), with no domain separation;
   the tagged variant computes `compress(compress(tag, left), right)`, two permutations per node,
   with `tag = [1, 0, ..]` for nodes above leaves and `[2, 0, ..]` above that. They do not fit
   vlean: `MerklePathSubAir` checks one path per AIR, of fixed length and fixed leaf position, and
   `MerkleTreeSubAir` builds one complete tree from consecutive rows. The link layer needs many
   paths per AIR, of variable length, in a positionless tree of arbitrary shape, so vlean writes its
   own path AIR on the same Poseidon2 bus.
9. **Toy parameters.** Every range check in the toy uses one 10-bit table: store sequence numbers,
   sequence gaps, identifier gaps, de Bruijn indices, ranks, and rank gaps. Toy bus messages:
   expression `(id, kind, f1, f2, lbr)`; `Inst` `(e, x, k, e')`; `Red` `(e, e', rank)`; constant
   `(slot, value, admission_rank)`; range `(value)`; Poseidon2 compression `(input[16],
   output[8])`. Real widths and layouts are still decided later (Appendix E).

Not covered by the spike, although Appendix E listed it as "exercised in step 1": array storage for
`Spine` and indexed lookup. The roadmap's build list for step 1 does not include it; it stays with
step 4.

### 10.4 Recursive verification of real Init proofs

Measured at `600a83a` before the removal of the placeholder boundary AIR. K registered
199 AIRs. Commit `0f8bd00` added `group-natural-comparison` after the nested seal brought K to 198 AIRs. Removing the placeholder subsequently returned K to 198 (section 8.13).
Both batches were individual theorems from shard 0/100 of the pinned Init export.
Among its 515 replayed batches, unit 36400 (`instLinearOrderPackageUSize._proof_7`)
had the median rule count of 1,077 and unit 25900 (`List.findFinIdx?_eq_none_iff`)
had the maximum of 32,083. Of the 586 units, 64 hit the 32,768-live-row cap,
four reached the load-dependent 12-second deadline and three used uncovered rules.
These quantiles describe the successful units at those caps. The latter had 92 active AIRs against 77 for the median.

The CPU prover used app(24) for K, the SDK leaf preset for the unary pass-through,
and the internal preset for two copies of the larger batch's pass-through proof.
Each aggregation stage consumed every child public limb. The spike carries the import
digest and compresses the export digest with EMPTY. Its leaf circuit required the
eight placeholder limbs in the historical key to equal zero. Each proof verified
natively. Each stage ran once with eight Rayon threads in a fresh 22 GiB cgroup on
the shared 16-vCPU machine. Peak includes key generation, trace construction and
serialization, including reference replay for K. Setup runs from stage entry through input
decoding, key and trace construction, and shape accounting. For aggregation this includes
committing the child's key. Proving and verification times cover the engine calls.

| Stage and unit | Active / registered AIRs | Key columns | Max height | Padded cells | Setup s | Prove s | Verify ms | Peak GiB | Proof bytes |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| kernel-36400 | 77 / 199 | 24,605 | 65,536 | 864,610 | 0.25 | 34.53 | 59.3 | 1.68 | 501,129 |
| link-36400 | 42 / 42 | 1,654 | 131,072 | 24,919,673 | 4.03 | 20.97 | 48.3 | 2.02 | 451,374 |
| kernel-25900 | 92 / 199 | 24,605 | 65,536 | 7,005,482 | 1.00 | 35.64 | 64.2 | 1.85 | 513,241 |
| link-25900 | 42 / 42 | 1,654 | 131,072 | 25,288,969 | 4.10 | 19.70 | 47.0 | 2.03 | 451,374 |
| join-25900 | 42 / 42 | 1,642 | 524,288 | 41,300,448 | 2.26 | 29.07 | 44.4 | 3.19 | 534,398 |

Cells sum height times total width (common, cached and preprocessed columns).
Absent AIRs contribute zero. The raw [per-AIR heights, widths and load averages](docs/reports/recursion-fit-init.json)
include every registered AIR in key order. One-minute load before proving ranged from 8.52 to 10.59.

The pass-through fits. Each leaf proof used 13 stacked columns across its commitments
(12 common plus one cached), against the leaf budget of 2,048. The circuit used 42 of 50 AIRs, 1,654 of 2,000 columns,
at most 78 interactions and 282 constraints per AIR (limits 100 and 1,000).
The cached child DAG and the final polynomial query AIR each reached 2^17
rows, below the leaf bound of 2^21. Measured pass-through cells increased by 1.5%
across an eightfold increase in K cells. Both K proofs had the same shape, with
maximum height 2^16 from the fixed range table, one stacked column and at most
32,768 live rows. Pass-through cost follows K heights and stacked width. These
two measurements cover neither a full leaf batch nor a K proof near the app(24)
height limit, so the percentage supports no extrapolation to those cases. Compared with section 10.3, the toy link also peaked
at 2^17, used 1,638 to 1,648 columns, and produced a 416 KiB proof. Its 9.6 to 18.1 s timing included trace construction. The toy timings
were minima of three runs on 16 cores under load 40 to 60, with peak process RSS
during proving (reported as 1.3 to 1.4 GB). The real pass-through proof was 441 KiB.

The two-child second level fits with no headroom in stacked height. It used 42 AIRs, 1,642 columns, 80 of 512
stacked columns (79 common plus one cached), and at most 78 interactions and
282 constraints per AIR. Its final polynomial query AIR reached 2^19, the internal
preset's stacked height (l_skip = 2 plus n_stack = 17) and its soundness
assumption. Poseidon2 reached 2^15. The measurements did not record where
the unpadded query height fell between 2^18 and 2^19. Both join proofs were about
522 KiB. Section 10.3 measured 21.9 to 28.7 s and 4.1 GB of proving-call RSS. Neither measurement
includes the planned Merkle paths or export-tree logic. The backend's key-specific
soundness estimates were 100.09 bits for K, 100.01 for the pass-through, and
100.11 for the second level. K exceeds the SDK app preset's generic 100-AIR
assumption. For the post-decision-22 key, the 100.09-bit estimate comes
from `calculate_from_vk` with the actual 198 AIRs, total width and per-AIR
maxima at stacked height 2^24. This calculation uses the measured key inventory.
The proof experiments cover two observed proof shapes.

Reproduction at the measurement commit (run from the checkout, with new output directories):

```sh
cargo build --release -p vlean-coverage -p vlean-spike --all-targets
d=target/fit-reproduction
mkdir -p "$d"
systemd-run --user --scope -q -p Delegate=memory -p MemoryMax=22G \
  target/release/vlean-coverage /root/vlean-ext/exports/init.ndjson "$d/shard" \
  --delegated-memory --shard 0/100 --keep "$d/certs"
run_stage() {
  systemd-run --user --scope -q -p MemoryMax=22G -p MemorySwapMax=0 \
    env RAYON_NUM_THREADS=8 target/release/examples/real_fit "$@"
}
for i in 36400 25900; do
  run_stage kernel "$d/certs/$i.bin" "$d/k-$i"
  run_stage link "$d/k-$i" "$d/link-$i"
done
run_stage join "$d/link-25900" "$d/join-25900"
```

**After decision 22.** At `3f5fd19` the same 32,083-row theorem verified under
the 198-AIR K, followed by a pass-through and a two-child second level.
Their CPU proving times were 36.35 s, 19.22 s and 25.70 s,
with whole-stage peaks of 1.85 GiB, 2.03 GiB and 3.19 GiB.
The pass-through had 25,288,841 cells and exposed the same subject and context layout.
The rerun used the stage commands above with the regenerated certificate.
[Full stage measurements and boundary regressions](docs/reports/primitive-removal.json)

### 10.5 Link specification

Historical v2 hashes and pre-accumulator statement below. S1 replaces the boundary formulas and the singleton witness in sections 10.9 and 10.10.

**Finding that would change the design.** In K, a singleton export is a bare core digest.
If link accepts an arbitrary digest as a core, a witness can take K's entire nonempty internal
root (or its tagged empty root) as one core and export a singleton at any stratum. Both root
comparisons pass without a hash collision. Require one outer `CORE` compression lookup on
**every** link export singleton. Its witness is the payload chain of the core. This change is
local to link and preserves K's two public digests and all importer roots. It also blocks
substitution *inside* a branch. Given its inner digest, inverting the permutation on that
digest and a chosen suffix produces a pseudorandom pair of child digests with the same inner
hash. The inverter chooses the suffix and gets the pair it yields.
Each replacement singleton would still have to supply its CORE opening.

**Specified statement.** One link verifies exactly one K proof. Write its boundary as two ordered
sequences of core occurrences, imports `a[0..u)` and exports `b[0..n)`, committed as below.
There exists one batch stratum `0 ≤ s < 2^24`. For every import occurrence there is a
stratum `0 ≤ t[i] < s` and a tagged Merkle opening of `LEAF(t[i],a[i])` to C. S is the canonical tree on
`LEAF(s,b[j])` in increasing j. Thus for any context tree with root C this batch witnesses
`Cov(S,C)` of section 7.2. A membership opening authenticates the branch using sibling digests.
Link exposes C even for u = 0. The witness need only open the requested branches.
At closure C = S, the subject construction supplies the tree. K can commit unused imports or
repeat an import or export. Exactness here is occurrence-for-occurrence equality with that
proof's boundary, independent of how many times a kernel rule used each imported fact.

**Specified public values** (BabyBear limbs, offsets local to the AIR).

| AIR, offsets | Field | Limbs | Link value |
|---|---|---:|---|
| 0, 0 | `internal_flag` | 1 | 0 (leaf preset, K child) |
| 0, 1–16 | `app_vk_commit` | 8 + 8 | cached constraint-DAG commitment for K, then K VK pre-hash |
| 0, 17–32 | `leaf_vk_commit` | 16 | zero |
| 0, 33–48 | `internal_for_leaf_vk_commit` | 16 | zero |
| 0, 49 | `recursion_depth` | 1 | 0 |
| 0, 50–65 | `internal_recursive_vk_commit` | 16 | zero |
| 1, 0–7 | `subject` (S) | 8 | tagged export-leaf tree |
| 1, 8–15 | `context` (C) | 8 | common root of the import openings, selected by the planner |

**Specified hashes and K binding.** Let P(x,y) be the first eight limbs of the pinned width-16
Poseidon2 permutation on x || y. Write H(k) for the eight-limb header (k,0,…,0), H(k,s) for
(k,s,0,…,0), and Z for eight zeros. Use the exact compression bus of section 10.3.

| Quantity | Formula |
|---|---|
| Core payload chain q and core | q = P(P(address,info),axiom_set_digest), core = P(H(81),q) |
| K import AIR 2, limbs 0–7 | A[0] = Z, A[i+1] = P(A[i],a[i]), imports = A[u] |
| K export AIR 3, limbs 0–7 | empty P(H(86),Z), singleton core, branch P(H(85),P(left,right)) |
| Accumulator | empty P(H(84),Z), leaf P(H(82,s),core), branch P(H(83),P(left,right)) |

Both export trees split a sequence of length n > 1 after the largest power of two strictly
below n. The planner can compute q from the same address, info and axiom-set digest used by
`vlean_import::Import::core`. The reference boundary takes the selected cores in certificate
order and calls `vlean_hash::export_tree`. K certifies its selected sequence, including the
empty sequence. Link uses the same split for both trees at each node. The CORE opening checks
only the outer tag because K already checked the core contents. See the [K boundary](crates/vlean-circuit/src/boundary.rs),
[reference fold](crates/vlean-refcheck/src/boundary.rs) and [tree constructors](crates/vlean-hash/src/lib.rs).

**Hash assumption.** Assume it is hard to produce incompatible typed derivations of the
same committed output using the constructors above. In a forward derivation each compression
half is a prescribed header, an allowed base value (including Z and encoded payload blocks),
or a reachable forward hash output. A Merkle opening may supply a free sibling at each level.
The competing link import must satisfy AIR 42's fold, stratum and membership checks. For an
export CORE opening, link supplies q and must match the tagged result to K's tree. Binding
must hold against a competing opening with precisely those witness freedoms. It includes
finding a nonempty fold from Z back to Z. The stack's Merkle commitments and K's boundary
already depend on structured binding of this truncated permutation. It has no feed-forward
as in the Poseidon2 paper's compression mode. A break of the shared binding assumption
compromises the system's soundness argument beyond link.

Tagged compressions fix the first half of the permutation input to the constructor header.
At a fold, inner node P(l,r) or payload-chain step where this half is a computed digest,
separation from the tagged call relies on the computational difficulty of producing a reachable
hash output equal to a usable header vector. Raw inputs need separate treatment. A path
sibling or a packed payload block can literally equal a header vector. In particular,
`hash_packed` can supply an all-zero first payload block followed by another block, so
object hashing can compute P(Z,x), the same call as a first import step. Sharing an
intermediate result is harmless. The object's final header and the import AIR's fixed
public-value position and complete fold still authenticate their respective derivations.
No constraint treats a digest match alone as permission to switch roles.

For unrestricted inputs, inverting two full output states with equal first halves immediately
gives a collision of P. The structured input/output assumption above is the qualification to
the collision argument in section 5.3 and section 2 of `docs/hashing.md`. A prover may
choose K's import cores subject to K's opening checks and seek a competing fold.
The generic forward collision bound is therefore the birthday scale, roughly 2^124 evaluations
for eight BabyBear limbs. This estimate supplies no lower bound for a concrete search.

The import fold is **untagged**. Giving it an import tag in link would reject honest proofs.
Its type comes from the fixed (proof index, AIR index, limb index) at which it is received.
It never serves directly as an accumulator root or leaf. Even if two public digests happen to
have equal limbs the corresponding constraints must both hold. For lists of equal length,
compare the two final transitions, then their predecessors while their inputs agree. A first
disagreement gives distinct *reachable* input pairs with equal output. If all matched inputs
agree but the lengths differ, the longer sequence has a nonempty prefix returning to Z.
This is the fixed-output case of the structured binding assumption. The K side uses K-opened
cores. The link side must start at Z and open each claimed import at C. B1 keeps the current
K boundary and records both cases for the cryptographic review in section 14, question 20.

#### Key authentication and the two required AIRs

**Specified acceptance.** Generate the expected key pairs from trusted circuit definitions at
the pinned toolchain and presets, including K's toolchain-specific primitive constants
(decision 22). For a child VK V the pair is
`(commit_child_vk(parent_engine,V).commitment, V.pre_hash)`, using the stack's cached trace
commitment and VK serialization/transcript. These are stack commitments, never vlean object hashes.
The native verifier holds these constants and the trusted VK for the proof layer.
Setting the right pair in the trace generator alone enforces nothing.

* **0, VerifierPvsAir.** Keep the 66 public limbs and the five scalar columns
  `proof_idx,is_valid,has_verifier_pvs,recursion_flag,depth_inv` plus 66 child-PV columns
  from the pinned AIR, deferrals disabled. Use its boolean prefix, numbering from zero, depth
  and flag constraints and layer-specific key checks. The three future key pairs are zero
  in an accepted link. The stock parent constrains the unset pairs on a flag-0 child.
  The standalone test checks all three directly. Use the stock AIR for B1. It checks
  the key **pre-hash** by receiving one PreHashBus message per valid proof from ProofShape.
  Its one depth range lookup per valid row and one consistency provision per valid row stay.
  These five scalars and 66 child limbs occupy 71 columns. Its 66 child-key-PV receives
  and one child CachedCommitBus receive have count
  `valid * has_verifier_pvs`, hence zero for K. These are 70 interaction slots.

**B2 precondition 1 (authenticate each link child).** AIR 0 cannot read its own PCS
commitment. For every verified link child at proof index i, the join must receive from its
ProofShape on CachedCommitBus, with count one, that child's actual cached commitment at
(child AIR 3, cached index 0, global cached index 0). Constrain all eight limbs to equal
the cached digest of that same child's `app_vk_commit`. Propagate the authenticated pair
to the root for comparison with the trusted K pin. A substituted same-shape DAG can carry
the expected public pre-hash and still fail this comparison.

Standalone link acceptance is a **test only**. Verify the STARK under the trusted link VK,
check the full PV layout above, compare both app digests with the expected K pair, and require
the proof's actual `trace_vdata[3].cached_commitments[0]` to equal the expected cached digest.
A missing entry rejects. Section 7.3 requires a join for every final proof.

* **1, statement AIR.** In leaf mode
  exactly the first statement row is live. Constrain boolean `v` to one on the first row and
  every transition's next v to zero. It looks up (proof_idx=0, deferral_flag=0,
  has_verifier_pvs=0) on PvsAirConsistencyBus with count v. AIR 0 supplies exactly one copy per valid row.
  Thus only child 0 can be present. ProofShape sends the continuation copy of each child limb
  on `PublicValuesBus`. Its flat message is `(proof_idx, air_idx, pv_idx, value)`.
  For each j = 0,…,7 call the bus's `receive(builder, 0, PublicValuesBusMessage {
  air_idx: 2, pv_idx: j, value: I[j] }, v)` for the import limb and the same receive with
  `air_idx: 3, value: X[j]` for the export limb. Both have count v. Key generation must
  check the two required eight-limb child PVs against `IMPORTS_AIR` and `EXPORTS_AIR` in
  vlean-circuit, zero PVs elsewhere, and zero cached main traces on every K AIR. Otherwise
  ProofShape would emit additional continuation messages with no receiver. This last check is
  about the K proof. The link proof itself carries the cached DAG described above. An omitted,
  repeated or readdressed public limb cannot balance.
* The columns of AIR 1 in link mode are `v,b,n_inv,I[8],X[8],s_bytes[3],n_bytes[3]`.
  Write U(x) = x[0]+256 x[1]+65536 x[2]. On v request all six byte checks, deriving
  s = U(s_bytes) and n = U(n_bytes). Constrain b boolean, b ≤ v by b(1−v)=0,
  n*n_inv=b and (v−b)*n=0 on live rows. Demand one ImportEnd(s,C,I) on v.
  On v−b require X = P(H(86),Z) and S = P(H(84),Z), precomputed constants.
  On b demand one Tree(0,n,s,X,S). S and C here are the AIR's own public limbs.
  This gives 25 columns and 25 interaction slots (1 consistency, 16 PV, 6 byte, 2 private).
  The B1 link row consumes only the authenticated K-child case above. B2 must retain
  the public AIR indices and limb layout. The two join keys share the frame in section 10.7.
  These counts cover B1.
* **2, UnsetPvsAir.** Retain the spike's two columns, proof_idx and is_valid, no PVs.
  num_pvs=0 forces is_valid=0. Its sole consistency lookup has zero count.
* **3–41, verifier sub-circuit.** Use the 39 AIRs of `VerifierSubCircuit<2>` with
  continuations enabled. Reserve indices 42–45 in every aggregation key.

#### Link AIRs and bus balances

**Specified conventions.** All lengths below count occurrences or levels. Every named row-kind
flag is boolean. Multi-kind rows also constrain their sum boolean. The all-zero kind is padding.
Each listed interaction has count one on its named kind and zero elsewhere. Every live-row P
equation is a lookup on Poseidon2CompressBus (16 input and 8 output limbs). Every byte check looks
up (value,8) on RangeCheckerBus. The verifier sub-circuit supplies both tables and the power
table below.

**Trace generation (pinned OpenVM `df4e8c5`, CPU).** In the spike's
`trace_gen(&self.circuit.sub).generate_proving_ctxs(...)` call, pass the extended
`&mut VerifierExternalData` to `VerifierTraceGen::generate_proving_ctxs`. Preserve the
existing verifier requests and append one entry per enabled link lookup, including repeats:

| External input field | Entry per request | CPU trace generator |
|---|---|---|
| `poseidon2_compress_inputs` | The full 16-limb input x ‖ y | `TranscriptModule::dedup_poseidon_inputs` sorts compression and permutation requests together by all 16 input limbs. Each distinct state gets one live row with separate compression and permutation counts. |
| `range_check_inputs` | The byte value as `usize` | ProofShape calls `RangeCheckerCpuTraceGenerator::<8>::add_count(value)`. |
| `power_check_inputs` | The exponent e as `usize` for the requested (e,2^e) | The verifier calls `PowerCheckerCpuTraceGenerator::<2, POW_CHECKER_HEIGHT>::add_pow(e)`. |

Repeated compressions can add zero live rows. A new distinct input adds one before power-of-two
padding. See the [spike caller](crates/vlean-spike/src/agg/mod.rs), [external data and dispatch](https://github.com/openvm-org/openvm/blob/df4e8c5cce33b31e103be78856a6cc66ed08e410/crates/recursion/src/system/mod.rs#L81),
[Poseidon2 trace](https://github.com/openvm-org/openvm/blob/df4e8c5cce33b31e103be78856a6cc66ed08e410/crates/recursion/src/transcript/mod.rs#L220) and [range trace](https://github.com/openvm-org/openvm/blob/df4e8c5cce33b31e103be78856a6cc66ed08e410/crates/recursion/src/proof_shape/mod.rs#L330).

The three private buses ImportEnd, Path and Tree use fresh
distinct indices after the stack and consistency buses, with **fixed** unit counts on both
sides. Use `PermutationCheckBus::send` for a demand and `PermutationCheckBus::receive` for
a provision with `count_weight=1` in both directions, as in K's `provide_once`. Thus the height bound
covers both integer counts before they are compared in the field. A missing table cannot balance
an outstanding demand.
An optional table with no work can be absent. In link mode the required statement row is
the only source of root demands. A join issues no B1 import or export demands. If B2 reuses
the level AIR for weakening, its own required statement must anchor those separate path
demands and keep them disjoint from link occurrences.

* **42, import leaves.** Columns are flags `short,long,end`, scalars `i,s,d`, byte arrays
  `t_bytes[3],gap_bytes[3]`, and five digests `C,A,core,B,L` (52 columns). Write item =
  short+long and live = item+end. On the first row impose live*i=0 and
  live*A[j]=0 for all eight limbs. The ImportEnd demand forces a live end, hence a live
  first row under the transition below. With no demand the table can be absent or all padding. On transitions next.live=item. On the last row item=0.
  On item rows require next.i=i+1, next.A=B, next.s=s, next.C=C on transitions. Thus there is a single
  end row even with no imports. It provides ImportEnd(s,C,A) once. The occurrence counter
  cannot wrap within the preset height.
  On item check the six bytes and enforce s = U(t_bytes)+1+U(gap_bytes).
  The statement bounds s to 24 bits, both summands are bounded and their sum is below the
  BabyBear modulus 2,013,265,921. This enforces ordinary strict order before hashing
  L = P(H(82,U(t_bytes)),core). On the very same item compute B=P(A,core). On short require
  d=0 and L=C. On long check byte(d−1) and demand Path(i,d,L,C). There are 11 slots
  (7 range, 2 compression, 1 path, 1 end). K padding may pass A through between valid
  occurrences. Link numbers just the valid occurrences in their original order.
* **43, path levels.** Columns are flags `more,last`, `i,r,dir` and digests
  `C,current,sibling,inner,out` (45 columns). Provide Path(i,r,current,C) on more+last.
  On last require r=1. On more check byte(r−2) and demand Path(i,r−1,out,C).
  On each live row constrain dir boolean and compute inner=P(left,right),
  out=P(H(83),inner). For dir=0 take (current,sibling), for dir=1 swap them, using
  left=current+dir*(sibling−current), right=current+sibling−left limbwise.
  Each selected input limb has degree 2. In stark-backend v2.1.0 keygen takes the maximum
  degree over row constraints, each message field and each count separately. The SDK's leaf
  and internal presets set `RECURSION_MAX_CONSTRAINT_DEGREE=4`. Degree 2 fits both that cap
  and vlean's degree-3 limit, with the mux in the message and 45 trace columns.
  [Degree calculation](https://github.com/openvm-org/stark-backend/blob/a6b4761ad9a098f3a166740d22ad60b96400cd65/crates/stark-backend/src/air_builders/symbolic/mod.rs#L45),
  [keygen check](https://github.com/openvm-org/stark-backend/blob/a6b4761ad9a098f3a166740d22ad60b96400cd65/crates/stark-backend/src/keygen/mod.rs#L270),
  [SDK limit](https://github.com/openvm-org/stark-backend/blob/a6b4761ad9a098f3a166740d22ad60b96400cd65/crates/stark-sdk/src/config/mod.rs#L42).
  On last require out=C. This costs 5 slots (2 path, 1 byte, 2 compression).
  Paths of different lengths can interleave in one AIR. Each occurrence index starts one
  chain of exactly d steps with r decreasing to one. Every provision needs a demand at the same
  index and rank. Induction from the maximum rank rules out disconnected chains and a second
  path discharged against a single demand. An early stop fails r=1 or out=C. Extending
  requires a further tagged opening to C. In a positionless tree two genuine occurrences can
  have distinct valid paths, even of different lengths. Either one witnesses membership. The private
  length counts the checked levels of the chosen opening.
* **44, export leaves.** Columns `v,i,s,q[8],Kroot[8],Sroot[8]` (27). On v compute
  Kroot=P(H(81),q) and Sroot=P(H(82,s),Kroot). Provide Tree(i,1,s,Kroot,Sroot) once.
  Three slots. The fixed CORE header is essential even when n=1.
* **45, export branches.** Columns `v,i,s,e,m`, three byte arrays `b1[3],b2[3],b3[3]`,
  and eight digests `KL,KR,SL,SR,Kinner,Sinner,Kroot,Sroot` (78). On v check all nine bytes,
  define `n := U(b1)`, and enforce `U(b2) = n − m − 1` and `U(b3) = 2m − n`.
  With count v look up (e,m) on the
  stack's PowerCheckerBus (table (e,2^e), e=0,…,31), and check byte(23−e). This bounds
  m to a positive ordinary power of two with m < n ≤ 2m. Provide Tree(i,n,s,Kroot,Sroot)
  and demand Tree(i,m,s,KL,SL) and Tree(i+m,n−m,s,KR,SR) once each. Compute
  Kinner=P(KL,KR), Kroot=P(H(85),Kinner), Sinner=P(SL,SR), Sroot=P(H(83),Sinner).
  Eighteen slots (10 byte, 1 power, 3 tree, 4 compression). At the root i=0. Every
  reachable interval lies within its parent's interval, so neither endpoint wraps.
  Sizes decrease strictly. Conversely, an unattached provision would require an ancestor
  of strictly greater bounded size, ending at a root demand. Every live row therefore
  belongs to the same pair of ordered trees, down to the same singleton intervals.

**Argued soundness.** The verified proof and the cache and pre-hash checks establish the K
implication of section 5.3 for the received I and X. ImportEnd anchors the entire zero-IV
fold. Dropping, adding or permuting distinct occurrences requires a different opening of that
fold (including the IV case above). Padding cannot contribute a fold step or serve a lookup.
The path balance ties each imported core, its bounded stratum and the specific public C to
one checked opening. Each step uses both limb groups in their selected order and a NODE
header. Opening a nonmember against a well-formed C requires breaking the typed Merkle binding.
The paired Tree messages force the same s on every export. Starting at X, the outer header
distinguishes CORE, EXPORT_NODE and EXPORT_EMPTY. Inductively the branch commits to its
ordered children, and each singleton fixes the same core used to form the accumulator leaf.
Dropping, duplicating or reordering an item relative to K would change a typed opening, except
for swapping equal items, which preserves the sequence. This proves both clauses of section 7.2
under the hash assumptions above. The kernel's own admissibility and axiom checks are inherited
through its verified implication. The induction on strictly increasing batch strata becomes
available only at a closed root.

#### Budget and downstream interface

Section 10.4 **measured** 42 registered AIRs, 1,654 columns and maximum height 2^17 for
the unary pass-through over the two K samples. The leaf preset allows 50 AIRs, 2,000 columns
and height 2^21. The two-child internal pass-through already reached its 2^19 padded ceiling.

The **estimated** link inventory replaces the 20-column spike statement with 25 columns
and appends four AIRs. Slots count registered interactions per row of each AIR. The stack
row sums the 39 verifier AIRs at the measured K key. [Per-AIR stack counts](docs/reports/primitive-removal.json)

| AIR index | AIR | Columns | Interaction slots |
|---|---|---:|---:|
| 0 | Verifier public values | 71 | 70 |
| 1 | Link statement | 25 | 25 |
| 2 | Unset public values | 2 | 1 |
| 3–41 | Verifier sub-circuit | 1,561 | 502 |
| 42 | Import leaves and fold | 52 | 11 |
| 43 | Path levels | 45 | 5 |
| 44 | Export leaves | 27 | 3 |
| 45 | Export branches | 78 | 18 |
| **46 AIRs** | **Total** | **1,861** | **635** |

With u imports, total path length D and n exports, live rows at indices 42–45 are respectively
u+1, D, n and max(n−1,0).
The new AIRs request 2u+2D+2n+4 max(n−1,0) compressions. This replaces the single
spike subject compression. Round each active trace height up to
a power of two and account for stack padding and stacking separately. For a budget example
take 256 one-export declarations (decision 57), 512 committed import occurrences and
paths of 20 levels. The latter two numbers are sizing assumptions independent of the row/memory
budget. Heights would be 1,024, 16,384, 256 and 256 rows, with 23,036 compression requests.
At the measured child shape the Poseidon2 trace had 32,768 padded rows.
Adding at most one new row per compression would put it at or below 65,536 rows, with
other verifier work held fixed. The four new tables fit the preset in this example. Overall leaf fit
looks plausible for this shape, conditional on the full-height verifier and shared Poseidon2 traces.

**Reviewer's leaf estimate.** For 2,000 imports at depth 20 and 256 exports, D = 40,000.
The path AIR pads to 65,536 rows (2^16). Link requests
2×2,000 + 2×40,000 + 2×256 + 4×255 = **85,532 compressions**. Holding the measured
verifier work fixed gives at most 32,768 + 85,532 = 118,300 live Poseidon2 rows, padded
to at most 131,072 (2^17). These link additions leave the 2^21 leaf height bound well clear
for this batch shape. The full-height K experiment is still outstanding.

**Join fit.** Each of two link children brings four additional AIRs and 207 additional
key columns (207/1,654 ≈ 12.5%). Keeping the entire link inventory in a join would
leave four AIR positions and 139 columns. Section 10.7 reuses AIR 43 for weakening,
omits the three link-only AIRs and registers two one-column reserved positions.
The estimated join inventory leaves five positions and 296 columns.

The measured two-child pass-through already pads `FinalPolyQueryEvalAir` to 2^19, the
internal ceiling. Distinguish the two width effects in the pinned source. Initial query
opening work scales roughly with the child's **stacked commitment widths** at fixed query
counts. The final polynomial query trace uses the child WHIR parameters and number of
proofs. With two SDK leaf-preset children, its **calculated and measured** live height (section 10.6) is
`2 × (119×520 + 85×516 + 82×512) = 295,448`. The three rounds use 118, 84 and 81 queries,
one additional evaluation per round, 512 final polynomial coefficients and 8, 4 and 0
equality steps. Increasing the number of key columns alone leaves that formula unchanged.
The join's overall height fit is unknown until the implementation measures the unpadded
traces at the new key and proof shape. [Width-dependent query layout](https://github.com/openvm-org/openvm/blob/df4e8c5cce33b31e103be78856a6cc66ed08e410/crates/recursion/src/whir/mod.rs#L299),
[final query row formula](https://github.com/openvm-org/openvm/blob/df4e8c5cce33b31e103be78856a6cc66ed08e410/crates/recursion/src/whir/final_poly_query_eval/trace.rs#L42).

If the join exceeds a limit, identify the offending AIR and its unpadded height. For work
that depends on the child trace shape, reduce the batch budget or repeated work and measure
again. If two required children exceed the internal preset, derive appropriate internal
parameters with the backend soundness calculator, record them and the VK-specific security
estimate, regenerate keys and pins, and retest both join layers at arity two. This uses the
calculator fallback in the run defaults for leaf fit and in section 10.2 for aggregation.

**Measurements assigned to roadmap step 14 (decision 63).** On an exclusive machine, prove a
K certificate near one million rule rows and measure its peak memory. Run the pass-through
over that K proof and the two-child level over two copies of the pass-through proof. Record the **unpadded** final polynomial query AIR heights, padded heights and stacked
widths. Then repeat with the specified AIRs and observed import counts, export counts and path
lengths at decision 57's row and memory budgets. Record all heights including Poseidon2,
cached DAG, interaction sum, stacked widths, peak memory and proving times. At keygen check
each layer's inventory, the common frame of the two join keys, degree ≤3 on the link-specific AIRs and ≤4 on the pinned SDK AIRs, message width ≤127, count weights
0/1, per-AIR slots ≤100 and constraints ≤1,000, and run the VK-specific soundness calculator.
Check the native proof and actual pins at both levels. Step 12 is complete for the B1
implementation. Step 14 owns the exclusive-machine run, the link repeat at decision 57's
budgets and the B2 capacity check at key generation. The preset and caps remain provisional
until these checks are complete.

**Specified interfaces.** B3 supplies the K proof, its ordered boundary occurrences, the export
CORE payload chains, one s and for each import its smaller t, sibling digests and directions
from leaf to C. It fixes batch order by dependencies and row/memory limits, computes each S
in K order, and plans a final tree from those S roots with the ordered binary split in section 7.5.
For example, consecutive batches of one and two leaves joined left-to-right have subject
NODE(a,NODE(b,c)). Flattening all three leaves before the RFC 6962 split would give a
different R. For a single batch plan R=S, link against C=R and produce one unary join.
Each present child gives B2 its authenticated statement S,C and layer/key metadata.
B2 establishes the common context (including any weakening), authenticates each present
child's cache and applies the decision-28 depth rule. Tagged EMPTY is the value of the
absent right slot. Only a verified right proof selects binary subject hashing, including
a verified right batch whose subject is EMPTY.

The native verifier checks a final join under its trusted layer VK, the applicable four-key
chain (unset slots zero), its own actual cached DAG commitment, allowed flag and depth,
and S=C=expected R. For a join directly above links this means the join-for-link VK,
flag 1, depth 0, K and link pairs set, its actual DAG commitment equal to the expected
link DAG commitment. For a recursive join use the depth-dependent cache and unset-slot
checks in section 10.7. The shallow-root check implements the one-join
closure of section 7.3. It extends the spike, which requires flag 2 under the recursive join VK.
Select the trusted VK for each allowed case and verify the corresponding flag, depth and pin profile. For the target theorem recompute
the address and info from the exported statement, hash the accepted axiom list and form its
core. Check its stratum and fold its tagged leaf along the supplied path to R (section 5.2). Decision 38 stays open under
the row 52 encoding. A root using it is provisional.

**Proposals of this specification.** Use 24-bit strata and export counts (larger counts already
exceed the link row budget), paths of 0–256 levels inclusive, occurrence-indexed unit buses,
and one outer CORE witness per export. B3 must check its planned tree against the path cap,
which limits completeness on very skewed trees. Omit s, both counts, the indices and path
lengths from the public-value layout.
The parent applies B2 precondition 1 to each link child's actual cache and checks that
child's three unset pairs are zero.
The cryptographic assessment of the structured openings and the full-height measurements
remain open.

**Review result.** The outline review checked the K boundary and the cached-key pin. The
independent negative review found no false-coverage witness under the stated structured hash assumptions.
It independently checked the PV offsets, interval split, row ranks and size arithmetic.

### 10.6 Link implementation and Init measurements

The production link key registers all five link-specific AIRs from section 10.5.
A link proof verifies one K proof at app(24) and exposes the ordered export-leaf
tree and the common import context. The standalone native check is a test helper.
It verifies the STARK with a link VK independently derived from trusted K, checks
both public-value vectors, pins K and requires exactly one matching cache in AIR 3. A final
root still requires the parent checks in section 10.5. [Link prover and AIRs](crates/vlean-link/src/lib.rs)

**Measured K and pass-through sizes.** Each row below used one declaration from the
pinned Init export. These historical K measurements used the 200-table kernel before
the Nat helper regrouping in `21d07d8`. The rebased kernel has 201 tables. The second and third stages used
the 42-AIR spike, first over K and then over two copies of the first-stage proof.
Times cover the CPU prove call. Peaks cover the whole stage, including replay for K,
key generation, trace construction, proving and native verification. Cells sum
total width times padded height across present AIRs. The two width figures are
common and total stacked columns. Load is the one-minute Linux load average.
The JSON has the individual declarations, every AIR height and width, the
interaction sums, verification times, scope peaks and the load for each stage.
[Raw measurements](docs/reports/link-fit-init.json)

| Unit | Rule rows | Stage | Max padded rows | Padded cells | Stacked columns | Prove s | Peak GiB | Proof bytes |
|---:|---:|---|---:|---:|---:|---:|---:|---:|
| 4,385 | 83,645 | K | 65,536 | 24,194,030 | 2 / 2 | 53.09 | 2.31 | 577,981 |
| 4,385 | 83,645 | Pass-through | 262,144 | 33,951,881 | 15 / 17 | 42.47 | 3.57 | 482,894 |
| 4,385 | 83,645 | Two-child | 524,288 | 41,323,488 | 79 / 80 | 43.54 | 3.19 | 534,398 |
| 4,416 | 146,490 | K | 65,536 | 31,018,992 | 2 / 2 | 62.20 | 3.72 | 578,653 |
| 4,416 | 146,490 | Pass-through | 262,144 | 33,963,401 | 15 / 17 | 39.94 | 3.57 | 482,894 |
| 4,416 | 146,490 | Two-child | 524,288 | 41,323,488 | 79 / 80 | 31.89 | 3.19 | 534,398 |
| 4,419 | 308,925 | K | 131,072 | 45,470,566 | 3 / 3 | 43.82 | 4.26 | 602,525 |
| 4,419 | 308,925 | Pass-through | 262,144 | 32,224,713 | 14 / 16 | 28.25 | 3.49 | 475,326 |
| 4,419 | 308,925 | Two-child | 524,288 | 41,323,488 | 79 / 80 | 26.12 | 3.20 | 534,398 |
| 4,650 | 437,979 | K | 131,072 | 92,276,234 | 6 / 6 | 56.01 | 8.16 | 629,901 |
| 4,650 | 437,979 | Pass-through | 262,144 | 33,965,513 | 15 / 17 | 26.81 | 3.57 | 482,894 |
| 4,650 | 437,979 | Two-child | 524,288 | 41,323,488 | 79 / 80 | 25.97 | 3.19 | 534,398 |
| 4,014 | 700,826 | K | 262,144 | 93,761,814 | 6 / 6 | 56.58 | 7.65 | 645,421 |
| 4,014 | 700,826 | Pass-through | 262,144 | 33,863,113 | 15 / 17 | 29.20 | 3.58 | 482,894 |
| 4,014 | 700,826 | Two-child | 524,288 | 41,323,488 | 79 / 80 | 27.34 | 3.19 | 534,398 |
| 4,261 | 934,613 | K | 262,144 | 134,294,586 | 9 / – | OOM | 14.00 | – |
| 1,133 | 978,468 | K | 262,144 | 195,594,432 | 12 / – | OOM | 14.00 | – |

The largest single certificate proved in this run had **700,826 rule rows and 93,761,814
padded cells**, with a maximum K AIR height of 262,144 and a 7.65 GiB peak.
Unit 1133 (`Int.add_mul_ediv_right`) emitted and replayed 978,468 rule rows.
Unit 4261 (`ByteArray.extract_add_four`) also reached proving, with 934,613 rows,
134,294,586 padded cells and nine common stacked columns. Its 14 GiB scope recorded
one OOM kill. No recursive proof could be produced for that unit. Both attempts on
unit 1133 constructed its traces (195,594,432 cells, 12 common stacked columns)
and were killed during proving at 14 GiB. The second attempt waited for the Mathlib
loader to exit, started with 19 GiB available and moved the matrices into the
proving context without cloning them. The kernel recorded one OOM kill in that
scope. There was no child proof for either recursive stage. Based on the smaller
successful runs and this trace size, budget an estimated 20–22 GiB for an
exclusive run on these two certificates. The 14 GiB cap let other jobs share the machine. The required peak above 14 GiB is unmeasured. Rule mix and
per-AIR padding affect fit. Decision 56 can use the observed successes and
failure as single-declaration examples, without imposing a universal rule-row
cutoff. These tests do not reach the app(24) height ceiling of 16,777,216 rows.

The unary pass-through measured 117,800 enabled final-polynomial query rows.
Every completed two-child trace measured **295,448** in 524,288 padded rows.
The census reads the first column, `is_enabled`, of the pinned
`FinalPolyQueryEvalAir`. Two leaf-preset children give
2 × (119 × 520 + 85 × 516 + 82 × 512) rows. This depends on the WHIR parameters
and arity. Other AIRs respond to the child key, active traces and stacked widths.
For example the 200-table K key reserves 139,010 expression DAG rows, calculated
from the actual DAG nodes and interaction lengths. It pads to 262,144 rows in
the parent even when many K AIRs are absent. Single timings under changing load
do not establish a time scaling law.

**Measured link inventory.** These are counts from the generated leaf key.
Constraints count the backend's symbolic row equalities. Interaction slots are
registered separately.

| Index | AIR | Columns | Interaction slots | Constraints |
|---|---|---:|---:|---:|
| 0 | VerifierPvsAir | 71 | 70 | 218 |
| 1 | Link statement | 25 | 25 | 23 |
| 2 | UnsetPvsAir | 2 | 1 | 2 |
| 3–41 | Stock verifier | 1,561 | 502 | 2,234 |
| 42 | Import leaves and fold | 52 | 11 | 43 |
| 43 | Path levels | 45 | 5 | 13 |
| 44 | Export leaves | 27 | 3 | 1 |
| 45 | Paired branches | 78 | 18 | 3 |
| Total | 46 AIRs | 1,861 | 635 | 2,537 |

The measured totals match the estimate of 46 AIRs, 1,861 columns and 635
interaction slots. The leaf preset allows 50 AIRs and 2,000 columns. The largest
AIR has 78 interaction slots and the largest constraint count is 282. The
VK-specific calculator gives **100.01172 bits**. All private permutation sends
and receives have weight one.

**Measured link proof.** Init unit 4650 has 303 import occurrences and one export.
The sizing fixture spreads the imported leaves across a context of depth 20 using
shared empty subtrees. The 6,060 levels are real witness rows. This measures a
chosen context shape. Real planner paths remain to be measured in B3. AIRs
42–45 used 304, 6,060, 1 and 0 live rows, padded to 512, 8,192, 1 and 1.
Trace generation took 0.161 s and proving took 29.070 s at load 5.18 before
proving. The stage peaked at 4,499,767,296 bytes in an 8 GiB scope, including
certificate replay, witness preparation and independent key generation.
The native check accepted a 525,166-byte proof. The key used 20 common and
22 total stacked columns. The trace had 44,224,035 padded cells and 9,675,648
interaction slots summed at the backend minimum height. The Poseidon2 trace
had 38,647 rows carrying at least one request and padded to 65,536. The cached
DAG set the maximum height at 262,144. [Full link census](docs/reports/link-fit-init.json)

The pre-rebase run corresponding to `1572b07` regenerated the K proof and verified
a fresh link under the independently derived trusted link VK. K took 52.247 s to prove and
peaked at 7.57 GiB. Link took 30.045 s at load 11.96 and peaked at 4.14 GiB.
Each stage had an 8 GiB cap. The repeat had 38,654 Poseidon2 rows carrying
requests, the same padded heights and a 525,166-byte link proof.

**Measured after the rebase.** At `784285f` the reviewer measured Init unit 4650
with the 201-table K. The link proof again had 44,224,035 padded cells and 525,166
bytes. The VK-specific estimate was 100.01172 bits. The cached expression DAG grew
from 139,010 to 139,155 live rows. Poseidon2 had 38,546 rows carrying a request,
compared with 38,647 and 38,654 in the two earlier runs. Proving took 28.95 s
and the link stage peaked at 3.90 GiB. K fell from 92,276,234 to 58,236,144
padded cells (34,040,090 fewer) and from 629,901 to 603,698 proof bytes.

A fresh emission and K proof at `784285f` reproduced the 58,236,144 cells and
603,698 proof bytes. The same declaration
now emitted 158,759 rule rows, down from 437,979. The recorder gained scoped reuse of
judgments and spine facts in `6d86e21` and `6873e83`. The following differences
are measured from the two per-table censuses. Widths on the first four AIRs stayed
fixed. The last line sums all remaining AIRs, including the regrouped Nat helpers.

| K AIR | Earlier padded rows | Rebased padded rows | Fewer padded cells |
|---|---:|---:|---:|
| red-app | 131,072 | 32,768 | 8,552,448 |
| red-beta | 65,536 | 16,384 | 5,849,088 |
| red-trans | 131,072 | 32,768 | 5,505,024 |
| group-reduction-helpers | 32,768 | 8,192 | 3,293,184 |
| All remaining AIRs | | | 10,840,346 |

The old combined Nat addition/logic/shift table used 190,464 cells (1,024 × 186).
The new addition table used 12,032 (128 × 94) and the new logic/shift table
was absent. Those groups account for 178,432 of the 34,040,090-cell decrease.
The rest comes from lower padded heights elsewhere in the regenerated certificate.

**Step 14 measurements.** The coordinator closed step 12 for the implementation.
Step 14 will measure peak memory for an exclusive-machine K proof near one million
rule rows and run its pass-through and two-child level. It will repeat the link
measurement at decision 57's row and memory budgets and check B2 capacity at key
generation (section 10.5 and decision 63).

**Tests.** Native proofs cover a small Init batch with imports and five exports,
a singleton export with zero imports, and zero exports with imports. Expected
subjects use the importer’s cores in certificate order and the batch stratum.
The tests also reject a mismatched K pin, a substituted cached digest and a
missing cached entry. The small AIR fixtures use the backend constraint and bus
debuggers. A bus test checks rejection on its selected bus. Several messages can
share that bus. The coverage table below identifies the row, lookup and bus checks.
The boundary fixtures supply fixed K limbs and recompute each requested compression
independently. Fixtures using `bad_bus` or `bad_row` also require rejection by the
small-parameter CPU prover or native verifier. The distinct-K-key debugger test uses two
real key generations and isolates the stock pre-hash receive.
[Positive proofs](crates/vlean-link/src/tests.rs) · [Negative tests](crates/vlean-link/src/tests/negative.rs)

| Mutation | Rejection checked |
|---|---|
| Import at the batch stratum, or at a later stratum | Range bus imbalance after satisfying the field equation |
| Path to another root | Path balance when the internally consistent opening carries a different C |
| Path one level short or one level long | Occurrence and remaining-length balance on Path |
| Two paths reuse one occurrence index | Path multiset |
| Missing or extra import opening | ImportEnd fold digest |
| Dropped, duplicated or reordered export | Paired root on Tree |
| Changed export stratum | Leaf interval on Tree |
| Changed K limb | Indexed PublicValuesBus receive |
| Different K key | VerifierPvsAir pre-hash receive |
| Branch root or empty root presented as a singleton core | Outer CORE compression, with the leaf hash and Tree balance satisfied |
| Padding switched on | Extra Tree provision |

The honest fixtures include paths of length zero and 256. Additional mutations
cover a length of 257, a changed direction bit, a noncanonical split, a split
exponent above 23, an inconsistent empty flag and a second fold end.
Claude Opus 5.5 reviewed the statement and each AIR against section 10.5. It
found no missing interaction or row constraint. Its objections led to independent
K pin generation in the native tests, explicit witness and height checks, and a
test of a missing actual cache. A final review led to deriving the trusted link VK
separately, checking the range bus for a negative gap and making the wrong-root path
locally consistent before checking its bus. Its measurement review independently
recomputed the query heights and stage totals and distinguished growth of the
cached DAG from changes in child proof shape.

**Constraint coverage.** The table covers all 83 scalar row equalities and 62
registered interactions in the five link-specific AIRs. A digest equality spans
eight scalar checks. A byte triple spans three lookups. Each row lists the test
whose result changed when the indicated check was omitted during local AIR
evaluation. The omission experiment used the debugger and symbolic builder
only. It omitted one scalar equality or interaction at a time, including each
individual limb inside a loop. The production prover used the original AIRs.

`signed_interactions_by_row_kind` (shown as **signed** below) checks each bus's
positive and negative unit counts separately on individual rows, independently
of the trace generator's provider lists. `byte_columns_request_eight_bits`
(**bytes**) checks the requested value, width and count with a distinct
out-of-range value in each column. `link_air_inventory` detected all 145 single
omissions. For 143 of them at least one additional test in the table also failed.
Only the two redundant statement flag assertions had inventory-only coverage.
Counts alone cannot detect a substitution that preserves them.
The preceding fixture table names the debugger or bus that detected each change.
The local tests below exercise row equalities or emitted messages in isolation
from other tables.

| AIR | Constraint or interaction | Deletion-sensitive test or argument |
|---|---|---|
| Statement | Boolean v | Redundant for row validity. The first row has v=1 and the transition sets v=0 on every subsequent row. Inventory detects deletion. |
| Statement | First v=1, transition next.v=0 | `statement_requires_one_active_row` |
| Statement | Consistency lookup, proof 0 | **signed** |
| Statement | Imports and exports PV receives, 8 indexed limbs each | **signed** |
| Statement | Byte triples s and n | **bytes** |
| Statement | Boolean b | Redundant given boolean v and the other count gates. Nonzero b forces v=1. If b differs from 1 as well, the empty gate forces n=0 and the inverse equation forces b=0. Inventory detects deletion. |
| Statement | b implies v=1 | `statement_export_flag_requires_active_row` |
| Statement | On v, n × inverse = b. On empty, n=0 | `statement_export_count` |
| Statement | Empty K export root, 8 limbs | `empty_kernel_export_digest` |
| Statement | Empty public subject, 8 limbs (F4) | `empty_subject_is_tagged_empty` |
| Statement | ImportEnd send and nonempty Tree root send | **signed** |
| Import | Boolean short, long, end and their sum | `import_row_kind` |
| Import | First live i=0 | `import_index_starts_at_zero` |
| Import | Transition next.live=item | `import_item_requires_live_successor` |
| Import | Last item=0 | `import_item_requires_next_row` |
| Import | Item transition increments i and preserves s | `import_end_carries_index_stratum_fold_and_context` |
| Import | First live A=0, 8 limbs (F2) | `first_import_accumulator_is_zero` |
| Import | Item transition next.A=B and next.C=C, 8 limbs each | `import_end_carries_index_stratum_fold_and_context` |
| Import | Short L=C, 8 limbs (F3) | `depth_zero_leaf_matches_context` |
| Import | s=t+1+gap | `import_gap_equation` |
| Import | Byte triples t and gap (F5) | **bytes** on all six limbs. `import_gap_requests_byte_check` checks the low gap limb for t=s=2 with the field equation satisfied. |
| Import | Fold and tagged LEAF compression lookups | **signed** |
| Import | Short d=0 | `short_import_has_zero_depth` |
| Import | Long byte(d−1) | **bytes** |
| Import | Long Path send, end ImportEnd receive | **signed** |
| Path | Boolean more, last and their sum | `path_row_kind` |
| Path | Live direction boolean | `path_direction_is_boolean` |
| Path | Last r=1 | `last_rank_is_one` |
| Path | Continuing byte(r−2) | `continuing_rank_requests_byte_check` |
| Path | Live Path receive, continuing Path send | **signed** |
| Path | Ordered pair and tagged NODE compression lookups | **signed** |
| Path | Last out=C, 8 limbs (F1) | `last_path_output_matches_context` |
| Leaf | Boolean v | `leaf_flag_is_boolean` |
| Leaf | CORE and LEAF compression lookups, singleton Tree receive | **signed** |
| Branch | Boolean v | `branch_flag_is_boolean` |
| Branch | Byte triples n, gap and slack | **bytes**. `branch_slack_requests_byte_checks` checks each slack limb separately. |
| Branch | gap=n−m−1 and slack=2m−n | `branch_split_equations` |
| Branch | byte(23−e) | **bytes** |
| Branch | Power lookup (e,m) | **signed** |
| Branch | Tree receive for parent, sends for left and right children | **signed** |
| Branch | Left/right compression and EXPORT_NODE tag for K, left/right compression and NODE tag for S | **signed** |

[Local AIR tests](crates/vlean-link/src/tests/negative/local.rs)

The table is the record of that omission experiment and names the tests as they were then. On
2026-11-24 three of them were removed as duplicates of a test that trips the same check. The
omission experiment was not rerun; each equivalence was read from `air.rs` and the test bodies.

- `depth_zero_leaf_matches_context` changed `current` on a terminal Path row. The equation is
  the row-local `done ⇒ current = context`, which `last_path_output_matches_context` trips limb
  by limb on a terminal row of the standard fixture.
- `branch_slack_requests_byte_checks` checked the three slack limbs. They are three of the ten
  Branch columns that `byte_columns_request_eight_bits` marks with distinct out-of-range values.
- `continuing_rank_requests_byte_check` set r=0 on a continuing Path row and looked for the
  request of byte(r−1). `wrapped_path_rank_and_anchor_depth_257_require_nonbytes` makes the same
  change and requires the range lookup of that row to fail.

Nine other names in this section were already absent from the code before that date
(`link_air_inventory`, `import_row_kind`, `import_end_carries_index_stratum_fold_and_context`,
`first_import_accumulator_is_zero`, `import_gap_equation`, `import_gap_requests_byte_check`,
`short_import_has_zero_depth`, `path_row_kind`, `last_rank_is_one`), and the rows that cite
them have not been mapped to current tests.

**Regression checks.** In the pre-rebase run corresponding to `1572b07`, `cargo fmt --check` and
`cargo clippy --workspace --release --all-targets -- -D warnings -A clippy::needless_range_loop -A clippy::wrong_self_convention`
passed. `cargo test --workspace --release` passed 290 tests, including all
three native link proofs and 25 focused boundary tests. Cargo marks the
data-dependent sizing test ignored in the default suite. The reference checker
and the AIR debugger agreed on the export roots of all 1,022 retained Std
blocks and all 524 retained Init certificates. All 1,022 historical Std roots
and 515 historical Init roots also matched.

**Deviations from 10.5.** The final inventory instruction originally required
degree at most three on every AIR. Actual key generation rejects stock AIR 0
under that test. The pinned SDK permits degree four on its recursion AIRs and
its VK-specific calculation includes that degree. The implementation uses the
stock definitions unchanged, checks degree at most four there and checks
degree at most three on AIRs 1 and 42–45. The corresponding sentence in 10.5
has been corrected. Empty optional tables are emitted as one all-zero row,
which the specified interaction counts permit.

**Reproduction.** The original K and spike sources are at `9bbff0b`. On main, `2453fb8`
adds the live-row census, `fb9b036` transfers kernel trace matrices to the prover,
`50dbaa9` adds the cached DAG and load measurements and `1572b07` derives the
trusted link VK independently. The historical JSON retains the pre-rebase commit IDs. The worktree used release builds with
debug information disabled, eight build jobs, eight Rayon threads, 16 vCPUs,
30 GiB RAM and no swap. Initial measurements used a fresh 14 GiB memory scope
per stage. Subsequent stages used 8 GiB when a Mathlib loader was present or
`free -g` reported less than 16 GiB available. Large K stages waited for the
14 GiB window. All scopes disabled swap.

```sh
export CARGO_PROFILE_RELEASE_DEBUG=0 CARGO_BUILD_JOBS=8 RAYON_NUM_THREADS=8
df -h /
cargo build --release -p vlean-coverage -p vlean-spike --bin vlean-coverage --example real_fit
d=target/link-fit
mkdir -p "$d"
echo '[4385,4416,4419,4650,1133,4014,4261]' > "$d/indices.json"
scope() {
    free -g
    limit=14G
    if pgrep -af '[m]athlib[.]ndjson' || [ "$(free -g | awk '$1=="Mem:" {print $7}')" -lt 16 ]; then
        limit=8G
    fi
    systemd-run --user --scope -p MemoryMax="$limit" -p MemorySwapMax=0 \
        -p OOMPolicy=continue "$@"
}
scope target/release/vlean-coverage /root/vlean-ext/exports/init.ndjson "$d/sample" \
    --jobs 1 --seconds 120 --max-rows 1048576 --private-mib 4096 \
    --indices "$d/indices.json" --keep "$d/certs"
# For large K stages wait until the Mathlib loader exits and 16 GiB is available.
# Run these three commands for each unit, continuing only on a verified child.
i=4650
scope target/release/examples/real_fit kernel "$d/certs/$i.bin" "$d/kernel-$i" &&
scope target/release/examples/real_fit link "$d/kernel-$i" "$d/pass-$i" &&
scope target/release/examples/real_fit join "$d/pass-$i" "$d/two-$i"
scope env VLEAN_LINK_CHILD="$PWD/$d/kernel-4650" VLEAN_LINK_CERT="$PWD/$d/certs/4650.bin" \
    VLEAN_LINK_REPORT="$PWD/$d/link.json" cargo test --release -p vlean-link \
    tests::measure_link -- --ignored --exact
```

### 10.7 Join specification

**Specified unary rule (decision 65, pending user confirmation).** A lift
preserves the subject. The binary hash requires two present children.
J0 denotes join-over-links and J denotes recursive join. A
parent uses one cached child DAG, so unlike keys require lifts even though
the subject tree is independent of those lifts.

**Finding on the meaning of weakening.** Section 7.3 speaks of trees.
For arbitrary digest inputs, a path starting from an unconstrained child
context can satisfy the NODE equations without identifying a subtree of the
honest parent. The example under “Negative cases” uses a zero-import link.
The smallest correction is to state the circuit invariant on concrete import
paths and compose them through weakening. This suffices for the section 5.2
claim with the existing hash constructors. An unconditional attestation that
an arbitrary child context itself represents a genuine subtree would require
additional binding beyond this specification.

**Specified statement.** Write L for link, J0 for join-for-link and J for
recursive join. With authenticated pins, a join proves `Cov(S,C)` (section 7.2).
Its left proof is present and its right proof is optional.
For each present child i, the verifier authenticates its proof of
`Cov(S_i,C_i)` and checks either limbwise equality `C_i=C` or a sequence
of 1–256 typed NODE openings from the **whole digest** C_i to C.
The two choices are independent. Let E=P(H(84),Z) and N(x,y)=P(H(83),P(x,y)),
as in section 10.5. With two verified proofs S=N(S_0,S_1). With only
the left proof S=S_0, even when S_0=E. A verified right subject E selects
the binary rule and yields N(S_0,E).

| AIR and offset | Field | BabyBear limbs | Specified output |
|---|---|---:|---|
| 0, 0 | internal_flag | 1 | 1 under J0, 2 under J |
| 0, 1–16 | app_vk_commit (K) | 16 | common child K pair |
| 0, 17–32 | leaf_vk_commit (L) | 16 | L pair introduced above L, otherwise inherited |
| 0, 33–48 | internal_for_leaf_vk_commit (J0) | 16 | zero above L, introduced above J0, otherwise inherited |
| 0, 49 | recursion_depth D | 1 | zero above L, otherwise one plus the maximum present child depth |
| 0, 50–65 | internal_recursive_vk_commit (J) | 16 | introduced or inherited above J, otherwise zero |
| 1, 0–7 | subject S | 8 | N(S_0,S_1) for two present proofs, S_0 for one |
| 1, 8–15 | context C | 8 | the common endpoint checked for every present child |

**Specified keys.** Each pair consists of the eight-limb constraint-DAG PCS
commitment followed by the eight-limb VK pre-hash. Generate K with the pinned
Lean primitives, L over K with the leaf engine, J0 over L and J over J0 with
the internal engine. Compute each pair with the engine that verifies that child
inside a parent, as in section 10.5.

**Recursive-key fixed point (review item C1, measured in section 10.8).** Generate J with
the sub-circuit built from J0's VK. It must verify J children using that same
frame and the cached J DAG. Independently rebuild the recursive circuit with
J as its child VK, with identical parameters and join AIR definitions. Compare
the entire rebuilt VK with the first J, including its pre-hash, and compare
the J0 and J verifier frames as detailed below. Fail key generation on any
mismatch or on a repeated pre-hash among K, L, J0 and J. Only after those
checks may J use its own committed DAG. No AIR embeds its own digest.
For each proof use the corresponding complete
child VK and its committed trace together in the sub-circuit. Mode constants in
the parent key, the child's verified PVs, current proof pre-hash, and the
next verifier's comparison with the actual cache jointly authenticate this choice.

| Present child profile (flag, depth d) | Parent | Child pairs copied limbwise to parent | Child pairs required zero | Child's actual cache must equal | Introduce in parent |
|---|---|---|---|---|---|
| L (0,0) | J0 | K | L,J0,J | child.K.cache | L |
| J0 (1,0) | J | K,L | J0,J | child.L.cache | J0 |
| J (2,1) | J | K,L,J0 | J | child.J0.cache | J |
| J (2,2…255) | J | K,L,J0,J | none | child.J.cache | J |

Introduction takes the current verified child's pre-hash from PreHashBus.
Its DAG commitment is advertised by the parent and authenticated one level
later against that parent's actual cache (or natively at the root). Above a
deeper J child the introduced J pair must **also** equal the inherited pair.
For every child apply its own row of this table, even when sibling depths
straddle 1 and 2. Constrain every unused parent pair to all zeroes. Both actual
children must have the same flag. In particular J never verifies one J0 and one
J in a single node. The L and J0 cases bottom out at K. Every J child of
a J parent has depth at most D−1, giving induction on bounded natural depth. Root pins authenticate the introduced pairs downward, one edge
at a time. A prover-selected cache or pre-hash in an intermediate node has no
authority independent of those comparisons.

**Argued composition.** For each present child take the batch occurrences,
typed subject construction and import witnesses of section 7.2. Preserve each
opening if C_i=C. Otherwise append that child's checked NODE suffix from C_i
to C to *every* import path of every batch occurrence, preserving its core
and strictly lower stratum. Under section 10.5's structured binding assumption
the resulting typed paths identify leaves in every well-formed tree with root C.

Two links give a J0 proving the union of their witnesses and the binary subject.
Two J0 proofs or two J proofs give a J proving the same rule, including unequal
J depths. Either, neither or both children may weaken. A missing right child
adds no batch and no constructor. In particular a unary L→J0 or J0→J lift
retains exactly the subject and witnesses of its verified child. A unary J→J
does the same at the next depth. A lift with a nonempty suffix extends only
the import paths. To combine L with J0, lift L once. To combine L with J,
lift L twice. For J0 with J, lift J0 once. In either order the final binary
subject is N of the *original* ordered subjects. This argument includes
present zero-export batches and their imports.

A sibling covers an import when its subject contains the very lower-stratum leaf
opened by link and closure puts that subject in R=C=S. At an open node both
sides still assert coverage conditional on C. Section 7.3 has no operation to
cancel a digest against a sibling, remove a leaf from C, or infer a strict
inequality from a match of cores. At closure each witnessed import is itself
covered. Induction on its bounded natural stratum gives the valid cores of
section 5.1, using the pinned kernel implication at each step.

#### Join AIRs and bus balances

**Specified layout.** The shared-frame requirement in section 10.2 applies to
J0 and J. L keeps its 46-AIR key. J0 and J each use the same 45 positions.
Require 0–41. Reserve optional positions 42 and 44 as
one-column zero tables and use 43 for weakening. Only 0 and 1 have PVs.
Require a single cached main at AIR 3, index 0, global index 0 and none
elsewhere. The join keys select the layer. Enable
continuations and disable deferrals. Compare the frames of J0 and J at keygen,
including AIR order, required bits, rotations, per-AIR widths, degrees,
constraint and interaction counts, height bounds, PVs, cached and preprocessed
layouts and system parameters. The cached DAG and
its resulting VK pre-hash vary. Check the fixed point above with both actual
child kinds. The pinned verifier describes which fields enter the frame.
[Recursion key dependencies](https://github.com/openvm-org/openvm/blob/df4e8c5cce33b31e103be78856a6cc66ed08e410/crates/recursion/README.md)

* **0, key and depth.** Columns are `i,v,l,j,u,inv,gap_bits[8],child_pvs[66]`
  (80). Each live row denotes one verified proof. Constrain v, l, j, u and
  h=v−l−j−u boolean. Thus exactly one of l,j,u,h selects respectively
  L,J0,J at depth 1,J at depth ≥2 on a live row. On padding all four are zero.
  Constrain (1−v)inv=0. Padding contributes zero counts on all 70 slots.
  The gated flag equation below leaves padding child PVs free and the inverse
  equation reduces to 0=0 there. Honest padding can use zeroes throughout.
  First v=1,i=0. On transitions v−next.v is boolean and next.v implies
  next.i=i+1. On v impose i(i−1)=0. This gives one or two live rows.
  Receive every child limb at (i,AIR 0,pv_idx,value), count v (66 slots).
  Write f,d for child limbs 0,49. Constrain v*f=j+2(u+h), d=0 on l+j,
  d=1 on u and d(d−1)inv=h. On each v request byte(d).
  Thus h selects exactly d in 2…255. On transitions impose
  next.v*(next.f−f)=0. The prefix makes next.v sufficient to compare two
  live flags, allowing the two J depth profiles to coexist.
* Constrain the public flag to its VK constant F=1 or 2. Write g=F−1.
  Set l=(1−g)v. The following constraints apply separately at each child i.
  Write c for that row's authenticated child pairs, p for the output pairs
  and T for the verified pre-hash at i. In each row below multiply every
  listed equality by the selector. Identical equalities under disjoint profiles may sum their selectors. Copy/zero acts on all 16 limbs of a pair.
  The T column specifies the eight limbs used in the single PreHashBus receive.

  | Selector | Copy | Zero child pairs | Zero parent pairs | Require on pre-hash bus | Depth |
  |---|---|---|---|---|---|
  | l | p.K=c.K | c.L,c.J0,c.J | p.J0,p.J | T=p.L.pre | D=0 |
  | j | p.K=c.K, p.L=c.L | c.J0,c.J | p.J | T=p.J0.pre | D=1 |
  | u | p.K=c.K, p.L=c.L, p.J0=c.J0 | c.J | — | T=p.J.pre | maximum below |
  | h | p.K=c.K, p.L=c.L, p.J0=c.J0, p.J=c.J | — | — | T=p.J.pre | maximum below |

  Issue **one** CachedCommitBus receive at (i,3,0,0) with
  eight digest limbs selected as
  `l*child.K.cache + j*child.L.cache + u*child.J0.cache + h*child.J.cache`.
  Issue one PreHashBus receive at i with
  `l*parent.L.pre + j*parent.J0.pre + (u+h)*parent.J.pre`.
  Both counts are v. Give the consistency bus (i,deferral=0,has_verifier_pvs=1)
  count v. These are the three metadata slots. Together with byte(d) and the
  66 PV slots they total 70. Cache and pre-hash messages come from ProofShape.
  The child cache receive replaces the stock receive at this position.
* Constrain all eight gap bits boolean. On v impose
  `D−g−d = sum(2^k gap_bits[k])`. On the first row write A=D−g−d and
  B=D−g−next.d. Require A*B=0 and (1−next.v)*A=0. With a one-row trace
  the next row wraps to the first. If next.v=0, A=0 makes A*B zero for
  every value of the padding next.d. At least one present depth therefore attains
  D−g, each other depth is at most that value, and D lies in 0…256 without
  field wrap. Depth 256 can be verified only at the native root. This replaces
  stock equality of child depths, depth classes and recursive pairs and stock
  per-row incrementation. Bits keep the registered interaction count unchanged.
* **1, join statement.** Columns `a,b,v,w,k,X[8],Y[8],half[4]` (25).
  The booleans a,b select the left and right physical rows. Constrain a+b
  boolean, first (a,b)=(1,0), on transition next.a=0,next.b=a and last a=0.
  Thus the first row always has a next right row, even for a unary join.
  v is boolean, v=1 on a, v=0 off a+b. w is boolean and implies v.
  Proof index is b. On v receive all 16 child AIR 1 limbs at (b,1,j):
  X is the subject and Y is the context. Register one receive per limb j,
  with proof index b and count v, for 16 slots. Consume consistency (b,0,1)
  on v (one slot).
  The PV multiset and prefix force both AIRs to use precisely the verified proofs.
* On v−w require Y=C, on 1−w require k=0. On w check byte(k−1)
  and demand Path(−1−b,k,Y,C) with unit weight. These two slots anchor exactly
  1…256 tagged levels per weakened child in AIR 43. Indices −1 and −2 name
  distinct slots. Link has no active occurrences in this mode.
  On b(1−v) require X=E as the absent-slot value. With count a*next.v
  request P(X,next.X)=U and P(H(83),U)=S, U=half || next.half. For every
  limb j enforce a*(1−next.v)*(S[j]−X[j])=0. On the left row these gates
  are complementary because next.v is boolean. Its value is tied to verified
  right-child presence by the indexed PV and consistency counts. Thus only
  a binary join reads U and hashes the two subjects. A unary join copies all
  eight verified left limbs and makes zero subject requests. Its physical
  right row emits no child or path message. Padding has a=b=v=w=0.
  Total: 16 PV, one consistency, one byte, one Path and two compressions
  (21 registered slots).
* **2, unset PVs.** Stock proof_idx,is_valid (2), zero PVs. Its sole
  consistency slot has zero count. **3–41** are the unmodified verifier.
  **43** reuses B1's Path AIR unchanged. It provides Path on more+last
  and demands the next Path on more, with unit weights on both. Its byte
  and two compression slots enforce bounded descent, boolean direction,
  the NODE tag and final out=C. The required statement anchors the chain at
  the child's Y. Send the enabled path, range and compression requests to
  the stock trace generators with their full multiplicities.
* **42 and 44, reserved positions.** Each has one field z with the sole
  constraint z=0 on every row. Neither has PVs, interactions, cached or
  preprocessed columns. Omit both traces in honest proofs. The join VK
  registers none of B1's import, export-leaf or export-branch AIRs. Only
  the path verifier and its Path bus serve weakening.

**Estimated inventory and frame constraint.** Removing B1 AIRs 42,44,45
saves 157 columns and 32 slots. Removing the four split PV receives saves
another four slots. Dropping directly to 43 registered AIRs would break frame equality
with the pinned stock verifier. ProofShape uses a degree-two index encoder
with one reserved code: eight columns can encode 44 AIRs plus the reserved
code, nine can encode 54 plus the reserved code. J0's 46-AIR L child requires
nine columns. With 43 child AIRs J's own ProofShape would have eight, so its
frame would differ from J0's. Registering two one-column positions brings
each join to 45 AIRs, the minimum that selects nine in both circuits. Their
registration counts even when absent from a proof. This keeps the existing
L key and stock verifier. Validate the complete frames and fixed point
at key generation before accepting the pins.
[Pinned ProofShape constructor](https://github.com/openvm-org/openvm/blob/df4e8c5cce33b31e103be78856a6cc66ed08e410/crates/recursion/src/proof_shape/mod.rs)

| Index | AIR | Columns | Slots |
|---|---|---:|---:|
| 0 | Key and depth | 80 | 70 |
| 1 | Join statement | 25 | 21 |
| 2 | Unset PVs | 2 | 1 |
| 3–41 | Verifier (39 AIRs) | 1,550 | 502 |
| 42,44 | Reserved zero tables | 2 | 0 |
| 43 | Shared path levels | 45 | 5 |
| **45** | **Total** | **1,704** | **599** |

Five positions and 296 columns remain under 50 and 2,000. The estimate
uses the measured 1,549 stock columns at 42 child AIRs plus one encoder
column. The expected maximum is 78 slots in ProofShape (limit 100 per AIR).
At keygen check those caps, ≤1,000 constraints per AIR, custom degree ≤3,
stock ≤4, message length ≤127, count weights 0/1 and ≥100 VK-specific bits.
The proof's interaction budget uses the lifted heights of its present AIRs.

#### Fit at two children

**Calculated.** With fixed presets, final-polynomial and several other stack
heights can be computed before keygen. For a child with stacked log height t,
the three WHIR rounds fold four variables each. Final length is F=2^(t−12).
At inverse log rates b,b+3,b+6, use q=ceil(80/−log2(agreement)).
For leaf t=21,b=2 and agreement=(1+rate)/2, q=(118,84,81).
For internal t=19,b=3 and agreement=1.25√rate, q=(68,30,20).
The final query height for two children is 2 Σ(q_r+1)(F+8−4r).
The table gives live rows → padded rows. The initial openings use the measured
unit 4650 link widths (20 common, 2 cached) and the measured pass-through
join widths (79,1) as an estimate for the first real internal children.
[SDK presets](https://github.com/openvm-org/stark-backend/blob/a6b4761ad9a098f3a166740d22ad60b96400cd65/crates/stark-sdk/src/config/mod.rs)
· [WHIR layouts](https://github.com/openvm-org/openvm/blob/df4e8c5cce33b31e103be78856a6cc66ed08e410/crates/recursion/src/whir/mod.rs)

| Stack AIR | Two L | Two J0 or two J |
|---|---:|---:|
| ProofShape, 2(registered child AIRs+1) | 94 → 128 | 92 → 128 |
| PublicValues, 2(66+16) | 164 → 256 | 164 → 256 |
| WHIR round, sumcheck | 6 → 8, 24 → 32 | 6 → 8, 24 → 32 |
| WHIR query, 2 Σq | 566 → 1,024 | 236 → 256 |
| InitialOpenedValues, 16 q_0 Σ across both children and partitions ceil(width/8) | 15,104 → 16,384 | 23,936 → 32,768 (estimate) |
| NonInitialOpenedValues, 32(q_1+q_2) | 5,280 → 8,192 | 1,600 → 2,048 |
| Folding, 30 Σq | 8,490 → 16,384 | 3,540 → 4,096 |
| FinalPolyMleEval, 2(2F−1) | 2,046 → 2,048 | 510 → 512 |
| FinalPolyQueryEval | **295,448 → 524,288** | **32,328 → 32,768** |
| MerkleVerify, two commitments initially, one thereafter | 27,578 → 32,768 | 12,508 → 16,384 |
| RangeChecker, PowerChecker | 256, 32 | 256, 32 |

The 295,448-row result applies to two real link proofs: the final-query
formula uses arity, stacked height, rate, folding and round query counts, all
fixed here by the child preset. It has no child DAG or trace-width term.
Each Merkle opening takes 16+depth rows, depth=t+b−4−r. The two final-query
live margins below 524,288 are 228,840 and 491,960 rows respectively, with
padded margins 0 and 491,520. Over links FinalPolyQueryEval already occupies
the highest allowed padded height. Over joins the largest *actual* table
cannot be inferred from this calculation. At the reference widths both initial
openings and final queries pad to 32,768. A different stacked width changes
the former. In the (79,1) estimate the 12-column AIR 3 cache takes one
stacked column only through padded height 32,768. If L's DAG instead pads
to 65,536 in J0, the cache takes two stacked columns and the 24 common AIR 3
columns also occupy more cells. For example, at 11 common chunks plus one
cached chunk per child the initial openings take 26,112 rows, padded to
32,768. In particular 46 registered AIRs and 1,861 unstacked columns versus
42 and 1,654 imply no factor of 1,861/1,654 in the final-query formula.

The other stack tables can be sized from the same child census. For the
following calculation take two copies of the real L shape, including its
one-row optional tables. For the internal column assume two J0 children with
43 working AIRs present out of 45 registered (the two zero tables absent),
maximum log height 19, total interactions per child in
[2^22,2^23) as in the 4,928,020-slot pass-through, and the estimated key above.
Thus the right column is conditional on a trace shape. For a different child
use its own dimensions in these formulas and add the two contributions
before padding. Write k=l_skip, m=max child log height−k and
z=bit_length(total lifted interactions)−k. The pairs (m,z) are (14,20)
and (17,21). For AIRs 5–6 use the actual child maximum constraint degree,
4 in the measured L and estimated J0 with the stock degree-four AIRs. For
degree e their per-child counts are (e+1)(2^k−1)+1 and max(1,(e+2)m).
All present AIRs in these two example shapes have at least one interaction.

| Stack AIR | Live or reserved rows over two L | Over two J0 at the assumed shape |
|---|---:|---:|
| 4 FractionsFolder, one per present AIR per child | 92 → 128 | 86 → 128 |
| 5,6 Batch univariate and multilinear, per child 5(2^k−1)+1 and 6m | 152 → 256, 168 → 256 | 32, 204 → 256 |
| 7 EqNs, 2(max(m,z)+1) | 42 → 64 | 44 → 64 |
| 8 Eq3b, 2×present slots×(z+1) | 26,670 → 32,768 | 26,356 → 32,768 |
| 9,10 EqSharpUni and receiver, 2(2^k−1) and 2×2^k | 30 → 32, 32 | 6 → 8, 8 |
| 11,30 EqUni and EqBase, each 2(k+1) | 10 → 16 | 6 → 8 |
| 12 ExpressionClaim, three folded claims per AIR | 276 → 512 | 258 → 512 |
| 14 ConstraintsFolding, 2(present AIR count + row equalities in present AIRs) | 5,166 → 8,192 | use actual J0 key, ≤86,086 → ≤131,072 at preset cap |
| 15 EqNeg, k(k+3) | 28 → 32 | 10 → 16 |
| 22–25 GKR input, layer, layer sumcheck, extra xi samples | 2, 48 → 64, 552 → 1,024, 2 | 2, 46 → 64, 506 → 512, 2 |
| 26 OpeningClaims, one per unstacked column per child | 3,722 → 4,096 | 3,404 → 4,096 |
| 27,28 Stacking univariate and sumcheck, 2(2(2^k−1)+1) and 2 n_stack | 62 → 64, 34 → 64 | 14 → 16, 34 → 64 |
| 29 StackingClaims including reserved rows, 2 w_stack | 4,096 | 1,024 |
| 31 EqBits, one base row plus the unique nonempty binary prefixes of slice positions, per proof | 5,112 → 8,192 | depends on individual heights, ≤2(1+17×1,702) → ≤65,536 |
| 41 ExpBitsLen, 32 rows per query or grinding request | 19,200 → 32,768 | 8,640 → 16,384 |

For GKR let B=k+z. Per child the four counts are 1, B, B(B−1)/2
and max(1,m−z). For EqBits, derive each slice position from the
stacking layout, modulo the stacked height, in units of the lifted column
height. Retain the leading zeroes through length n_stack−max(0,log_height−k)
when enumerating prefixes. For ExpBitsLen each child has 17 grinding requests
(one LogUp, one mu, twelve folding and three query-phase). For AIR 13
InteractionsFolding, sum (2+message length) over the registered interactions
of each **present** AIR for each child. Even at 127 fields, two links need at most 2×635×129=163,830
rows and two joins at most 2×599×129=154,542 rows at the assumed shapes.
Both upper bounds pad to 262,144. The remaining counts need the specific
DAG (AIR 3), the transcript (16, one row per up-to-eight consecutive operations
of the same kind) and compression/permutation states (17). The stack modules
implement these counts directly. [Batch constraint traces](https://github.com/openvm-org/openvm/tree/df4e8c5cce33b31e103be78856a6cc66ed08e410/crates/recursion/src/batch_constraint)
· [Stacking traces](https://github.com/openvm-org/openvm/tree/df4e8c5cce33b31e103be78856a6cc66ed08e410/crates/recursion/src/stacking)
· [GKR traces](https://github.com/openvm-org/openvm/tree/df4e8c5cce33b31e103be78856a6cc66ed08e410/crates/recursion/src/gkr)

At the internal height limit the initial-opening formula allows at most
floor(524,288/(16×118))=277 chunks across two leaf children, or 481 across
two internal children at q_0=68. The measured-shape examples use 8 and 22
chunks respectively. Checking this budget on actual partition widths prevents
overstating fit for wider leaf proofs.

**Shape-dependent estimates and limits.** The expression AIR reserves, once
per common child VK, Σ over child AIRs of (DAG nodes + Σ over interactions
(message length+2)). The link's 262,144 padded DAG rows in section 10.6
describe its K child. Join uses L's or a join's DAG in that formula. The
reference two-child pass-through used 32,768 padded expression rows.
Transcript rows depend on proof transcripts, Poseidon2 on distinct requested
16-limb states, stacking on present widths and lifted heights, and constraint
folding and GKR on the child key and proof shape. Equal key column counts
can give different padded heights. For example, reusing one sibling chain
can save Poseidon2 rows while leaving the path height fixed. A binary join adds two
subject requests, at most 512 path rows and at most 1,024 path compressions.
A unary lift adds zero subject requests and at most 256 levels or 512 path compressions.
An exact census of all 39 heights or a measured overall margin from the two
key totals is underdetermined. [Measured per-AIR reference shapes](docs/reports/link-fit-init.json)

**First implementation measurement.** Before a large proof, generate the three
aggregation keys and rebuild J over itself. Count the DAG rows, check frame
compatibility and actual calculator bits. Build a trace over two real L proofs
at the measured unit 4650 shape. Measure first the unknown heights of AIR 3
(expression rows for the **link VK DAG**), AIR 13 (InteractionsFolding),
AIR 17 (distinct Poseidon2 inputs) and AIR 16 (transcript). Record *all* live
and padded heights, actual
widths per commitment, sum of slots times lifted heights, number of distinct
Poseidon2 inputs, peak memory and time. Repeat over two actual J0 proofs and
over two J proofs of unequal depths, including depths 1 and 2 in both orders.
Check the internal 512 stacked-column cap, the LogUp bound and the 524,288-row
**padded-height** cap independently. Two links leave 228,840 live rows of
margin in FinalPolyQueryEval and zero margin after padding. Section 10.6 measured 100.01172 bits for L. Section 10.4
measured 100.11 bits for its pass-through join. Section 10.8 measures 100.10797 bits for both production join keys. None of the calculated heights requires a preset
change. If a measured shape exceeds a limit, report the AIR, height and
offending bound, reduce shape-dependent work where feasible, otherwise increase
only the limiting parameter(s), run the backend calculator, and publish the
first compatible configuration reaching ≥100 bits on both actual keys. Repeat
the fixed-point and trace checks, since changing a child's parameters changes
the parent trace. Arity stays two.

**Calculated fallback for a height overflow.** If the measured bottleneck
requires 524,289–1,048,576 rows and the other bounds fit, the smallest
power-of-two height increase is one bit. Keep l_skip=2 and increase n_stack
from 17 to 18 on both join keys. With all other preset parameters fixed,
the first OOD term would be 99.98371 bits, below target. Use
`ListDecoding { m: 1 }` in place of m=2. Keep log_blowup=3, w_stack=512,
folding/mu/query grinding 18/20/20, folding factor 16, degree cap 4 and the
SDK final log-length cap 10. Recompute LogUp grinding with the SDK (18 bits).
Evaluating the pinned calculator's reference formulas at the preset limits
(50 AIRs, 2,000 columns, 1,000 constraints, 100 slots per AIR, maximum log
height 20, n_logup bound 29) gives **100.52238 bits**. The limiting term is
the first query/γ shift. The LogUp and first OOD terms give 100.63552 and
101.45764 bits. As a cross-check the same calculation at the original preset
gives 100.10797 bits. Both 99.98371 and 100.52238 are bounds computed from the preset limits.
The backend’s calculate_from_vk uses the generated key’s actual column total
and per-AIR counts. Section 10.8 records the B2 result at the original preset.

The fallback's internal queries become (88,34,21) with 256 final coefficients.
Two such children cost 76,456 final-query rows, padded to 131,072. Leaf queries
stay fixed. Even two 2,048-stacked-column leaf children with two partitions each
have at most 514 initial chunks combined, hence at most 970,432 initial-opening
rows. Re-run `check_param_compatibility`, the full shape census and
`calculate_from_vk` for each regenerated key before using the new pins.
This fallback is conditional on height being the exceeded limit.
[Soundness calculator](https://github.com/openvm-org/stark-backend/blob/a6b4761ad9a098f3a166740d22ad60b96400cd65/crates/stark-backend/src/soundness/calculator.rs)

#### Negative cases and external interfaces

**Argued soundness under section 10.5's structured binding assumption and
recursive STARK soundness.** Interpret coverage against any well-formed context
tree with root C. Link needs to authenticate only its import branches, and join
can start weakening at any child context digest. Composing those openings gives
each actual import a path from its tagged leaf to C. At closure the constructed
subject supplies the well-formed tree. The inductive witness is the original
verified batch and concrete paths from all its typed, strictly lower import
leaves, even when an intermediate
context has only been supplied as a digest. A zero-import batch carries an
empty list of paths and satisfies coverage under every context.

This qualification matters for a completely free C_i. Given the known inner
digest of an honest NODE, append any eight output limbs and invert the
width-16 permutation. The two halves Y,W of the inverse satisfy P(Y,W)=inner.
A zero-import link can advertise Y and take W as a sibling. The join relation
accepts that opening. It proves coverage but does not establish that Y alone
identifies a genuine subtree of the honest tree. When coverage needs an import,
the composed opening must start at its typed LEAF(t,core). The section 10.5
structured binding assumption applies to that complete path against the
constructed subject. The native conclusion requires no stronger binding for
two freely chosen halves.

| Attempt | Enforcing constraint or valid outcome |
|---|---|
| Verify a proof under an unlisted K, L, J0 or J | Verified child-indexed pre-hash, actual cache matched to its profile, full-pair propagation and native trusted VK/pins. Selecting a different same-shape DAG while retaining a pinned pre-hash fails the cache comparison. |
| A link reports a pinned K pair while carrying another K cache | AIR 0's sole cache receive at that link's (i,3,0,0) requires all eight actual limbs equal its advertised K.cache. Changing both values passes that local equality but fails the propagated root pin. |
| Drop one subject leaf, insert an unproved one, or treat a missing child as present | The indexed receives bind each subject. On the left row authenticated next.v=1 gates both tagged NODE compressions. With next.v=0 the eight unary equalities bind S to the verified left subject. A competing tree at the same S needs a failure of typed binding. |
| Claim the sibling supplies an equal- or higher-stratum import | B1's checked 24-bit equation s=t+1+gap and typed LEAF(t,core) opening fail for that witness. B2 offers no second way to discharge an import. Another occurrence with a genuinely lower stratum is a valid witness. |
| Two batches export at x,y and need each other's exports to close | The proposed cycle would require x<y and y<x in ordinary integers. Selecting alternate lower occurrences leads to a strictly descending chain and cannot close the cycle without independent coverage. |
| Weaken to a different parent context or use one path twice | AIR 1 demands its own C and child Y, indexed by the slot. AIR 43's rank-one row ends at that same C. Unit balances and decreasing bounded ranks prohibit sharing one provision across demands. |
| Hide a verified child or its obligations behind EMPTY | Its PV continuation messages would have no receiver. Even a present child with an EMPTY subject must verify and pass its context check. Omitting a batch entirely proves only the resulting subject. B3 compares it with the caller's expected root and theorem path. |
| Join the same batch twice | Accepted with two verified occurrences and S=N(X,X). Both copies have the same witness, as allowed by set semantics in 7.1 and decision 54. A caller expecting N(X,Y) for a distinct Y rejects that root. |
| Alter layer flag or depth to reinterpret a child, or propagate only the first child's pins | AIR 0 reads every indexed limb. Its profiles, exact maximum and common flag select both cache and pre-hash on every row. Every inherited pair equals the corresponding public pair. Native verification selects only the trusted VK for the output profile. |
| Give padding a nonzero interaction | Every join multiplicity is a constrained row bit or the product of the left-row and right-presence bits. Activating a child, leaf, path or branch adds an indexed or ranked obligation. Even the mandatory absent-right row issues no request. |

**Specified planner and native interfaces.** B3 supplies ordered verified child
proofs of a common kind, their complete VK/cache data, the proposed context C
and either equality or the bottom-up sibling digests and direction bits for
each child context. It computes the tagged subjects, AIR rows and the depth
maximum from those inputs. Within a batch keep the section 10.5 export order
and largest-power-of-two split. Between batches, take each complete batch
subject as one input regardless of its number of leaves. For a deterministic
from-scratch plan, split an ordered list of batch roots after the largest power
of two strictly below its **batch count**, recursively combine the two parts,
and use pass-through unary lifts to align unlike keys before combining.
For a singleton final plan link against R=S_0 and issue one J0. Batches [a]
and [b,c] give N(a,N(b,c)). Three singleton batches give N(N(a,b),c), with
one unary lift of c that adds no level to its theorem path. A present
zero-export batch supplies its typed empty subject at its actual position.
In particular N(X,E) can arise from two proved batches. The proof index and
PV receives distinguish a present E from a missing right slot.

B3 computes R from the ordered subjects before placing lifts. B4 takes its
two supplied subject trees intact: R=N(M,D) for extension and R=N(X,Y) for
merge, including unlike proof kinds. A lift can keep an old closed context
or weaken it by its one-step opening into R. Subsequent nodes use equality
or the remaining suffix. Section 7.5 gives exact proof counts and the boundary
condition for equality with a flat from-scratch root. Retain the original
strata and all import checks. Check the 256-level cap per suffix and depth
at most 255 for every child; a terminal depth-256 root cannot be reused.

Native B3 accepts only the exact two PV vectors of lengths 66 and 16 at
indices 0 and 1, with zero PV limbs elsewhere. Require exactly one actual
cached digest at AIR 3, index 0. Select a locally generated root VK for this
profile. Using that local VK authenticates the root pre-hash. Verify the
proof under that local VK and compare complete pairs (16 limbs each) with
the independently generated pins listed below. Require each unset slot to
equal 16 zeroes and S=C=the supplied expected R. Reject absent or malformed
entries. A root cannot be L.

| Root VK | (flag,D) | Compare pairs to trusted pins | Unset | Compare actual root cache with |
|---|---|---|---|---|
| J0 | (1,0) | K,L | J0,J | L.cache |
| J | (2,1) | K,L,J0 | J | J0.cache |
| J | (2,2…256) | K,L,J0,J | none | J.cache |

For a theorem, recompute its named address and interface digest, comparing
the address with the requested address when supplied. Derive both from the
kernel-level statement and the transitively referenced definitions with
`vlean-hash`. Check each axiom address against the user's accepted axioms
and hash the canonical sorted, duplicate-free list per section 6.4. Compute
the section 10.5 core and LEAF with the supplied 24-bit stratum, fold the
ordered, directed NODE path and compare to the same verified R. The final
theorem path can concatenate many branches. The 256 bound counts one circuit
opening, not the length of a native theorem path. Decision 38 remains open
under the existing row 52 assumption.

**Open points and proposals of this specification.** Use the batch-count split
and minimal lifts above as the planner convention. Coverage itself permits any
ordered join shape. Use a mandatory left slot, a two-row statement with a
split intermediate digest, negative Path indices, one-hot child profiles and
an eight-bit gap. Retain B1’s key and use two optional zero tables to
keep the stock index encoder width equal across the join keys. Depth 256
is terminal, following the stock child byte bound and spike root check.
Section 10.8 records the production fixed point, VK-specific bits and measured trace and memory margins. The assessment of typed paths with free
siblings remains section 14 question 20.

**Review record.** Claude Opus 5.5 reviewed the outline before the AIR tables.
It called for a production fixed-point check, one actual-cache receive per
child, per-row handling of shallow and deep J pairs, an exact maximum over
present children, and an anchored two-slot statement. The profile table,
AIRs 0–1 and native root checks implement these conditions. Its workflow
objection led to decision 65. Section 7.5 now counts the unary proofs and
preserves the existing subjects through each lift.

The independent negative review of the earlier binary-hash layout found no accepted
false coverage statement under the assumptions above. It requested details
on workflows and root profiles, fixed-point rejection, padding, Path indices,
split receives and strict descent in child depth. The present layout gates
every AIR 0 receive on validity and uses one AIR 1 receive per limb.
Section 7 gives the workflow costs and the depth-specific native table gives
the allowed root keys for the summary in section 10.2. An independent
arithmetic review corrected the slot subtotal in AIR 1
and the scope of the stock subtotal, and identified the degree-four and
cached-height assumptions in the size estimates.
The final review checked the free-context example and import-path invariant,
and independently reproduced the fallback bounds of 99.98371 and 100.52238
bits and its two-child query heights from the pinned reference formulas. These
reviews predate decision 65 and the 45-AIR join inventory.

The Opus 5.5 review of decision 65 found no accepted tree that adds or loses
a subject leaf through a unary lift. It checked the proof-indexed receives,
complementary copy and hash gates, present empty batches, context suffixes,
proof counts, 45-AIR encoder threshold and revised fit arithmetic. Its two
required corrections updated the singleton planner instruction in section
10.5 and the frame and inventory descriptions in sections 10.2 and 10.5.
The recursive-key check now has a distinct name, this record identifies the
earlier receive layout, and checklist item 18 includes the proposed
subject-mismatch and present-zero-table fixtures.

### 10.8 Join implementation and Init measurements

**Measured keys.** The production key generator built J0 over the 46-AIR L,
J over J0 and a second recursive key over J. The serialized recursive VKs
matched byte for byte, including the pre-hash. J0 and J also matched on the
ordered AIR frame and height constraints of section 10.7. All four layer
pre-hashes were distinct. Both keys use the SDK internal 100-bit preset with
two proof slots, l_skip=2, n_stack=17, w_stack=512, log_blowup=3 and list
decoding m=2. The backend calculator gives 100.10797271072457 bits for each
key. WHIR limits the result. LogUp gives 100.898368 bits and WHIR
out-of-domain sampling gives 100.983706 bits. Key generation checks both
inventories and rejects a mismatched rebuild or frame before enabling
self-recursion. [Key generator](crates/vlean-join/src/lib.rs)

Each key has 45 of 50 AIRs, 1,704 of 2,000 columns, 599 interaction slots
and 2,491 scalar constraints. The maximum is 78 slots and 282 constraints
per table. The registered AIR, column and interaction totals match the
section 10.7 estimates. The statement AIRs have maximum degree three.
The shared path has five interactions and 13 scalar constraints.

**Measured two-child fit.** The input was a fresh certificate for Init unit
4650 with 303 import occurrences and one export. Both links verified the same
201-AIR K proof and opened imports at depth 20. Their export strata were
1 and 2. Each link used 20 common and two cached stacked columns. The
following entries are live or reserved rows followed by padded height.
AIR 3 counts the committed child DAG once per parent. AIR 17 counts distinct
states with nonzero permutation or compression multiplicity.

| Children | Expression DAG | Interactions folding | Transcript | Poseidon2 | Final polynomial queries |
|---|---:|---:|---:|---:|---:|
| L, L | 24,251 / 32,768 | 9,774 / 16,384 | 6,658 / 8,192 | 47,606 / 65,536 | 295,448 / 524,288 |
| J0 binary, J0 unary | 21,571 / 32,768 | 8,992 / 16,384 | 5,685 / 8,192 | 40,484 / 65,536 | 32,328 / 32,768 |
| J depths 1, 1 | 21,541 / 32,768 | 8,992 / 16,384 | 5,494 / 8,192 | 30,582 / 32,768 | 32,328 / 32,768 |
| J depths 1, 2 | 21,541 / 32,768 | 8,992 / 16,384 | 5,563 / 8,192 | 31,844 / 32,768 | 32,328 / 32,768 |
| J depths 2, 1 | 21,541 / 32,768 | 8,992 / 16,384 | 5,563 / 8,192 | 31,844 / 32,768 | 32,328 / 32,768 |

The two-link query trace has zero padded height margin. It depends on the
child preset and arity. The other trace sizes depend on the key and the
proofs. For example, the J0 pair used 198 multilinear rows, 43 EqNs rows,
25,757 Eq3b rows, 5,064 ConstraintsFolding rows, 45 GKR layer rows and
484 GKR layer sumcheck rows. The conditional estimates in section 10.7 use
two equal child shapes. The extra measurements below use the actual child
heights. [Full per-AIR census, pins and security terms](docs/reports/join-fit-init.json)

| Output and children | Common + cached columns | Lifted interaction sum | Prove seconds | Scope peak bytes | Proof bytes |
|---|---:|---:|---:|---:|---:|
| J0, L + L | 97 + 1 | 4,995,380 | 28.432 | 3,926,937,600 | 614,282 |
| J0, unary L | 50 + 1 | 2,924,080 | 17.693 | 2,062,835,712 | 407,786 |
| J, unary J0 | 28 + 1 | 1,653,900 | 11.191 | 1,205,882,880 | 310,378 |
| J, J0 + J0 | 55 + 1 | 2,434,540 | 16.371 | 2,289,807,360 | 429,466 |
| J, depths 1 + 1 | 33 + 1 | 2,176,492 | 14.659 | 1,556,488,192 | 333,290 |
| J, depths 1 + 2 | 33 + 1 | 2,156,012 | 14.978 | 1,548,656,640 | 333,290 |
| J, depths 2 + 1 | 33 + 1 | 2,156,012 | 14.674 | 1,544,073,216 | 333,290 |
| J0, 256-level suffix on each L | 97 + 1 | 4,997,920 | 28.587 | 3,928,375,296 | 614,282 |
| J, depths 2 + 2 | 24 + 1 | 2,123,244 | 12.920 | 1,400,762,368 | 293,978 |
| J, unary depth 1 | 28 + 1 | 1,643,660 | 12.655 | 1,201,938,432 | 310,378 |

The longest suffix fixture issued 512 path rows and 1,024 path compression
requests. Both children started at the same context and used the same sibling
values under different slot indices. Poseidon2 had 48,118 distinct states
and padded to 65,536. The depth 2 + 2 fixture repeated one child proof and
had 14,825 distinct states. Load average was recorded for these last three
runs. It was unavailable for the first seven.

Each line is one release-mode CPU run. Prove time covers the backend prove
call including device-key transport. Scope peak covers key generation, native
child verification, trace construction, the proof and native output verification.
Each process ran with eight Rayon threads, a 10 GiB cgroup, and zero swap.
The trace census was written before proving. Width, padded height and lifted
LogUp sum are separate checks. The LogUp sum must be strictly below
2,013,265,921. Wider step 14 batches require their own trace census.

**Closure and workflow counts.** Four real Init batches exported the Eq block
members Eq, Eq.refl and Eq.rec, then rfl, Eq.symm and Eq.trans. Their strata
were 0 through 3. They exported 3, 1, 1 and 1 cores and imported 0, 2, 4 and 3
occurrences respectively. Each nonempty import list used the exact earlier core and
its path in the final tree. Four K proofs, four links, two J0s and one J gave
11 proofs. The native root check required both digests to equal the independently
hashed ordered root. The tests also check one or two weakening paths, unary
pass-through in all three transitions, unequal depths in both orders, both
reserved tables present and absent, and a present empty right batch yielding
NODE(X,EMPTY). A closed J0 can be a root. A link, a lift supplied with the
wrong expected digest, and an open J0 fail the root check.
[Native tree test](crates/vlean-join/tests/tree.rs)

For N batches the section 7.5 plan takes 3N−1+U new proofs. U=1 for N=1
and U=0 for N=2. For N≥3 and residues 0,1,2,3 modulo four the values are
0,2,1,1. A one-batch extension of a J0 or J root takes four or five new
proofs respectively. Merging equal kinds takes one binary join and merging
J0 with J takes one lift and one binary join. These counts follow from the
planner rule. Only the four-batch workflow above was run end to end.

**Single-deletion coverage.** The test evaluates the generated DAG on a row,
its successor and public values. Independent equations use the serialized
layouts of section 10.7. The test compares the multiset of nonzero scalar
residuals and the complete signed bus messages, including the bus index and
count weight. It deletes one scalar index or one registered interaction at
a time and repeats the comparison. Four deterministic field probes exercise
first, last and transition gates. A zero residual or zero count at a probe
cannot detect a deletion. Across J0 and J the test detected all
2 × (228 + 96) = 648 deletions. The 228 include 13 shared path equations and
one zero assertion at each reserved position. All 96 interaction deletions
had semantic coverage. Zero checks relied solely on an inventory or a
redundancy exemption. This experiment tests emitted equations and messages
individually. The separate negative fixtures below isolate row failures,
range-provider failures and mismatched messages at legal row shapes.
[Field oracle and negative fixtures](crates/vlean-join/src/tests.rs)

| AIR | Scalar constraints tested by single_deletion_audit | Count |
|---|---|---:|
| 0 | Boolean v, l, j, u and h. Padding inverse zero. | 6 |
| 0 | First validity and index, prefix, successor index and binary live index | 5 |
| 0 | Child flag equation, d=0 on l+j, d=1 on u, inverse equation, common live flag | 5 |
| 0 | VK flag, l gate, parent depth on l and j | 4 |
| 0 | Eight boolean gap bits, gap sum and both first-row maximum tests | 11 |
| 0 | Copy K, L, J0 and J on their respective gates, 16 limbs each | 64 |
| 0 | Zero child L, J0 and J on their respective gates | 48 |
| 0 | Zero parent J0 and J on their respective gates | 32 |
| 1 | Boolean a, b, v, w and a+b | 5 |
| 1 | First a and b, successor a and b, last a | 5 |
| 1 | Mandatory left, validity off the two slots, weakening implies validity, zero unused k | 4 |
| 1 | Direct context, absent right X and unary subject, eight limbs each | 24 |
| 42, 44 | z=0 at each position | 2 |
| 43 | Boolean more, last and their sum, live direction, last rank, eight final endpoint limbs | 13 |

| AIR | Signed interaction tested by single_deletion_audit | Slots |
|---|---|---:|
| 0 | Receive every indexed AIR 0 PV on v | 66 |
| 0 | Child depth byte, selected actual cache, selected pre-hash and consistency provision | 4 |
| 1 | Receive every indexed AIR 1 PV on v | 16 |
| 1 | Consistency, path-length byte, slot-specific path, ordered compression and tagged compression | 5 |
| 43 | Continuing byte, current and next Path, ordered and tagged compressions | 5 |

| Negative fixture | Intended rejection |
|---|---|
| Unlisted verified key or mismatched advertised child cache | The signed pre-hash or AIR 3 cache tuple differs in the changed limb. Both proof indices and all four child profiles are tested. A changed trusted pin also fails native closure. |
| Drop a leaf or insert an unproved one | Only the tagged compression output disagrees with the independent Poseidon2 evaluation. |
| Change a unary subject | One of eight copy equations fails. The binary compression counts are zero. |
| Use an equal or higher sibling stratum, or close a two-batch import cycle | The actual link VK's import row satisfies the field subtraction. The range provider has no byte for the wrapped gap. At least one directed edge in each cycle fails. |
| Change weakening endpoint, rank or slot, or share one provision | A locally consistent path provision differs from the statement demand at C, rank or negative proof-slot index. |
| Right child without left, swapped rows, third live row | Mandatory-left validity, physical placement, or binary live index fails. The third row would issue 66 extra indexed PV messages. |
| Exchange child profiles, understate depth, set an unused slot | The row's flag equation, depth-gap equation or a gated zero equality fails. |
| Child depths 255, 256 and 257 | 255 gives legal parent depth 256. At 256 and 257 the child byte request is outside the range table. A native root above 256 fails its profile check. |
| Link, open join, wrong expected root, wrong actual cache or root pin | Native layout/profile, closure, cache, or pinned VK/pair comparison rejects before returning success. |

**Deviations from 10.7.** Equalities with identical operands under disjoint
one-hot profiles use the sum of their selectors. This produces nine 16-limb
families for copy and zero and enforces each profile separately. Native
verification checks the public profile, trusted pins, actual cache and closure
before the STARK call. Success still requires that call under the selected
locally generated VK. Neither choice changes the public statement. The
implementation uses the original arity and internal parameters.

**Review.** Claude Opus 5.5 compared the AIRs, cache chain, depth maximum and
native profiles against section 10.7 and found no missing condition or
accepted out-of-profile root. Its API observations led to taking generated
join keys at the root and providing a helper that commits each pin with its
parent engine. Its measurement review checked the frame fields, all live-row
selectors, stacked widths, lifted bounds and security calculation. It requested
weakening and additional depth measurements. The two link subjects differ
because their export strata differ. Child depth 255 was exercised at the AIR
boundary. An end-to-end chain of 255 recursive proofs was outside the measured
sample. The native boundary test supplies depths 255 and 256 on an otherwise
closed deep profile and reaches STARK rejection of the altered public values.
Depth 257 fails the native profile check.

**Reproduction.** Use the section 10.6 unit-4650 certificate and real_fit
kernel command. Use a fresh 10 GiB scope with swap disabled for each stage
below, check available memory before entering it, and set eight Rayon threads
and at most eight Cargo jobs. Use release mode with debug information
disabled. Run the ignored link measurement twice with VLEAN_LINK_STRATUM set
to 1 and 2 and VLEAN_LINK_PROOF pointing to distinct output files. Give both
runs the same K proof and certificate. The measure example takes an output
prefix followed by one or two child proof files. Pass the two link files to
produce j0. Pass the first link alone to produce lift0 and pass lift0 alone
to produce lift1. Use (j0, lift0) for j1, (j1, lift1) for j2, then (j1, j2)
and (j2, j1) for the two mixed orders. VLEAN_WEAKEN_LEVELS=256 selects the
maximum-length suffix fixture. The keys example emits the four pin pairs and
per-key calculator terms. The JSON records SHA-256 hashes of the measured
proofs. [Measurement driver](crates/vlean-join/examples/measure.rs)

**Workspace acceptance.** The release workspace run passed 341 tests with
zero failures. Cargo skipped the data-dependent link measurement by default.
The two explicit runs of that measurement produced the unit 4650 link proofs
used above. The workspace format check and release Clippy check passed.

### 10.9 Link and join for the accumulator of section 7 (requirements)

Status: requirements derived from section 7 by the drafting agent on 2026-11-19 (Appendix A
row 73). Sections 10.10 and 10.11 specify the column-level layouts and record their
independent review. **B1 status correction, 2026-11-19.** Section 10.12 records the implemented
link and generated key. The join remains open in B2 (Appendix E).
Sizes below are the preliminary requirements estimates. For budgeting, the reviewed
layouts give 1,958 columns for L (42 spare) and 1,834 for each join key.

**What carries over unchanged from sections 10.1 to 10.8.** The four circuits K, L (link),
J0 (join over links) and J (recursive join); the leaf preset for L and the internal preset
for J0 and J; arity two; the public values of AIR 0 and its key logic (section 10.7, AIR 0),
with the depth changed as described below; the authentication of every child's actual
cached commitment and pre-hash; the
recursive-key fixed point; the rule that both children of a join have the same kind, with a
unary join as the lift from L to J0 and from J0 to J; the native checks of flag, depth, key
pairs and actual cache. A final proof is a join proof.

**No depth counter (user, 2026-11-19, Appendix A row 74).** Proofs compose without any bound
on the number of joins above a link: this is unbounded proof-carrying data. The join of
section 10.7 inherited from OpenVM a `recursion_depth` public value that grows by one per
join and is capped at 256. Nothing in the soundness argument counts levels. The key logic
uses the depth only to tell three cases apart: a child that is a link or a join over links
(0), a recursive join whose children are joins over links (1), and a recursive join whose
children are recursive joins (2 or more). Drafting choice: the limb at offset 49 keeps its
place and saturates. J0 outputs 0. J outputs 1 when its children are J0 proofs and 2 when
they are J proofs, whatever their depths. The gap bits, the range check of the child depth
and the maximum over the children of section 10.7 are removed. The native verifier accepts
a J0 proof with depth 0 and a J proof with depth 1 or 2. This keeps the 66-limb layout and
the stock AIR 0 of the link.

**Hashes.** With P, H(k) and Z as in section 10.5:

| Quantity | Formula |
|---|---|
| core | P(P(P(H(81), address), info), axiom_set_digest) |
| leaf | P(H(82), core) |
| accumulator node | P(P(H(83), left), right) |
| `E` | P(H(84), Z) |
| K's `imports` | A[0] = H(87,u), A[i+1] = P(A[i], a[i]), output A[u] for u>0 and P(H(87,0),Z) for u=0 |
| K's `exports` | empty P(H(86), Z), singleton core, branch P(P(H(85), left), right) |

**Public values of the statement AIR (AIR 1) in L, J0 and J.**

| Offsets | Field | Limbs |
|---|---|---:|
| 0–7 | `before` | 8 |
| 8–15 | `after` | 8 |

**Link must check** (rule Link of section 7.3):

1. One K proof verifies under the K key, authenticated as in section 10.5. Its two public
   digests are received from the verifier sub-circuit.
2. The import occurrences fold to K's `imports` with their checked count, as above.
3. For every import occurrence, exactly one typed opening of 0 to 256 levels takes
   `leaf(core)`, for the same core that enters the fold of step 2, to `before`.
4. For every export occurrence, the three `CORE` compressions are opened from the address, info and axiom-set digest, and the canonical tree X over the export leaves
   is built in step with K's export tree, so that X has exactly K's export occurrences in
   K's order. X is `E` when there are none.
5. One anchor: a digest d and a path of 0 to 256 levels. Folding d along it gives `before`.
   Folding d′ along the same siblings and directions gives `after`, where d′ = node(d, X) in
   the append form and d′ = X in the fill form. A boolean selects the form. The fill form
   does not constrain d (section 7.3).

Against the link of section 10.5 this removes the stratum of the batch, the stratum and the
two three-byte range checks of every import, and the stratum in the leaf header and in the
tree messages. It adds the anchor.

**Join must check.** A join has one or two verified children of the same kind and one mode.

| Mode | Children | Checks | Output |
|---|---|---|---|
| Replace, two children | left C → D, right A → B | a path of 0 to 256 levels folds A to D; the same path folds B to F | C → F |
| Replace, one child | A → B | a path of 0 to 256 levels folds A to some D and B to F | D → F |
| Rearrange | C → P | a tree of items; each item is `E` or a digest with a typed opening of 0 to 256 levels to P; inner nodes are `node`; the root of the tree is Q | C → Q |

With zero levels the two-child Replace compares the left `after` with the right `before`,
and the one-child Replace copies both roots: this is the lift. Drafting choices: with two
children, proof index 0 is the tree being edited (C → D) and proof index 1 is the
replacement (A → B); with one child, it is at proof index 0 and is the replacement in
Replace and the statement C → P in Rearrange; Rearrange applies to the `after` root of a
single child; one mode per join.

Every root that a mode uses comes from a verified child: the statement AIR receives the 16
limbs of each present child's AIR 1 from the verifier sub-circuit, and which children are
present is fixed by the rows of AIR 0, as in section 10.7. A two-child mode with only one
verified proof, or a Rearrange over a root that no verified proof ends in, must not balance.
Otherwise a prover could take any A → B and claim the left statement `E` → A.

**Tables.** Estimates against the measured keys (46 AIRs and 1,861 columns for L, 45 AIRs and
1,704 columns for J0 and J, limits 50 and 2,000; sections 10.6 and 10.8).

| Table | Use | Status |
|---|---|---|
| Path levels (AIR 43) | import openings in L; item openings in Rearrange | exists; starts from any digest |
| Import leaves and fold (L, AIR 42) | steps 2 and 3 | exists; loses the stratum columns and six range checks per row |
| Export leaves and paired branches (L, AIRs 44 and 45) | step 4 | exist; lose the stratum |
| Double path | the anchor in L; Replace in J0 and J | new: one row per level with the sibling, a direction bit and two running digests, four compressions per level; about 80 columns |
| Item tree | Rearrange in J0 and J | new: like the paired branches with a free split, sizes strictly decreasing towards the items; about 60 columns |
| Statement (AIR 1) | modes and public roots | rewritten in L, J0 and J |

**B1 correction, 2026-11-19.** Use the reviewed per-key inventories of sections 10.10
and 10.11. Both join keys register the same indices. A table that a proof does not use contributes no trace. It still counts in
the key: in the AIR and column budgets and in the constraint DAG that the parent commits.
Both join keys register the same tables.

**Cost.** An import opening costs two compressions per level; section 10.6 measured 6,060
levels for 303 imports on a fixture with every path at depth 20, not on planner paths. The
anchor costs four compressions per level, for at most log2 of the batch count levels inside
the library plus the levels from the library's subtree to the root, and, in append form, two more for
node(d, X). Each accumulator node uses two compress-bus lookups, first absorbing its left child at H(83), then its right child. A batch's export tree costs about three compressions per
export for the accumulator (the leaf and one node of two compressions), besides the `CORE` opening and the mirror of K's own tree.
A Replace with an empty path costs no compression. A Rearrange costs two compressions per
opened level and per inner node.

**Native verifier.** As in section 10.7 (trusted layer key, flag, depth, the four key pairs
with unset slots zero, the proof's own actual cached commitment), with `before` equal to the
accepted before root and `after` equal to the expected root, followed by the theorem check
of section 7.6. The native path check has no length bound.

**Review items specific to these circuits** (also section 12, item 19): the same sibling and
direction columns feed both folds of a double path; every opening and every fold uses the
`node` tag; every root used by a mode is received from a verified child, and the number of
children matches the mode; every Rearrange item is either constrained equal to the constant
`E` or has exactly one opening demand to the child's `after` root; every import has exactly
one opening demand; path lengths are range-checked before they are counted down; all counts
are 0 or 1 with weight one; the output depth is 0, 1 or 2 as stated above and no proof
is rejected for the number of joins below it.

### 10.10 Link specification for section 7

The boundary equations below implement decision 83. In K the remaining
import count decreases on live rows and stays constant on padding.
Register 0–41 as required and the remaining AIRs as optional. Only AIRs 0 and 1 have PVs.
AIR 0 is the unchanged stock leaf verifier with the 71 columns, 70 interactions, exact
66-limb PV profile and K key authentication of section 10.5. AIR 2 is the unchanged
UnsetPvsAir. AIRs 3–41 are the unchanged verifier sub-circuit. Check at construction
that child AIRs 2 and 3 are required with eight PVs apiece, all other K AIRs have zero
PVs and K has no cached mains. The actual cache of L is authenticated by its parent.

**Conventions for L, J0 and J.** Uppercase digest variables occupy eight columns or PV
limbs. Equations on digests mean eight scalar equations. Root PVs of AIR 1 are
`V=before[0..8), W=after[8..16)` (offsets in its 16 limbs). P(x,y) denotes compression throughout the AIR equations. The before root in an AIR
equation is V. U reads three
little-endian bytes as in section 10.5. On a listed kind, gate each equality by that
kind, and each listed interaction by exactly its indicated selector. A partition of
kinds has one boolean equation per flag and one for their sum if there is more than
one. The sum is live. Zero kinds give padding. Unless specified below, local rows
have no first, transition or last constraints. Padding has zero counts and no payload
obligations. Trace generation uses zeros there. On live rows, each field named as
unused below is constrained zero on that kind.

| Operation | Message (flat, digest fields expanded in order) | Participants |
|---|---|---|
| End | V,I | L1 sends, L42 end receives |
| Tree | i,n,Kx,X | L1 and L45 send, L44 and L45 receive |
| Path | i,r,A,T | L42 or join44 starts, 43 receives and continues |
| Double | r,A,B,T,S | L1 or join1 starts, L46 or join42 receives and continues |
| Item | i,n,X,T | join1 starts, join44 receives and sends its two children |

**B1 clarification, 2026-11-19.** In each key let base be its verifier sub-circuit's
`sub.next_bus_idx()`. The stock `PvsAirConsistencyBus` uses base + 0. End, Path, Tree,
Double and Item have fixed offsets +1, +2, +3, +4 and +5 respectively in L, J0 and J.
Each key registers only its specified interactions and preserves the gaps. Send is a demand (+count), receive a provision (−count), both weight one.
The global interaction-height bound below the field order makes these integer multiset
equalities. The stock compress demand P(x,y)=z sends (x,y,z), byte(t) sends (t,8),
power(e,m) sends (e,m), each with positive count and weight one. The stock tables
supply these lookups with their existing weight-zero multiplicities. Child PV and
cache/pre-hash receives have negative count and weight one. On consistency, the
statement does a lookup of (i,0,has_verifier_pvs), weight one; AIR 0 supplies the stock
lookup provision with its fixed valid-row multiplicity and weight zero. These stock
interfaces retain the signs and weights of sections 10.5 and 10.7.

**L1, statement.** Columns v,b,inv,nbytes[3],append,k and six digests I,Kx,X,Dg,M,B.
Constrain v boolean, first v=1, transition next.v=0. There is no last condition.
Constrain b and append boolean, b(1−v)=append(1−v)=0. On v byte-check the three
nbytes and put n=U(nbytes). Require n·inv=b on v and n=inv=0 on v−b.
On v receive (0,2,j,I[j]) and (0,3,j,Kx[j]) for each j=0…7 on PublicValuesBus and
demand consistency (0,0,0). Together with AIR 0 this forces exactly one verified K
proof (check 1). Send End(V,I) on v. Send Tree(0,n,Kx,X) on b. On v−b require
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
**B5 clarification.** The link import and tree indices and the join item indices distinguish demands. They are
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
Tree(i,1,Kx,X). L45 has
columns v,i,e,m,nb[3],gap[3],slack[3],KL,KR,XL,XR,KI,XI,Kx,X. On boolean v
check the nine bytes and byte(23−e), look up power(e,m) and set n=U(nb).
**B1 clarification, 2026-11-19.** On v require U(gap)=n−m−1 and U(slack)=2m−n. Receive Tree(i,n,Kx,X) and send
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

**Trace construction.** **B1 clarification, 2026-11-19.** Section 10.12 describes the
in-memory link witness supplied by the planner. Start with the ordered occurrences for the actual child proof,
its exact VK and committed DAG. Recompute I,Kx,X and require the child PVs to match;
emit one import row per occurrence followed by end, paired export rows by the canonical
split, one path step per level and one done per start. Construct the anchor endpoints
bottom up. For joins construct rows from the indexed verified children, an item tree
in any traversal with interval indices, and the selected paths. In each key generate
all stock verifier requests as before. Append the full 16-limb input for *each* enabled
custom P lookup to poseidon2_compress_inputs, including duplicates, each byte value to
range_check_inputs and each requested exponent to power_check_inputs. Preserve all
stock permutation inputs; the stock generators deduplicate Poseidon states with counts
and increment range and power multiplicities as in section 10.5. Pad each present
trace to a power of two. Unused optional traces may be omitted or all-zero. Account
for one extra terminal row per path: the import paths need Σ(kᵢ+1) live rows,
and the anchor or a Replace needs k+1. Update the native leaf and node constructors
and check their vectors before using them for trace generation.

**Estimated L inventory.** A slot is one registered interaction, independent of its
count in a particular trace. Scalar equality counts include gated zeroes. Unchanged
rows in this estimate use the measured section 10.6 inventory (link-fit-init.json).

| Index | AIR | Columns | Slots | Scalar constraints |
|---:|---|---:|---:|---:|
| 0 | VerifierPvsAir | 71 | 70 | 218 |
| 1 | Link statement | 56 | 25 | 42 |
| 2 | UnsetPvsAir | 2 | 1 | 2 |
| 3 | SymbolicExpressionAir | 36 | 26 | 16 |
| 4 | FractionsFolderAir | 29 | 17 | 41 |
| 5 | UnivariateSumcheckAir | 24 | 14 | 46 |
| 6 | MultilinearSumcheckAir | 33 | 14 | 60 |
| 7 | EqNsAir | 41 | 10 | 65 |
| 8 | Eq3bAir | 25 | 3 | 65 |
| 9 | EqSharpUniAir | 17 | 5 | 48 |
| 10 | EqSharpUniReceiverAir | 17 | 3 | 25 |
| 11 | EqUniAir | 16 | 3 | 31 |
| 12 | ExpressionClaimAir | 32 | 7 | 68 |
| 13 | InteractionsFoldingAir | 37 | 13 | 94 |
| 14 | ConstraintsFoldingAir | 25 | 10 | 42 |
| 15 | EqNegAir | 40 | 8 | 83 |
| 16 | TranscriptAir | 44 | 17 | 84 |
| 17 | Poseidon2Air | 301 | 2 | 282 |
| 18 | MerkleVerifyAir | 38 | 6 | 22 |
| 19 | ProofShapeAir | 56 | 78 | 99 |
| 20 | PublicValuesAir | 8 | 4 | 18 |
| 21 | RangeCheckerAir | 2 | 1 | 3 |
| 22 | GkrInputAir | 26 | 19 | 19 |
| 23 | GkrLayerAir | 46 | 30 | 38 |
| 24 | GkrLayerSumcheckAir | 45 | 21 | 59 |
| 25 | GkrXiSamplerAir | 10 | 7 | 17 |
| 26 | OpeningClaimsAir | 63 | 22 | 98 |
| 27 | UnivariateRoundAir | 27 | 13 | 54 |
| 28 | SumcheckRoundsAir | 57 | 21 | 69 |
| 29 | StackingClaimsAir | 35 | 17 | 57 |
| 30 | EqBaseAir | 51 | 8 | 89 |
| 31 | EqBitsAir | 16 | 5 | 24 |
| 32 | WhirRoundAir | 47 | 31 | 30 |
| 33 | SumcheckAir | 38 | 19 | 47 |
| 34 | WhirQueryAir | 32 | 5 | 51 |
| 35 | InitialOpenedValuesAir | 89 | 13 | 145 |
| 36 | NonInitialOpenedValuesAir | 28 | 4 | 42 |
| 37 | WhirFoldingAir | 31 | 4 | 15 |
| 38 | FinalPolyMleEvalAir | 34 | 13 | 19 |
| 39 | FinalPolyQueryEvalAir | 45 | 5 | 120 |
| 40 | PowerCheckerAir | 4 | 2 | 5 |
| 41 | ExpBitsLenAir | 16 | 2 | 44 |
| 42 | Import | 44 | 4 | 56 |
| 43 | Path | 45 | 5 | 38 |
| 44 | Export leaf | 26 | 3 | 1 |
| 45 | Export branch | 77 | 18 | 3 |
| 46 | Double path | 76 | 7 | 62 |
| **Total** | **47 AIRs** | **1958** | **635** | **2656** |

The estimate leaves three of 50 AIRs and **42 of 2,000 columns (2.1%)**. It assumes
the measured K-dependent verifier widths and the listed layouts, with the direction
multiplexers in message expressions. A changed child frame or extra auxiliary columns
in the implementation can consume that margin. Count all generated VK widths,
including cached columns and registered optional AIRs. If L exceeds 2,000, identify
the excess by AIR and either reduce width (for example, stage the two folds on separate
rows with a constrained shared sibling and direction) or derive leaf parameters for
the actual key with the backend soundness calculator. Recheck constraints and buses
after any layout change, the ≥100-bit target, padded heights and stacked widths, and
regenerate and recheck the consuming join keys and pins. Smaller batches alone cannot
reduce the registered column total.
The largest stock AIR uses 78 slots and the largest constraint count is 282.
At key generation check every AIR against 100 slots and 1,000 constraints,
message widths ≤127, weights in {0,1}, custom degree ≤3 and stock degree ≤4.
The longest custom private message has 33 fields. Path selection is quadratic
in a message field; the backend checks message, count and gated row-equation
degrees separately. Check the actual VK calculator (≥100 bits), interaction-height
limits, leaf padded heights and stacked widths as in section 10.6. Counts here
do not measure proof height or VK-specific security.

**Standalone L verification (B1 test).** Verify with the trusted L VK and check its
pre-hash against the L pin. Require 47 PV vectors and 47 trace metadata entries,
the section 10.5 flag-0, depth-0 profile at AIR 0 (66 limbs, both K digests pinned,
all three future pairs zero), both expected roots at AIR 1 (16 limbs in V,W order),
and zero PV limbs elsewhere. Require exactly one actual cache, at AIR 3 index 0,
equal to the trusted K cache. Section 7.6 uses a join as the final proof.

**B1 negative tests.** Invalid witnesses the verifier must reject include a missing or
second K proof, a changed indexed K limb or cache, a nonzero initial A, an unabsorbed
occurrence, a wrong core on the opening side, a missing or duplicate opening, a wrong
before root, k=257 or a wrapped countdown, skipped end, detached path, export reorder
of distinct cores, extra export, wrong empty root, missing CORE opening, noncanonical
split and inconsistent Kx/X child intervals. Change the anchor sibling, direction or
rank on just one fold; swap before/after, falsify the append digest, and try to close
self-import or mutually dependent batches from E. Include positive zero-import,
zero-export, repeated-core, zero- and 256-level and fill-over-nonempty witnesses.
For both keys keep a known-answer node and an independent reference for its two
ordered calls. On a fixed fixture, apply question 22's old alternate-child construction
and check the two pairs now give different roots; substituting the old witness into a
path with the fixed root fails. This regression covers that construction only.

**Review result.** R2 independently checked all five link requirements, including the
shared import core, the complete CORE opening at every export leaf, ordered canonical splits
and both anchor folds. The bus, degree and row-count audit reproduced 1,958 columns,
635 slots and 2,656 scalar constraints. It found no missing constraint. The review
corrected the status in section 10.9, the optional L registrations in row 76, and
ambiguous field and padding descriptions. The final independent re-check at `1cc99f3`
confirmed the equations and totals. Fit of the actual generated key remains a B1 check.

### 10.11 Join specification for section 7

The historical measurements in this section use the pre-S1 keys. Section 10.18 gives the S1 pins and section 10.21 gives the G2 pins and registered budgets.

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
v·depthOut=j+2(u+h). These replace the inverse, all gap bits, the range lookup and
maximum constraints. Mixed depths 1 and 2 at common flag 2 yield depthOut=2 in either order.

On v receive all 66 (i,0,k,child[k]) PV limbs, supply consistency (i,0,1),
receive the actual cached commitment at (i,3,0,0) and the verified pre-hash at i.
Use the cache and pre-hash expressions in section 10.7's selector table unchanged.
Explicitly their eight limbs are l·c.K.cache+j·c.L.cache+u·c.J0.cache+h·c.J.cache
and l·p.L.pre+j·p.J0.pre+(u+h)·p.J.pre. For each of the 16 pair limbs impose
the following gated equalities (c child, p public parent):

| Selector | Copy | Zero |
|---|---|---|
| v | p.K=c.K | |
| v−l | p.L=c.L | |
| u+h | p.J0=c.J0 | |
| h | p.J=c.J | |
| l | | c.L,p.J0 |
| l+j | | c.J0,p.J |
| v−h | | c.J |

Thus every child's actual cache, inherited pairs and pre-hash are tied to its own
index and profile. Start at the accepted native root, where the local VK, actual cache
and initialized pairs are pinned. At each verified child edge the parent's verifier
uses its authenticated DAG, receives the child's actual cache and pre-hash at that
child's index, and checks them against the selected pairs above. Copies pass the
authenticated pins down the edge, including the introduced cache half first checked
by the parent or at the root. Induct along the finite child derivation extracted under
section 5.3, down to J0, L and K. The saturated profile selects the key checks. A
J-to-J edge can have depth 2 at both ends.

**B5 clarification.** The native STARK check starts the induction with the locally selected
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

**Estimated J0 and J inventory (each key).** The rows shared with the existing
stock verifier use the measured section 10.8 counts (join-fit-init.json).

| Index | AIR | Columns | Slots | Scalar constraints |
|---:|---|---:|---:|---:|
| 0 | Key and depth | 71 | 69 | 160 |
| 1 | Join statement | 39 | 40 | 34 |
| 2 | UnsetPvsAir | 2 | 1 | 2 |
| 3 | SymbolicExpressionAir | 36 | 26 | 16 |
| 4 | FractionsFolderAir | 29 | 17 | 41 |
| 5 | UnivariateSumcheckAir | 24 | 14 | 46 |
| 6 | MultilinearSumcheckAir | 33 | 14 | 60 |
| 7 | EqNsAir | 41 | 10 | 65 |
| 8 | Eq3bAir | 25 | 3 | 65 |
| 9 | EqSharpUniAir | 17 | 5 | 48 |
| 10 | EqSharpUniReceiverAir | 17 | 3 | 25 |
| 11 | EqUniAir | 16 | 3 | 31 |
| 12 | ExpressionClaimAir | 32 | 7 | 68 |
| 13 | InteractionsFoldingAir | 37 | 13 | 94 |
| 14 | ConstraintsFoldingAir | 25 | 10 | 42 |
| 15 | EqNegAir | 40 | 8 | 83 |
| 16 | TranscriptAir | 44 | 17 | 84 |
| 17 | Poseidon2Air | 301 | 2 | 282 |
| 18 | MerkleVerifyAir | 38 | 6 | 22 |
| 19 | ProofShapeAir | 46 | 78 | 128 |
| 20 | PublicValuesAir | 8 | 4 | 18 |
| 21 | RangeCheckerAir | 2 | 1 | 3 |
| 22 | GkrInputAir | 26 | 19 | 19 |
| 23 | GkrLayerAir | 46 | 30 | 38 |
| 24 | GkrLayerSumcheckAir | 45 | 21 | 59 |
| 25 | GkrXiSamplerAir | 10 | 7 | 17 |
| 26 | OpeningClaimsAir | 63 | 22 | 98 |
| 27 | UnivariateRoundAir | 27 | 13 | 54 |
| 28 | SumcheckRoundsAir | 57 | 21 | 69 |
| 29 | StackingClaimsAir | 35 | 17 | 57 |
| 30 | EqBaseAir | 51 | 8 | 89 |
| 31 | EqBitsAir | 16 | 5 | 24 |
| 32 | WhirRoundAir | 46 | 31 | 28 |
| 33 | SumcheckAir | 38 | 19 | 47 |
| 34 | WhirQueryAir | 32 | 5 | 51 |
| 35 | InitialOpenedValuesAir | 89 | 13 | 145 |
| 36 | NonInitialOpenedValuesAir | 28 | 4 | 42 |
| 37 | WhirFoldingAir | 31 | 4 | 15 |
| 38 | FinalPolyMleEvalAir | 34 | 13 | 19 |
| 39 | FinalPolyQueryEvalAir | 45 | 5 | 120 |
| 40 | PowerCheckerAir | 4 | 2 | 5 |
| 41 | ExpBitsLenAir | 16 | 2 | 44 |
| 42 | Double path | 76 | 7 | 62 |
| 43 | Path | 45 | 5 | 38 |
| 44 | Item | 51 | 12 | 43 |
| **Total** | **45 AIRs** | **1834** | **636** | **2600** |

Each key fits 50 AIRs and 2,000 columns. Apply the same per-AIR slot, degree,
constraint, field and weight checks as for L. The 45-position join and 47-position L
both select the nine-column child index encoding of section 10.7. Positions 42 and
44 now hold actual optional tables. Both join keys use identical table order,
required flags, column and interaction layouts and the same key-AIR equations
with F specialized only as a scalar constant. Require the full section 10.7 frame
comparison at key generation (including rotations, degrees, cache at 3 only,
PV widths, constraint/interaction counts, preprocessed and height layouts, and
parameters). Rebuild J over its own VK, require byte-identical serialized VK
including pre-hash, and four distinct layer pre-hashes. Test under both child keys
and with mixed-depth children in either order. Check the actual VK calculator,
interaction budget, internal stacked width 512 and padded-height ceiling 2^19.
If measured heights or calculated bits fail, measure the limiting table and
reduce its work or adjust the limiting preset parameter and redo the calculator,
frame comparison and fixed point as in section 10.7 before enabling recursion.

**Native verification.** Require 45 PV vectors and trace metadata entries, exactly
66 and 16 limbs on AIRs 0 and 1 and zero PVs elsewhere. Use the trusted VK for
(flag,depthOut)=(1,0),(2,1),(2,2) only. **B5 clarification.** Using the corresponding locally generated VK authenticates the root pre-hash.
Require exactly one actual cache at AIR 3 index 0, equal to L,J0,J's trusted
cache respectively, with no caches elsewhere. Compare both halves of each
initialized pair to the trusted pins: K,L in every profile, additionally J0 for
flag 2 (equivalently depthOut ≥ 1 among the accepted profiles) and J for depthOut=2. Require zeros in every unset pair. Verify the STARK, compare
both statement roots with the accepted before and expected after and apply section
7.6, including the native theorem leaf and unlimited-length path. Accept E, a
recomputed complete assumption tree or closure through a verified proof from E
as specified there. L alone is accepted only in a standalone key/cache test.

**B2 negative tests.** For invalid witnesses the verifier must reject, use distinct
roots and asymmetric paths when swapping values or changing a mode, so the mutation
breaks the selected statement. Exercise B1's changed-node regression on both path AIRs
and item branches. Reject mismatched middle roots at zero levels, inconsistent
siblings or directions, a missing, extra or swapped child for a fixed statement,
altered before or after at either child index, an open item with a missing or
duplicate path, a false empty, a path to another child's root, a detached subtree,
a zero-size child or wrapped split, and an omitted root demand. Mutate each mode
bit, terminal equality, authenticated limb, initialized or unset pair, layer flag,
depth profile, actual cache or pre-hash at either proof index. Reject a substituted
DAG, a mismatched frame or rebuild, and a native root with wrong profile, assumptions,
theorem opening or expected output. Include passing singleton and duplicate items,
pruning, identity lift, nonempty unary Replace, optional tables present as zeros
or absent, mixed recursive child depths in both orders and a chain exceeding 256 joins.

**Review result.** R2 checked the three modes against indexed child PVs and arity,
one opening per opened item, shared double-path inputs, saturating profiles and all
live-row fields. It reproduced the inventory for each key and found no missing
constraint. Its authentication finding is resolved above by induction over extracted
child edges, including a depth-2 child of a depth-2 parent. The review also clarified
local names and silent padding. The final re-check at `1cc99f3` confirmed the depth-2
edge, mixed-depth children, mode arity and per-key totals. At B2, measure the initial openings and symbolic DAG
for the 47-AIR L child and compare the resulting J0 and J frames. With two leaf-preset
children the measured 295,448 final-query rows already pad to the 2^19 ceiling.

### 10.12 Link implementation and measurements (B1)

The historical measurements in this section use the pre-S1 keys. Section 10.18 gives the S1 pins and section 10.21 gives the G2 pins and registered budgets.

**Witness.** The planner supplies a `vlean_link::Boundary` alongside one K proof.
Its `before` and `anchor` fields are eight-limb digests. `anchor_path` is a slice of
`Level` records in order from the anchor to the before root. Each carries one sibling
digest and a `current_on_right` bit. `append` selects node(anchor, X) when true and
X when false. The link computes the after root. `imports` lists one `Opening` per
K occurrence, in fold order, with its core digest and its own leaf-to-before path.
`export_payloads` lists the ordered triples (address, info, axiom-set digest) in K export order.
The prover recomputes both K boundary digests and compares the indexed public values.
A zero-level opening contributes one terminal row. The single-path table can
also be registered by a join using the same bus offset and layout.

**Generated key.** The leaf preset met its original limits. The generated
inventory agreed with every row of the section 10.10 estimate. The test
compares each AIR's total width including cache, registered slots and scalar
equations with those estimates. It checks required and optional indices,
public-value counts, message widths, count weights and degree limits.
The longest custom private message has 33 fields. The largest stock AIRs have
78 slots and 282 equations respectively. The backend VK-specific calculator
returned **100.011720 bits** against the 100-bit target.

| AIR indices | Columns | Registered slots | Scalar equations |
|---|---:|---:|---:|
| 0 | 71 | 70 | 218 |
| 1 | 56 | 25 | 42 |
| 2–41 | 1,563 | 503 | 2,236 |
| 42 | 44 | 4 | 56 |
| 43 | 45 | 5 | 38 |
| 44 | 26 | 3 | 1 |
| 45 | 77 | 18 | 3 |
| 46 | 76 | 7 | 62 |
| Total (47 of 50 AIRs) | 1,958 of 2,000 | 635 | 2,656 |

**CPU measurement.** Init unit 25,900 (`List.findFinIdx?_eq_none_iff`) used the
retained certificate from section 11.16. The saved historical K proof failed the
independently regenerated pin check. We regenerated K under app(24) and proved
and verified its link. The link had 51 imports and one export. The fixture placed
every import at depth 20 and filled the root using an empty anchor path. AIR 42
used 52 live rows, AIR 43 used 1,071 (1,020 steps and 51 terminals), AIR 44 one,
AIR 45 zero and AIR 46 one. Padded heights for AIRs 42–46 were 64, 2,048, 1, 1
and 1. The maximum was the cached expression table at 262,144 rows.
The measured link had 30,102,604 padded cells and stacked width 13 common,
15 total. [Per-AIR inventory and trace heights](docs/reports/b1-link.json)

| Stage | Proving seconds | Scope peak bytes | Encoded proof bytes |
|---|---:|---:|---:|
| K | 36.19 | 2,477,096,960 | 513,034 |
| L, initial run | 26.54 | 3,987,374,080 | 474,162 |
| L, repeat at `f4b7cc7` | 30.09 | 3,787,792,384 | 474,162 |

The link AIRs and trace construction were committed at `25884ee`. This run
included the height and stacked-width checks committed in `d0006ae`. A repeat on the
clean implementation at `f4b7cc7` produced the same per-AIR inventory, trace heights,
stacked width, security estimate and encoded size. The repeat report is linked above. Timings cover the CPU prove call. Peaks cover each whole command, including key
and trace generation and native verification. Both runs shared the machine with other work. Planner-selected paths, larger batches, GPU proving and the new join
keys are unmeasured.

```sh
export CARGO_TARGET_DIR="$PWD/target" CARGO_BUILD_JOBS=8 RAYON_NUM_THREADS=8
scope() {
    free -h
    timeout 15m systemd-run --user --scope -p MemoryMax=10G -p MemorySwapMax=0 "$@"
}
cert="$PWD/target/step5-fit-certs/25900.bin"
scope cargo run --release -p vlean-spike --example real_fit -- kernel "$cert" target/b1-k
scope env VLEAN_LINK_CHILD="$PWD/target/b1-k" VLEAN_LINK_CERT="$cert" \
    VLEAN_LINK_PROOF="$PWD/target/b1-link.proof" VLEAN_LINK_REPORT="$PWD/target/b1-link.json" \
    cargo test --release -p vlean-link tests::measure_link -- --ignored --exact
```

**K pin.** The `vlean-join` example `keys` at `507786b` printed this cache commitment
and pre-hash in canonical BabyBear limbs, in order. The same command after the
link rewrite reproduced both arrays exactly.

```text
cache    [275264102, 488625363, 39642526, 1383566871, 1366253783, 1834163934, 1926291706, 355694493]
pre-hash [759949816, 127543777, 131902169, 1238353988, 1065106210, 1355980177, 279683713, 1495869908]
```

**Review.** The B1 worker used Claude Opus 5.5 for pair review. The worker did not commit those exchanges. The coordinator’s independent reviews cover the
[specification at `507786b`](docs/reports/reviews/b0-specification.md) and
[link at `4a05657`](docs/reports/reviews/b1-link.md). The single-deletion check compares
generated DAG residuals and signed interactions against a hand-written oracle on four
windows. Production wiring is exercised by real proofs. Before B2, the legacy join
statement and the shared path table used different node formulas.

**Acceptance.** At `f4b7cc7` the release workspace suite passed 374 tests with
five ignored and zero failures. The link suite passed 61 with the external-file
measurement ignored, and that measurement passed separately. The five Rust hash
tests passed. The independent Python checker agreed on all 136 fields of 78 cases.
Comparison with the starting vectors changed only the expected accumulator outputs.
Workspace formatting and release all-target Clippy with warnings denied passed.
Build jobs and Rayon threads were capped at eight, with one Rust test thread for
the link suite and two for the workspace. Proof runs used the 10 GiB scope above.

At the B1 commit four join tests retained the B2 ignore marker. `closed_init_tree` expects subject
and context public values. `mutually_importing_batches` and
`sibling_import_requires_strict_descent` assert the removed stratum ordering.
`legacy_path_single_deletion_audit` models the former path rows. The other
join deletion probes remain active and B1 audits the replacement path rows.

**Deviations from 10.10.** The implementation uses the specified equations, bus
offsets, layouts and preset. The B1 clarifications in sections 10.9 and 10.10
identify the fixed bus offsets, the live-row gates, the witness representation and
the authoritative estimates.

### 10.13 Join implementation and measurements (B2)

The historical measurements in this section use the pre-S1 keys. Section 10.18 gives the S1 pins and section 10.21 gives the G2 pins and registered budgets.

**Construction.** This completes the join left open at B1 in the status note of
section 10.9. J0 verifies the 47-AIR B1 link. J verifies J0 or J. AIR 0
receives each child's 66 metadata limbs, actual cache and pre-hash at its own
index. Its public depth is the common child flag. AIR 1 binds the two roots
of each verified statement and selects binary Replace, unary Replace or
Rearrange. AIR 42 checks both Replace folds along the same path. AIR 44 builds
the selected item tree, with one AIR 43 path per opened occurrence. Zero
levels still consume a terminal. The native closure check authenticates the
layer, cache, full pin profile and both roots. A theorem claim additionally
opens the theorem leaf at the same verified after root using its accepted
axiom list. The number of joins has no counter.

**Generated keys.** Both inventories agree row for row with section 10.11.
Each key uses 45 of 50 AIRs, 1,834 of 2,000 columns, 636 registered
interactions and 2,600 scalar constraints. The maxima are 78 slots and 282
scalar constraints per AIR. The frame comparison includes rotations, widths,
required flags, cache, PV and preprocessed layouts, interaction layouts,
degrees, constraint counts, height bounds and system parameters. Regenerating J
with J as its child reproduces the serialized VK including its pre-hash.
All four pre-hashes are distinct. K and L reproduce the B1 pins.
For a different K with the same frame, L's own pre-hash can stay identical.
K is bound by the kernel pair in the public values, checked natively at
the root and propagated and authenticated at every parent. The real
alternative-kernel check in section 10.15 exercises this distinction.

| VK-specific calculator term | Bits for J0 and J |
|---|---:|
| LogUp | 100.898368 |
| GKR sumcheck | 122.042600 |
| GKR batching | 123.627562 |
| Zerocheck | 116.898744 |
| Constraint batching | 112.640727 |
| Stacked reduction | 108.964856 |
| WHIR | 100.107973 |
| WHIR out-of-domain | 100.983706 |
| Total | 100.107973 |

**CPU measurements.** Four saved links cover the Eq block, rfl, Eq.symm and
Eq.trans from InitSelected. The release measurement binary used the production
join code at `aa7133a` and the measurement example at `66c24f5`.
Each stage verifies its children and output. Proving time includes transfer of
the proving key to the CPU backend. The scope peak covers the entire process,
including key and trace generation. The machine also ran other work.
The JSON contains each AIR's live or reserved rows and padded height, widths,
load average, proof sizes, the four pin pairs and the security terms.
[Full per-AIR census and key pins](docs/reports/b2-join.json)

| Proof | AIR 39 live / padded | Common + cached width | Lifted slots | Prove s | Peak bytes | Proof bytes |
|---|---:|---:|---:|---:|---:|---:|
| J0 over two links | 295,448 / 524,288 | 97 + 1 | 4,995,460 | 28.585 | 3,937,869,824 | 614,938 |
| L → J0 lift | 147,724 / 262,144 | 50 + 1 | 2,924,160 | 17.814 | 2,062,082,048 | 408,442 |
| J0 → J lift | 16,164 / 16,384 | 28 + 1 | 1,653,980 | 11.227 | 1,203,793,920 | 311,034 |
| J over two J0 | 32,328 / 32,768 | 55 + 1 | 2,434,620 | 16.745 | 2,296,012,800 | 430,122 |
| J over J depths 1, 2 | 32,328 / 32,768 | 33 + 1 | 2,176,572 | 13.917 | 1,548,423,168 | 333,946 |
| J over J depths 2, 1 | 32,328 / 32,768 | 33 + 1 | 2,176,572 | 14.507 | 1,546,809,344 | 333,946 |
| J0 unary Replace, 256 levels | 147,724 / 262,144 | 50 + 1 | 2,927,716 | 18.142 | 2,064,646,144 | 408,442 |
| J0 Rearrange, three items | 147,724 / 262,144 | 50 + 1 | 2,924,248 | 17.764 | 2,079,281,152 | 408,810 |

For two links, initial openings used 11,328 / 16,384 rows, Poseidon2 used
44,066 / 65,536. The symbolic expression tables used 24,821 records for L,
22,377 for J0 and 22,344 for J, each padded to 32,768. The count includes
unused-variable records in the committed trace. The
final-query table reaches the internal height ceiling of 2^19. The largest
measured stacked width was 98 of 512. The long path used 257 / 512 double
path rows. Rearrange opened the child root twice and used an empty item,
two branches, two single-path terminals and five live item rows padded to eight.
All measured cases fit the original parameters and exceeded 100 calculated
bits. Larger planner-selected batches, maximum-size item trees and GPU proving
remain unmeasured.

```sh
export CARGO_TARGET_DIR="$PWD/target" CARGO_BUILD_JOBS=8 RAYON_NUM_THREADS=8
scope() {
    free -h
    timeout 29m systemd-run --scope -q -p MemoryMax=10G -p MemorySwapMax=0 "$@"
}
scope cargo build --release -p vlean-join --examples
scope target/release/examples/keys
# The four indexed files are emitted by the real Init tree test.
scope env VLEAN_JOIN_FIXTURE_PREFIX="$PWD/target/b2-link" \
    cargo test --release -p vlean-join --test tree closed_init_tree -- --exact
out=target/b2-record
mkdir -p "$out"
measure() {
    local name=$1
    shift
    scope target/release/examples/measure "$out/$name" "$@"
}
measure left target/b2-link-{0,1}.proof
measure right target/b2-link-{2,3}.proof
measure lift0 target/b2-link-0.proof
measure lift1 "$out/lift0.proof"
measure binary "$out"/{left,right}.proof
measure jl "$out/left.proof"
measure jr "$out/right.proof"
measure dl "$out/jl.proof"
measure dr "$out/jr.proof"
measure mixed12 "$out"/{jl,dr}.proof
measure mixed21 "$out"/{dl,jr}.proof
VLEAN_REPLACE_LEVELS=256 measure long target/b2-link-0.proof
VLEAN_REARRANGE=1 measure rearrange target/b2-link-0.proof
scope env VLEAN_CHAIN_LIFTS=65 target/release/examples/measure "$out/chain65" "$out/lift1.proof"
scope env VLEAN_CHAIN_LIFTS=64 target/release/examples/measure "$out/chain129" "$out/chain65.proof"
scope env VLEAN_CHAIN_LIFTS=64 target/release/examples/measure "$out/chain193" "$out/chain129.proof"
scope env VLEAN_CHAIN_LIFTS=64 target/release/examples/measure "$out/chain257" "$out/chain193.proof"
```

**Single-deletion check.** On four deterministic pseudo-random windows for
each custom AIR the test compares the multisets of nonzero residuals and active
signed messages of the generated DAG and an independent hand-written oracle.
Messages include the production bus index, signed count, count weight and
payload. Removing one scalar index or one interaction is detected if the
multiset changes on any window. Both generated keys detect every deletion,
2 × (337 scalar constraints + 133 interactions) = 940. This checks
transcription against the oracle. The real-key proofs exercise composition
with the stock verifier and lookup tables.

**Proof tests.** The four-batch tree checks closure from E against independently
computed roots and opens Eq.trans at that root. A proof of the right half also
verifies against the complete left assumption tree or a prior proof from E.
Grouping the Eq block with Eq.symm makes it mutually dependent with the rfl
batch. Conditional links can chain in either order, and the native before-root
comparison rejects closure from E in both orders. Independent rfl and id links
from the same base M compose by editing the occurrence of M in node(M,A).
The result contains one M. **B3 clarification.** The expanded test checks both
conditional links and both cyclic join proofs under their backend keys. It verifies the
common-base composition and the unary two-level Replace under J0, and verifies a
binary two-level Replace with directions 1 then 0 against its complete before tree.
The 257-join chain uses the measure example, real proofs and a full native root check
after each empty-path unary lift of the same statement.

B2 factored the link anchor witness loop into the shared double-path generator in
commit `2851d5d`. On each accepted fixture of depth at most 256, the new precomputed
before fold equals the caller's checked before root. Both loops start at the same anchor
and replacement, request the same byte and four compressions at every level, write the
same columns, then write the same zero-filled terminal and pad. This accounts for
row equality including the zero-level fixture. The link AIRs and its key are unchanged.

The proof tests also cover duplicate
items, regrouping with E, pruning, both lifts, six consecutive saturated joins
and mixed depths in both orders.

**Review.** The B2 worker used Claude Opus 5.5 for pair reviews of the join,
fixtures and measurements. The exchanges were not committed as review records.
The coordinator’s [independent join review at `3dc21a2`](docs/reports/reviews/b2-join.md)
covers authenticated profiles, the native API and the distinction between producing
and verifying a proof. Section 10.17 records the resolutions.

**Deviations from 10.11.** The key layouts, checks and presets implement
section 10.11 as specified. The thirty-minute per-command limit changes
how the chain exceeding 256 joins is tested. Six consecutive saturated
lifts run in the ordinary suite. The longer chain runs as a release
measurement in segments, carrying the actual verified proof between processes
(Appendix A row 78). Each lift verifies the resulting STARK against the
trusted profile and E, compares the after root and requires depth two.
The first two segments used the example at `d383e93` and preserved the
after root read from the input proof. Starting at checkpoint 129 the example
at `1d42a3a` recomputes the expected after root from the three exported
Init cores for Eq, Eq.refl and Eq.rec. The report records the SHA-256 of
each input and output proof and the number of verified lifts per segment.

All 257 consecutive recursive lifts verified at depth two. Each row below
starts from the preceding proof. Seconds cover the prove-and-verify loop.
The systemd scope peak includes key generation. All scopes had zero swap.

| Cumulative lifts | Lifts in scope | Seconds | Peak bytes | Output proof bytes |
|---:|---:|---:|---:|---:|
| 65 | 65 | 1,194.77 | 1,482,067,968 | 267,354 |
| 129 | 64 | 1,000.23 | 1,274,904,576 | 267,354 |
| 193 | 64 | 1,036.43 | 1,291,534,336 | 267,354 |
| 257 | 64 | 788.41 | 1,276,563,456 | 267,354 |

**Acceptance.** With the final Rust sources at `1d42a3a`, the release
workspace suite passed 387 tests with zero failures and one ignored
external-data link measurement. B1 had 374 passed, zero failed and five
ignored. The separate link suite passed 64 with the same one ignored, and
the join suite passed all 17. The workspace scope took 24 min 47.395 s and
peaked at 4,789,239,808 bytes with zero swap. An earlier workspace invocation
sharing the machine with two proof runs reached its command time limit.
Both suites and the final workspace run used the 10 GiB scope above.
Build jobs and Rayon threads were capped at eight. The join suite used one
Rust test thread and the workspace used two. The workspace format check and
release all-target Clippy with warnings denied passed. The Python checker
matched all 136 fields in 78 hash vectors. The release keys example reproduced
all 32 K and L pin limbs in the saved B1 output.

### 10.14 Planner, pipeline and verifier: implementation and measurements (B3)

**Implementation.** `vlean-plan` reads the section 11.15 unit records and the
pinned export through `vlean-import`. The input universe consists of addressed
declarations of section 3.3. B3 packed consecutive simple declarations and gave
each inductive family a separate batch. S2 packs any mixture of admission units
that fit the budget, using the dependency order of section 7.8. Section 10.19
gives the current budget, its calibration and the measured effect on `Init`.
The historical B3 estimate for K in MiB was 1,700 + ceil(88 × (1,000,000 + 340 × rows) / 2²⁰).
The fixed part covers the small K working set measured below. Per-AIR padding and
the mix of rules determine actual usage. A swap-free cgroup enforces the budget
during certificate emission and K proving. Recursive stages use a 10 GiB limit.

Coverage records match the export-file unit index and display name. An unindexed
record can identify a unit by name when that spelling is unique in the export.
The planner materializes and replays selected certificates before producing
the roots. Singleton replay supplies implicit dependency edges for executable
plans. After packing, replay checks the exact boundary and actual resource fit.
Bisection preserves successful subgroups and checks their imports against
earlier exports or the base. Estimate mode uses the importer's syntactic edges
and measured singleton row counts. The manifest records the address, info and axiom bound of each base and assumed
entry. The consumer supplies its declaration interpretation independently. Artifact keys for certificates and K proofs
are the hex limbs of compress(import chain, K export root). Each staged output
is checked under local definitions and published by rename. A run lock protects
the plan and artifacts. The pipeline can recover the manifest from the durable
plan and validates each existing artifact on resume.

**Trust model.** The proof producer controls the plan, opening, manifest and
proof bytes. The consumer selects the expected root, supplies the kernel-level
export, names the allowed axioms and selects the before-root evidence.
`vlean-verify` hashes the selected statement and its address dependencies.
Its production dependencies exclude the importer, reference checker and planner.
The comparative interface test uses the importer as a dev dependency only.
Serde JSON's arbitrary-precision number feature is unified across the workspace
build so numeric Lean name components survive parsing exactly.

Join key generation constructs K from local circuit definitions, records its
pin and builds L, J0 and the recursive fixed point. The root check derives the
three recursive pins from those keys and identifies the allowed initialized
pairs from the layer and depth. The inspection API compares both limb arrays
of a supplied link's K pin with the recorded pair. The root check returns an
`AuthenticatedRoots` value with the accepted before basis and both checked
roots. Raw assumption triples and the opening trait on that token live under
`vlean_join::prehashed`. The default `check_prehashed_opening` requires unconditional
before evidence. Call `check_prehashed_opening_allow_assumptions` to accept an
opening conditional on a supplied before tree whose root differs from E. The theorem verifier
performs the export and allowlist checks itself and opens the verified after
root. Results include the axiom upper bound by name, the policy, the computed
statement digests, the conditional flag, the assumption-tree interpretation
and its recomputed triples. The result records the before basis, the SHA-256 of
a supplied prior proof, and the position of the opened theorem if it is an
assumed triple. An assumed axiom whose asserted bound omits its own address
is listed separately. These are explicit consumer premises under section 7.6.
The historical flag `--require-unconditional` remains accepted.
The CLI and the library method `verify` require an unconditional result by default.
The explicit `--allow-conditional` flag and `verify_allow_assumptions` method accept
a result resting on the supplied assumption tree.

**Historical Init dry runs at B3.** The 32- and 128-row budgets exercised the mechanics only.
Their coverage counts do not measure coverage at realistic budgets. The 15 saved scans, their SHA-256 digests, per-reason counts,
both roots, timings and peak RSS are in `docs/reports/b3-plan-init.json`.
Each run accounts for 59,979 declarations. A binary join and a unary lift
are counted separately. The depth counts edges from the final root. The four
plans took 17.50, 25.29, 18.46 and 81.98 seconds in table order. Their peak
RSS values were 684,680, 723,368, 684,484 and 724,100 KiB.

| Mode | Row budget | K MiB | Batches / links | Covered | Excluded | Assumed | Depth | Max / median import | Max anchor | Binary joins | Lifts |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| strict | 32 | 2048 | 79 | 168 | 59,811 | 0 | 10 | 10 / 9 | 5 | 78 | 1 |
| assume | 32 | 2048 | 562 | 761 | 0 | 59,218 | 17 | 17 / 17 | 9 | 561 | 1 |
| strict | 128 | 4096 | 97 | 264 | 59,715 | 0 | 10 | 10 / 8 | 5 | 96 | 2 |
| assume | 128 | 4096 | 2,715 | 3,935 | 0 | 56,044 | 17 | 17 / 17 | 11 | 2,714 | 1 |

**Real proofs.** The per-job log, manifest, artifact sizes, resume, replan,
consumer result and suite records are in [the B3 workflow record](docs/reports/b3-workflow.json). PhaseA has four batches containing 3, 1, 3 and 3 declarations.
Their replayed rule-row counts are 33, 43, 70 and 26. They have 0, 1, 2 and 1
imports. The library starts at E. Two J0 proofs and one J proof compose four L
proofs. The fresh run spent 392.49 seconds in sequential jobs including native
validation, before process-launch overhead. Peaks below are individual cgroup
peaks in bytes. Sizes sum the encoded artifacts in each stage.

| Stage | Count | Job seconds | Max scope bytes | Artifact bytes |
|---|---:|---:|---:|---:|
| Certificates | 4 | 0.012 | 1,564,672 | 40,601 |
| K | 4 | 141.281 | 1,795,850,240 | 1,831,000 |
| L | 4 | 114.503 | 3,712,323,584 | 1,893,144 |
| J0 and J | 3 | 126.778 | 3,942,043,648 | 1,659,998 |
| Final publication and check | 1 | 9.914 | 576,450,560 | 430,122 |

With `tests/lean/PhaseA.ndjson`, the publication and the independent policy
below, the native verifier authenticated `useAxiom` unconditionally from E.
The axiom bound contained `baseP` and `baseProof`. Local key generation and
verification took 10.33 seconds, peak RSS 567,568 KiB. The same right-half
statement also verifies with a closed prior proof or the complete four-entry
left assumption tree. Only the latter check reports those four premises.
A separate replan used `throughLet` as a base entry and `--failed-unit throughDelta`.
It accounted for eight new declarations, one exclusion and one base entry. Its first
link had a new before root. Its original K artifact passed the scoped worker check
with `created=false` in 0.258 seconds and a 40,955,904-byte peak.

The final scoped package suite passed 12 tests with zero failures and zero ignored
in 177.23 seconds. Its parent scope peaked at 1,127,522,304 bytes. The proof workers
each run in their own scope. With join 4 moved out of the artifact slot, the 16
resumed jobs took 96.61 seconds. Fifteen validated their existing output. Only
join 4 was regenerated, in 48.75 seconds at a 3,941,117,952-byte scope peak.
The final proof again authenticated the original root. Including the withheld
copy, the two additional proof fixtures and the resume log, the run occupied
7,323,460 bytes of files. These remeasurements replaced 95.42 s, 47.92 s and
7,323,462 bytes, respectively, when the [raw workflow record](docs/reports/b3-workflow.json)
was committed in `a9ce911`. The B3 test revalidated saved artifacts and withheld one
join to exercise resume. The fresh B3 run is recorded separately. Section 10.17
describes the isolated B5 test.

**Historical B3 reproduction.** Use revision `65ee233` for the four dry-run counts above.
Run from the checkout root with the saved Init export and coverage files identified in the report. The coverage inputs are read-only.

```sh
export CARGO_TARGET_DIR=/root/vlean/target CARGO_BUILD_JOBS=8 RAYON_NUM_THREADS=8
export RUST_TEST_THREADS=2
free -h
cargo build --release -p vlean-plan -p vlean-verify
mkdir -p target/b3
python3 scripts/b3-plan-init.py > target/b3/reproduced.json

run=target/b3/phase-a
input=tests/lean/PhaseA.ndjson
target/release/vlean-plan plan "$input" "$run" --strict --rows 80 --memory-mib 10240 \
  --coverage crates/vlean-plan/tests/data/phase-a.ndjson
target/release/vlean-plan run "$input" "$run"
target/release/vlean-plan opening "$run/manifest.json" 2 2 >target/b3/useAxiom.opening.json
cat >target/b3/useAxiom.policy.json <<'JSON'
{"root":[1103410160,754519716,846784983,1589530754,572656352,1544477011,741687518,462599486],"theorem":[{"str":"useAxiom"}],"allowed_axioms":[[{"str":"baseP"}],[{"str":"baseProof"}]],"before":[]}
JSON
target/release/vlean-verify --require-unconditional "$input" target/b3/useAxiom.policy.json \
  target/b3/useAxiom.opening.json "$run/final.proof"

mv "$run/joins/4.proof" "$run/withheld-join.proof"
target/release/vlean-plan run "$input" "$run" >"$run/resume.ndjson"
cargo run --release -p vlean-join --example keys >target/b3/current-keys.json
cmp target/b3/current-keys.json target/b2-record/verified-keys.json
```

The keys example reproduced the complete B2 key report, including all 64 pin
limbs. The historical inspection test rejected a separately generated K
with a 15-bit range table. Section 10.15 records the B4 proof-level test.
The real-proof workflow also checks a proof authenticated by a distinct transcript
key, an L proof, an unaccepted before root, mismatched prior evidence, an address
mismatch, an axiom digest mismatch, an axiom outside the allowlist and a path
ending at a different root. The independent planner oracle builds the entire tree
from the manifest, checks each intermediate root and both anchor folds, and opens
every entry for one through nine batches with and without a base.

**Review.** The B3 worker ran pair reviews of the verifier and publication format
with Claude Opus 5.5. Their exchanges were not committed as review records.
The coordinator’s [independent B3 review at `65ee233`](docs/reports/reviews/b3-planner-verifier.md)
traces consumer inputs through root verification and theorem opening. Its measurement
and API findings were addressed in B4 and B5 (sections 10.15 and 10.17).

The acceptance commands use the build and Rayon settings above. Check available
memory before starting either proof-generating suite. The systemd limits below
apply separately to each invocation.

```sh
cargo fmt --all -- --check
cargo clippy --workspace --release --all-targets -- -D warnings
free -h
systemd-run --scope -q -p MemoryMax=10G -p MemorySwapMax=0 \
  cargo test --release -p vlean-plan -p vlean-verify
free -h
systemd-run --scope -q -p MemoryMax=10G -p MemorySwapMax=0 \
  cargo test --release --workspace
```

Format and release all-target Clippy with warnings denied passed. The release
workspace suite passed 401 tests, with zero failures and one ignored external-data
link measurement. It took 1,650.28 seconds with a 4,436,484,096-byte parent
scope peak. The real Init join test took 959.23 seconds. The planner test binaries
were refreshed before their workspace tests ran, and the separate package suite
was repeated on the frozen sources.

The historical step 14 sizing measurement in decision 63 uses a separate
resource budget. Section 10.6 records that the 934,613- and 978,468-rule-row
candidates reached 14 GiB during K proving. B3 ran within 10 GiB.

### 10.15 Demonstrations (B4)

This section records the v2 run. Section 10.18 repeats all six demonstrations under the v3 keys.

**Planning.** The `estimate EXPORT DIR` command accepts the same coverage,
budget, base and selection arguments as `plan`. It reads declaration groups
and edges through the importer, combines saved row counts and outcome classes,
and writes only statistics under `estimates`. It estimates one import per
distinct external dependency core per batch. Assumption counts in estimate mode use
the importer’s syntactic dependency edges. Actual replay can use implicit
cores and gives the exact occurrence order, row sharing and batch splits.
Use repeated `--name NAME` for selected units (a block stays together), or
`--first N` for the first plannable units in export order. The remaining
declarations follow the same strict or assume rules. Each run counts all
59,979 addressed declarations. [Estimates, reason counts, paths, commands and timing model](docs/reports/b4-plan-init.json)

| Mode | Row budget | Estimated batches | Estimated covered | Estimated excluded | Estimated assumptions | Estimated sequential proving hours |
|---|---:|---:|---:|---:|---:|---:|
| strict | 30,000 | 2,769 | 28,449 | 31,530 | 0 | 81.8 |
| assume | 30,000 | 7,353 | 53,048 | 3,195 | 3,736 | 217.3 |
| strict | 135,000 | 1,471 | 32,515 | 27,464 | 0 | 43.5 |
| assume | 135,000 | 2,583 | 53,799 | 2,637 | 3,543 | 76.3 |
| strict (optimistic) | 700,826 | 1,074 | 32,736 | 27,243 | 0 | 31.7 |
| assume (optimistic) | 700,826 | 1,506 | 54,180 | 2,534 | 3,265 | 44.5 |

**K budget.** The scan records lack per-AIR padded heights. The historical estimate in MiB was
1,700 + ceil(0.0111 r) + ceil(0.010 max(0, r − 700,826)) for r rule rows.
The small-certificate intercept is based on the B3 K runs. With this
intercept, least squares on the five completed K table entries in section
10.6 and the repeated 4650 measurement gives 0.01107 MiB per row. The
mean absolute error after rounding the slope is 1,025 MiB; the largest
error is an underestimate of 1,794 MiB at 437,979 rows. At 700,826 rows
the estimate is 9,480 MiB and the observation was 7,831 MiB. This is
the largest measured success within 10 GiB. Above that point the steeper
slope respects both 14 GiB lower bounds from incomplete proofs. The
rebased 158,759-row run reports cells and proof size without a K memory
peak in section 10.6. Rule mix and padding prevent a guaranteed row
cutoff. B5 adds min(1,800, ceil(0.0041 r)) MiB to the estimate used for
packing. The reserve covers the largest completed underestimate, 1,794.28 MiB at
437,979 rows, while preserving small-batch capacity. Units 4650 and 4014 had
92.3M and 93.8M padded cells despite their very different row counts. At 700,826
rows the estimate with the reserve is 11,280 MiB. The two largest-budget estimates
above predate this reserve and are optimistic. Multi-unit packing has no measured
upper bound. The K budget defaults to 10,240 MiB. Planning and execution reject
a budget above physical machine memory.

**Native checks.** The verifier retains the export's term rows in their compact
serialized form and decodes terms reached by a statement. Its release comparison
checked both the address and the info digest for all 59,979 declarations addressed
by the importer in the pinned export, including block members. The test checks the
file SHA-256 and took 43.71 seconds. Set `VLEAN_INIT_EXPORT` to supply the same
file at another path. Both readers use `vlean-hash`; the comparison covers their
mapping from export data into that encoding.

The negative test widens K's range table to 17 bits, extends the honest range
trace with zero lookup multiplicities and proves `id` with this key. It proves
L over that proof and J0 over L, verifies the J0 STARK under the production J0
key, then requires the native root check to return `root key pair at 1`.
L's pre-hash agrees even though the recorded kernel pair differs. The production
key tool reproduced the four pin pairs in the [section 10.13 key record](docs/reports/b2-join.json).
[Native checks and pins](docs/reports/b4-checks.json)

**Published proofs.** All selections are strict. Write A for the singleton leaf
of `And.left`, B for `And.right`, C for `iff_iff_implies_and_implies` and
N for the accumulator node. Each theorem check below used the pinned full
`Init` export, an empty axiom allowlist and an opening computed from the
publication manifest. The untrusted planner computes the opening, which the verifier folds
against the authenticated after root. The consumer supplies the expected publication
root and any before premises. The report includes expanded manifests, exact
commands, proof sizes and digests, batch imports, job times and peaks, and
the native verifier's output. [Demonstration records](docs/reports/b4-demos.json)

| Demo | Publication and proved transition | CLI theorem checks |
|---|---|---|
| D1 | `R0`, E → R0. Five batches admit Nat, And, False and Iff as four complete families, then Iff.mpr and Iff.mp together. The batches have 26, 312, 4, 348 and 257 replayed rule rows. The last imports two earlier entries. All 14 entries are proved from E. | Iff.mp and Iff.mpr |
| D2 | `A`, R0 → N(R0,A). Its 114-row batch imports two entries. Lift the published J0 to J and extend the base proof to give `Aclosed`, E → N(R0,A). | And.left with 14 explicit premises in A, then unconditionally in Aclosed |
| D3 | `B`, R0 → N(R0,B). Its 117-row batch imports two entries. The plan, link and proofs consume R0 independently of A. Extending R0 with B also gives `Bclosed` for the duplicate example. | And.right conditionally in B and unconditionally in Bclosed |
| D4 | `combined`, E → T, where T = N(N(R0,B),A). Binary Replace uses B's lifted conditional proof at the left child of Aclosed. The manifest contains one complete R0. | Iff.mp, And.left and And.right, each opened in combined |
| D5 | `C`, T → N(T,C). Its 365-row batch imports Iff, And, Iff.intro, And.intro, Iff.mp, Iff.mpr, And.left and And.right. The last two open at R and LR, respectively, from T downwards. Lift and extend to give `finalC`, E → N(T,C). | iff_iff_implies_and_implies conditionally in C and unconditionally in finalC |
| D6 | `duplicate`, E → U = N(N(R0,A),N(R0,B)). Attach Bclosed on an empty slot beside Aclosed. Link the C batch against U to give `stale`, U → N(U,C), reusing the validated K proof and certificate. Rearrange U using items R, LR, branch to give `dedup`, E → T. | Iff.mp in duplicate, the downstream theorem in stale, and And.right in dedup |

For stale-root reuse, close the already linked proof against the retained
proof of E → U. Attach the resulting `oldClosed` beside T, then Rearrange
with L, RR, branch to keep T and C. The resulting `reused` proof authenticates
the same root as `finalC`, with R0 occurring once. The CLI verified
`iff_iff_implies_and_implies` unconditionally in both publications. This uses the earlier
link proof over U through the closed branch. The run demonstrates attachment
with the proof of the old root available. The conditional proof of U → N(U,C)
alone would need U to be reconstructed first.

| Demo | New proofs K / L / J0 / J | Sum of proof-job seconds | Largest observed peak GiB |
|---|---|---:|---:|
| D1 | 5 / 5 / 3 / 3 | 637.69 | 3.69 |
| D2 | 1 / 1 / 1 / 2 | 189.65 | 3.49 |
| D3 | 1 / 1 / 1 / 2 | 231.58 | 3.48 |
| D4 | 0 / 0 / 0 / 1 | 28.77 | 1.44 |
| D5 | 1 / 1 / 1 / 2 | 208.53 | 3.49 |
| D6 | 0 / 1 / 1 / 8 | 364.87 | 3.48 |

Pipeline measurements use each worker's scope peak. Standalone composition
commands measure process peak RSS and elapsed time including key generation
and native validation. The rows exclude certificate jobs, cached proof
checks, final file publication and CLI theorem checks. A and later B each
shared this 16-core host with R0. Each pipeline used eight Rayon threads. C shared the host
with composition jobs. D6 also shared it with proof-generating package tests.
The timings include this contention. These are small real
selections. Whole-Init proving time, capacity for any particular large mixed
batch, and concurrent production throughput remain unmeasured here.

**A mixed before tree.** Put E and the single premise A under a branch. Embed
Bclosed in the left slot to prove N(E,A) → T. Extend at the root with Clift
to prove N(E,A) → N(T,C). The second manifest carries N(E,A) in `before`,
T in `library_base` and the C batch at index 0. Each operation produced one J
proof. Both were produced with the retained `target/b4/bin/vlean-plan` build
made at `a57715f`, before the final replay build at `dbf5bde`. The 22.69 s
and 26.77 s elapsed times and process peak RSS include local key generation
and native validation. The package tests shared the machine during these runs.
The separate consumer check opens And.right in the first publication
and C in the second with only And.left as a premise.
[Composition inputs and proof measurements](docs/reports/b4-demos.json) · [Consumer policies and replies](docs/reports/b4-reproduction.json)

**Recheck the publications.** Run in Bash at the repository root. The policy
files specify the chosen roots, theorem names and allowed axioms. For a
conditional check the policy explicitly interprets each before leaf in the
export. The report retains those premises. The command reconstructs the
opening from the manifest each time. Build the release binaries from the revision
under review. To reproduce the historical B4 executable selection, set
`VLEAN_BIN_DIR=target/b4/final-bin`.

```bash
set -eu
export CARGO_TARGET_DIR="$PWD/target" CARGO_BUILD_JOBS=8 RAYON_NUM_THREADS=8
cargo build --release -p vlean-plan -p vlean-verify
bin_dir=${VLEAN_BIN_DIR:-target/release}
check() {
    local dir=target/b4/$1 theorem=$2 batch=$3 entry=$4
    shift 4
    "$bin_dir/vlean-verify" "$@" target/c3-native-init.ndjson \
        "$dir/$theorem.policy.json" \
        <("$bin_dir/vlean-plan" opening "$dir/manifest.json" "$batch" "$entry") \
        "$dir/final.proof"
}
check R0 Iff.mp 4 1
check R0 Iff.mpr 4 0
check A And.left 0 0 --allow-conditional
check Aclosed And.left 5 0
check B And.right 0 0 --allow-conditional
check Bclosed And.right 5 0
check combined Iff.mp 4 1
check combined And.left 6 0
check combined And.right 5 0
check C iff_iff_implies_and_implies 0 0 --allow-conditional
check finalC iff_iff_implies_and_implies 7 0
check duplicate Iff.mp 4 1
check stale iff_iff_implies_and_implies 0 0 --allow-conditional
check dedup And.right 5 0
check reused iff_iff_implies_and_implies 7 0
```

To recheck every publication, including the two mixed-base proofs, run
`cargo build --release -p vlean-plan --example b4_roots` and
`python3 scripts/b4-recheck.py`. The script uses the retained binaries in
`target/b4/final-bin`, the pinned export, and each publication’s manifest
and final proof. The expected-root calculator uses the importer, the planner’s
batch partition and the stated tree shapes. Its roots are independent of the proof
bytes. The separate reader comparison checked all 59,979 addressed declarations
([pinned comparison](docs/reports/b4-checks.json)). The recheck constructs
the premise trees from the selected declaration names. It writes the policies,
openings and the verifier’s complete replies under `target/b4/consumer/`.
Run `python3 scripts/b4-recheck.py --must-reject` on those files for the B4
invalid-input checks. To repeat the plan and worker replay, pass a fresh output
directory under `target/b4/` to `python3 scripts/b4-replay-workers.py`.
The historical 15-command run at `96b3ce7` did not capture executable hashes.
The retained final binaries identify the consumer and worker rechecks.

**Acceptance.** The final release workspace suite passed 405 tests with zero
failures and one ignored external-data link measurement. It took 1,707.85 s
with eight Rayon threads, eight test threads and a swap-free 10 GiB scope.
An earlier invocation shared the host with B4 reproductions and reached the
1,796 s command limit. The final three-package run passed all 35 tests in
1,254.44 s. Format and release all-target Clippy passed.
[Acceptance records](docs/reports/b4-checks.json)

**Review.** The B4 worker ran pair reviews of trusted changes, demonstration
artifacts and reproductions with Claude Opus 5.5. Those exchanges were not committed
as review records. The coordinator’s [independent demonstration review at `368d125`](docs/reports/reviews/b4-demonstrations.md)
checked artifact hashes and traced the claims of 25 native checks. It did not build or run
the retained executables. [Fixed-executable replays](docs/reports/b4-reproduction.json)

Of the five B4 must-reject cases, 1–3 exercise the verifier (conditional proof without
opt-in, incorrect expected root and incorrect before tree). Cases 2 and 3 report the
same root mismatch. Cases 4 and 5 exercise the **untrusted manifest tool** on an
invalid `library_base` and an invalid explicit `after` tree. [Recorded results](docs/reports/b4-reproduction.json)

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

### 10.17 Independent review of phase B (B5)

The coordinator commissioned six initial read-only reviews by Claude Opus 5.5,
independent of the workers’ pair reviews. The unedited reports were committed in
`6d12eef`. The end-to-end review at `368d125` found no case of an accepted invalid
statement. It traced Link, Replace and Rearrange, the finite child-key induction,
public values and multiplicities, digest construction, and native verification
from the consumer’s before evidence through the theorem opening. The B4 reviewer
checked the recorded demonstration evidence at the same commit. The coordinator then
commissioned a seventh independent review of the closing changes through `e86e607`
and committed its unedited report in `e215252`.

| Independent record and reviewed commit | Findings and disposition |
|---|---|
| [B0 specification](docs/reports/reviews/b0-specification.md), `507786b` | Fixed bus offsets, live-row gating, witness types and authoritative inventories appear in 10.10–10.13 (`4e70d54`, `00d1d6b`, `2851d5d`). “Valid core” denotes validity of an exhibited triple (Appendix C and 8.11, clarified in `0e91c33`). Row 77 was confirmed (`460f832`). The coordinator’s go-ahead is historical provenance. The scope of row 75 beyond nodes is still the user’s question 21. |
| [B1 link](docs/reports/reviews/b1-link.md), `4a05657` | Full byte/power domains, corrected fold-occurrence names, rerooted import paths, swapped accumulator children, nonzero fill intermediate and a real multi-level append in both directions were covered in `8872e11` and `5e86389`. B5 isolated the single rerooted occurrence from the end-row case in `69ed153`. A changed K cache is rejected at J0 in `f3f3d26`. Section 10.12 describes the oracle comparison and the mixed-node legacy join. |
| [B2 joins](docs/reports/reviews/b2-join.md), `3dc21a2` | B3 removed caller-selected pins, recorded K at generation and bound openings to an authenticated token (`8ee0b82`). `668cc42` verifies the common-base, asymmetric-path and cycle proofs and checks changed Rearrange PVs and simultaneous mode bits. B5 added mixed child kinds and a genuinely reordered fixture frame (`1485f03`, `7de0d1f`). Frame equality compares metadata. Both DAGs are pinned and the self-rebuild checks VK bytes. The 257-lift example and 940-entry oracle have the coverage stated in 10.13. The shared double-path generator was factored in `2851d5d`. The B3 clarification in `668cc42` records the historical scope change and the row correspondence. |
| [B3 planner and verifier](docs/reports/reviews/b3-planner-verifier.md), `65ee233` | B4 required explicit conditional opt-in (`d1cf107`), exercised an alternative K through the production root check (`7271d36`, `35f10dd`), and compared both export readers across pinned Init (`6651bc0`, `94afbb5`). B4 published the raw jobs, resume and replan, distinguished the small B3 mechanics run, recalibrated memory, estimated realistic budgets and narrowed assumption selection (`a9ce911`, `6d65a96`, `07942b6`). Section 5.4 names the local key definitions. The former test reused durable state between invocations. B5 isolates it (`872b196`). |
| [B4 demonstrations](docs/reports/reviews/b4-demonstrations.md), `368d125` | `0e91c33` identifies the planner-produced openings and partition, importer-based expected roots, full-reader comparison, syntactic estimate dependencies, and manifest-only cases 4–5. It attributes the three updated B3 figures and distinguishes pair reviews from the six committed records. The mixed-base proof producer and consumer builds are identified in 10.15. The 25 checks include 15 unconditional and 10 conditional outcomes. Historical binary hashes identify retained files. B5 reruns the documented commands with current binaries. |
| [B5 soundness](docs/reports/reviews/b5-soundness.md), `368d125` | Sections 5.3, 5.4, 10.11 and 10.16 trace the stock interface and key induction (`9532358`, `9a1bede`). Key generation enforces the common 100-bit bound on K. Section 8.13 gives its limiting term. No AIR or production pin changed. |
| [B5 closing](docs/reports/reviews/b5-closing.md), `e86e607` | The reviewer found no soundness defect in trusted code and confirmed all five stock-interface properties. Commit `726d5d7` checks the compression provider against L and J0 lookups on eight inputs per key. Commit `a4ab7f7` documents the transcript-index chain and the child height premise in 10.16. This section corrects the review coverage and attributes the two acceptance runs. |
| [S1 sponge hashing](docs/reports/reviews/s1-sponge.md), `345b4ed` | The independent reviewer checked the v3 premises, arithmetic and pins. Section 10.18 records the documentation and test findings. |

**B4 planning evidence.** The row-only fit underestimated unit 4650 by 1,794.28 MiB.
Commit `5a7186a` reserves memory in planning, checks host memory for new and loaded
plans and marks the largest-budget historical estimates optimistic. Section 10.15 gives
the data and reserve. Proving hours are sequential projections with a fixed K time per
batch. A full mixed-batch Init run still lacks time and peak-memory measurements.

**B5 implementation findings.** Commit `3f09b4b` enforces K’s VK-specific security floor, checks L’s own PV/cache layout,
requires explicit conditional opening opt-in, removes the redundant local pre-hash
comparison, documents the private join constructor behind the pin cache, and
corrects the index argument. `b7377f7` enforces weight one on custom join interactions
and weight zero on AIR 0’s consistency provision, whose row multiplicity is fixed.
The negative test supplies a genuinely weaker K key. `32d6b0e` checks the native
compression against the registered recursion AIR on three inputs. Section 10.16
states the completeness condition for DAG public-variable nodes.

**B5 pair reviews.** The worker’s pair reviews were not committed as records.
Claude Opus 5.5 read `9532358` against the pinned stock
sources. Its six findings concerned the native preamble citation and common main
commitment, continuations AIRs and L’s receive, the compiled child frame, child
arity, DAG PV coverage, and exact gating and transcript terminology. Commit
`9a1bede` addresses all six. A separate read of `3f09b4b` covered K’s bound,
layouts, weights and the opening API. Its compression comparison used only the
stock executor. The registered-AIR compression test first appeared in `32d6b0e`. The stale descriptions of root
authentication and the opening API, executor-only comparison, ambiguous “item”
and inventory debug dump were corrected in `32d6b0e`. The code review overlooked
the weight-zero consistency provision specified in 10.10. Commit `b7377f7` handles it.

**Closing review coverage.** The independent reviewer read the cumulative changes from
`368d125` through `e86e607`. These include the two pair-reviewed revisions above
and the following commits, for which there is no separate pair-review record:

- `6d12eef` archived the six earlier independent reports.
- `5a7186a`, `b7377f7`, `1485f03`, `32d6b0e`, `7de0d1f`, `872b196` and
  `69ed153` changed the planner, join checks and fixtures, compression test,
  workflow isolation and import test.
- `9a1bede`, `0e91c33`, `6406a0b`, `6f2e679`, `3f74b2d`, `5c7b1cb`,
  `9401357`, `6e01dc1` and `e86e607` revised the argument and recorded the
  review dispositions, workflow evidence, theorem checks and acceptance.

**Workflow failure and reproduction.** A coordinator run at `368d125` stopped
after 248 passing tests. The workflow failed after 22.65 s. The systemd journal shows
one sequence of certificate, K and L workers 0–3, then join 4. It failed on the first
pipeline run, before the test withheld the join for resume. The diagnostic’s
`units None` comes from indexing the four batches with join node index 4.
Worker stderr and its executable hash were unavailable.
The systemd record for `run-p57878-i4264960.scope` at 04:35:33 UTC shows 4.242 s
and a 549.8 MiB peak. The isolated rerun at `1485f03` passed in 178.87 s using
the old shared artifacts. During a controlled recheck, replacing a private copy
of the worker pathname with a failing executable during link 3 reproduced the
exact parent error at join 4. Holding the old run lock instead failed at plan
publication in 0.01 s with “run already active”. Neither reproduction identifies
the original worker’s error. The temporary weight check corrected in `b7377f7`
would also have failed during join key generation if that executable had been selected.

The old test shared the plan, lock, manifests, certificates, K/L/join proofs, withheld
join, and two auxiliary proofs. Cargo’s planner variable named a replaceable path in
`target/release`. Both the test and the driver repeatedly launched by pathname.
The verifier in this test is a linked library. Commit `872b196` creates a fresh directory
under the build target, pins the Cargo executable by open file descriptor, runs workers
from their live parent’s executable and generates the auxiliary proofs in memory.
Only the deliberate resume within that invocation reuses outputs. A successful test
removes its own directory. Inputs are the two checked-in PhaseA fixtures. The host
supplies Linux procfs, sufficient physical memory, a writable target, and working
systemd cgroup v2 scopes with memory and swap accounting.

**Review boundary.** The independent soundness reviewer stopped at K’s two public
digests. The review did not compare the verifier’s export hashing with K, audit the
stock GKR/LogUp internals or the native trace-height checks, run or read the tests
in detail, or assess questions 20, 22 (binding) and 23. It left transcript binding
of the pre-hash unconfirmed. The worker traced that binding in section 10.16, and the
independent closing reviewer confirmed each of its five properties against the
pinned sources, including the pre-hash binding. [Closing review](docs/reports/reviews/b5-closing.md). The stock verifier’s internal correctness and the
cryptographic and recursive extraction assumptions remain premises.

**Acceptance.** In the worker’s run at `e86e607`, the release workspace suite passed 410 tests with zero failures and
one ignored external-data link measurement, compared with 405/0/1 at B4. The 10 GiB,
zero-swap workspace scope completed in 35 min 14.877 s with eight build jobs and
eight Rayon and test threads. The fresh workflow passed in 548.06 s including resume.
Two-second samples peaked at 6,483,369 file bytes in its private directory, which was
removed on success. Formatting and release all-target Clippy with warnings denied passed.
The key tool matched all 64 limbs in the four B2 pairs. The fifteen section 10.15
commands reproduced the B4 replies field for field, including 11 unconditional
and four explicitly conditional results.

On 2026-11-20 the coordinator independently ran acceptance at `e86e607` on an
otherwise idle machine. The format check and release all-target Clippy with warnings
denied passed. The release workspace suite passed 410 tests with zero failures and
one ignored in a 10 GiB, swap-free scope.

### 10.18 S1 hashing revision

The coordinator authorized changes to the hash-opening witnesses under decision
83. For a block with m members the independent `block-type` opening now
requires m spec digests and m compressions, an increase of m−1 compressions
per distinct opening over v2 when each is used once. K shares a prefix table
across occurrences with identical (u, params, count, member specs). Each distinct
opening contributes m+1 live rows (the base and m absorptions), m recursive
prefix lookups and one terminal prefix lookup per occurrence. For t openings
of that same block, v2 performed t block-header compressions and v3 performs m.
Member-address compressions cost one per occurrence in both versions.

| Rule or cooperating rule rows | v2 hash premise | S1 hash premise | Meaning of the conclusion |
|---|---|---|---|
| `block-type` | Supply one untagged spec-chain digest and wrap it with the block header. | Supply exactly count ordered member-spec digests. Fold from H(52,u,params,count) and use the result in the existing member address check. | The same member at i belongs to the block with these parameters. |
| `adm-direct`, `adm-direct-prop` | The internal constructor stream starts the spec at the name/type compression and the rule chain at the recursor type. Wrap both terminal digests. | Start the two streams at H(53,n) and the full H(70,…,K,n), absorb the same fields, and consume both final states. Bind K at the start to the value checked by the admission. | The constructor group publishes its existing inductive, constructor and recursor facts. |
| `adm-family-block` | Wrap the final group spec chain. | Seed the group stream with the block header and require its final state to equal root. | The same span and group seal cover the ordered members. |
| `adm-family`, `family-ctor` | Wrap the member spec and recursor chains, and start the block chain with the first member spec. | Seed the constructor streams with their complete spec and recursor headers. Absorb each completed spec into the running block state, including member zero. | Constructor position, target, rule item and published member facts retain their meanings. |
| `nested-spec-nil`, `nested-spec-ctor-nil`, `nested-spec-ctor-step` | Start with zero for the block and an untagged name/type pair for the member spec. | Start with the block header and the spec header carrying the full constructor count. Carry that count with the hash witness and check it at the terminal position. | Each prefix describes the same source segment and axiom union. |
| `nested-spec-member`, `nested-spec-root` | Wrap each terminal ctor spec, special-case the first member, and wrap the final block chain. | Absorb each terminal spec directly into the block state, then consume the terminal state as the root. | Each source member contributes in the same position to the published root. |
| `adm-nested-block` | Start publication at zero and wrap the final spec chain to compare with the earlier root. | Start at the full original block header and compare the terminal publication state directly with the earlier root. | The same source block is sealed over the same admission interval. |
| `nested-publish-type`, `nested-publish-aux` | Wrap the member spec (original only) and completed recursor chain. Start the inner chain at the type. | Absorb the completed original spec, seed each inner chain by absorbing the type at its full recursor header, and publish the completed info. | The same restored type and rules are attributed to the same recursor. |
| `nested-publish-ctor`, `nested-publish-rule` | Extend the recursor type/rule prefix with the current rule. | Extend the header-seeded prefix with the same rule. | The constructor, rule position, right-hand side and axiom checks are unchanged. |
| Recursor import opening (section 10 of the catalogue) | Start at the type and wrap the terminal rule chain in the info header. | Absorb the type at the checked info header, then all numRules ordered rule digests. | The import supplies precisely the same conditional constant facts and rule items. |

S1 changes the digest witness of these checks. Each existing rank, position,
typing premise, side condition and Lean judgment still refers to the same
objects. Streaming witness rows must bind all initial header fields, including
fields determined at the end of an admission. A prefix checked under another
count or boolean cannot discharge the terminal demand.

**Regenerated verification keys.** In column, lookup and equation order,
the recorded B5 kernel had 203 AIRs and totals (26,285, 12,045, 10,428).
The S1 key has 203 AIRs and totals (26,230, 12,054, 10,404). The largest
kernel AIR width falls from 886 to 868. The largest interaction and scalar
constraint counts remain 948 and 696. Moving compression steps between
stream producers and consumers changes individual AIR widths and bus slots.
The block opening shares the inductive-helper group. L42 adds one count
column and ten equations. L44 adds 32 columns for two additional payloads
and two intermediate digests, plus two compression slots. L totals 1,991
of 2,000 columns (nine spare), 637 slots and 2,666 scalar equations in 47
AIRs. Each join retains 45 AIRs, 1,834 columns, 636 slots and 2,600 equations.
The measured bits for K, L, J0 and J respectively are 100.089831, 100.011720,
100.107973 and 100.107973. Each clears the enforced floor of 100.

| Key | Parent's cached commitment (8 canonical limbs) | VK pre-hash (8 canonical limbs) |
|---|---|---|
| K | `[1175624173, 101559443, 1525067590, 1141563971, 1719994109, 125051994, 25841244, 1586169315]` | `[1301247606, 1728117414, 1434642919, 1499755416, 1351707076, 1190986759, 1685803510, 1106803573]` |
| L | `[1738184708, 202310101, 1726398280, 1548331395, 1964329313, 406246744, 1691052186, 1124509237]` | `[494656419, 131745373, 1884615812, 1777835851, 1660926646, 241754719, 1089468750, 1123589375]` |
| J0 | `[833663489, 724510983, 345664453, 14339592, 1446547449, 881963279, 1035168600, 1012863584]` | `[243486142, 281653039, 49442631, 1407000034, 779499687, 648575077, 1856241151, 1247537483]` |
| J | `[806430794, 1077538467, 226330282, 919309199, 353870990, 1798220518, 173972236, 1191699077]` | `[998271216, 479479737, 1591843406, 379032479, 1988819754, 1471804765, 576059015, 1327720974]` |

All four pairs were regenerated. Both limb arrays changed for K, L and
J0. J reproduces the B5 pair. Its recursion frame and verifier equations
remain the same, and its public inputs authenticate the descendant key
pairs. Cached expression rows for L and J0 change from 24,821 to 24,946
and 22,377 to 22,378 respectively. J retains 22,344. K changes from 148,222 to 148,014 (including unused-variable rows).
The per-AIR measurements and calculator terms are in the
[S1 key record](docs/reports/s1-keys.json).

The following K totals are registered columns / lookup slots / scalar
equations. Selector groups share columns among their member rules, so their
registered width follows the group layout.

| K table or group | v2 | v3 | Change in the opening |
|---|---|---|---|
| imports | 35/3/42 | 40/6/48 | Bind the live occurrence count, tagged seed and empty case. |
| axiom-set-store | 51/12/44 | 43/11/43 | Consume the terminal tagged prefix directly. |
| digest-level-list | 53/7/33 | 47/6/33 | Carry the final length and consume its terminal prefix. |
| literal-chunk | 274/206/252 | 282/206/252 | Carry all eight header limbs on the chunk bus. |
| group-family-member | 886/336/235 | 868/336/217 | Seed the member and recursor streams at initialization and absorb member zero normally. |
| group-admission | 472/285/316 | 456/283/316 | Use the completed spec and recursor states at admission. |
| group-direct | 543/214/458 | 544/214/458 | Carry the derived K-like flag through the prefix key. |
| group-inductive-helpers | 136/129/78 | 138/135/101 | Authenticate ordered member-spec prefixes for `block-type`. |
| group-nested-spec | 225/182/71 | 228/188/55 | Seed both prefixes with their counts and remove the terminal wraps. |
| group-nested-seal | 548/305/188 | 522/303/170 | Start publication at the sealed header and use its final state directly. |

The smaller K trace width raises its stacked-reduction term from
107.945610 to 107.948632 bits. The wider L lowers this term from about
111.692 to 111.668285 bits (the batching term depends on log2 of the
registered width). WHIR still sets the security floor for all four keys.

**Measured Init openings.** The B4 executable and S1 emitted fresh certificates
for the same two units. Each unit had exactly the same count of every
catalogue rule under both versions. The two `block-type` rows in
`Lean.Syntax` (unit 1383) open two distinct one-member source blocks. K
used four live prefix rows, two recursive lookups, two terminal lookups and
two block compressions. The v2 rows also used two block compressions.
The certificate grew from 1,433,837 to 1,433,983 bytes across all revised
witness fields. For unit 25900, `List.findFinIdx?_eq_none_iff`, there were
no block openings. Its 1,308,405-byte certificate retained the same size.

| Init unit | Catalogue rows | Matched v2 K proof bytes | S1 K proof bytes | S1 active AIRs | S1 padded cells |
|---|---:|---:|---:|---:|---:|
| 1383 | 5,748 | 575,066 | 573,994 | 81 | 3,017,070 |
| 25900 | 6,264 | 512,010 | 511,818 | 91 | 2,492,044 |

Both S1 kernel proofs verified. At depth 20 the link for unit 25900 verified
51 imports and one export. Its padded cells rose from 30,102,604 in section
10.12 to 30,102,700 (+64 from the import count column and +32 from the leaf
opening). Its encoded proof grew from 474,162 to 474,706 bytes. Common
and total stacked widths remained 13 and 15. The earlier 32,083 catalogue
rows for this theorem predate recorder improvements. The matched v2 and
v3 counts above isolate the witness revision. Timings were measured with
concurrent work on the host. The report includes the measured times, memory,
proof sizes, certificate hashes, rule histograms and boundary heights.
[Init probe measurements](docs/reports/s1-init-probes.json)

**S1 worker’s specification pair review (Claude Opus 5.5).** The reviewer confirmed both
v2 input freedoms against the AIRs, including the Nat padding qualification, and
identified the v2 axiom subset consequence in question 20. No proof of a false
declaration was produced. The revision binds every header field at stream
initialization, scopes level-array prefix reuse by final length, distinguishes
live K imports from padding, and requires complete core authentication for
each L export leaf. The header census now gives the largest K domain and the
fixed-arity fractions. The `bind-type` source check resolves the reviewer's
question: publishing recursor data does not require opening the type.
The owner-authored row 83 records status when decided; current status appears
at the top of this document. The model used here carries only the truncated
output between steps. A generic full-state sponge bound is not assumed.
The worker’s pair reviewer checked the variable-count estimate in question 20.
It distinguished freely chosen local digests from a digest anchored by an
admission. The empty and direct admissions (`rule/inductive.rs`), family
admissions (`rule/family.rs`) and original and auxiliary nested recursors
(`rule/nested/publish.rs`) require the recursor type's ExprHash. The
`block-type` rule opens the block address and supplies no recursor info.
Section 7.2 also permits arbitrary before roots. Any argument based on an
anchor must account for that case. The owner retained inline metadata and its permutation cost
(decision 87). Section 7.4(c) states the narrower assumption.

The worker’s rule-opening pair review checked `block-type`, direct and
family admission, nested spec, seal and publication, and recursor imports.
It found no need to change a Lean judgment. A reusable block opening must
bind (root,u,params,count), enforce exactly one increment per member spec,
and require its terminal index to equal count. The reference checker checks
the same list length. Nested spec rows derive counts from their context or
carry them explicitly from initialization to the terminal demand. The review
confirmed the fixed-count versus freely chosen-count distinction and referred
INFO_REC to the owner. Its proposed narrower counts or mandatory type opening
would change accepted inputs and are outside the authorized hash-premise edits.

For B4/B5 proofs pinned to the v2 keys, the native allowlist rejects the
pseudorandom addresses in an alternative axiom-set opening. Binding of Nat
literals with at least 22 digits relied on an assumption whose ideal-model
work scale is about 2^110.5.
The local set ambiguity by itself does not show acceptance under an honest
allowlist. A collision of two different canonical Nat literals would also
propagate to statement digests under substitution. This is a conditional
consequence of an estimated computation. No such literals, false theorem
or proof were produced. For 15–21 digits the additional padding cost depends
on the actual number of missing digits; it is not one uniform work estimate.

**S1 worker’s circuit pair reviews (Claude Opus 5.5).** The first implementation
review checked the native library, reference checker, tracer, K and L at
`322c6b0`. The final review compared `2390271..7fd0bed`, including the
regrouped prefix AIR and the four regenerated keys. Both checked the rules in
the premise table above. The final review matched all eight pin arrays and
the budgets to the key tool, including the unchanged J pin. It found no
disagreement in the authenticated fields or Lean judgments.

The vector finding was resolved by regenerating every case and checking its
format identifier in Rust. The nested tracer now reads the motive count from
the same sealed member list as the AIR. The block prefix base is an internal
state. Every terminal consumer enforces a positive count and range-checks
its natural fields. Independent prefix rows carry the full key in every
lookup. Grouping preserves those checks on each selected row and on padding.
The certificate catalogue gives only `block-type` a digest-vector field.
Wire input is byte-limited, and replay checks its length before converting
each limb. K validates the digest limbs during witness construction and checks
the terminal state at the declared count. The existing terminal constraints
also check the nested publication witness against its authenticated inputs.

The review requested explicit tests of the count transitions, prefix header
fields and L leaf payload order. The kernel and link must-reject cases cover
these points. The string fixture exercises lengths 6 and 7 on opposite sides
of the inline boundary. The sparse identifier test preserves the archived invalid Eq certificate and emits a fresh v3 witness for the largest valid ID. The Unicode scalar test supplies each short literal’s v3 commitment so that its range checks decide the case. The independent quotient and iota test oracle follows all three core steps and both recursor rule steps. The catalogue-to-schema check also compares the rendered ordered vector and the nested seal seed. The v2 pin record is labelled historical. Decision
83 retains the owner's original date and wording, and row 86 retains the
requested drafting attribution.

The coordinator’s independent review of the finished S1 checkout found no way
to obtain an accepted invalid statement. It distinguished the work scales for
chosen and anchored recursor openings, corrected the comparison of nested
seal premises and the notation for compression, and requested direct tests
of both incorrect zero-import seeds. The review record covers the old-key
consequences above and identifies the earlier exchanges as pair reviews.
[Independent S1 review](docs/reports/reviews/s1-sponge.md).

#### Planner estimates from fresh v3 Init records

The default scan emitted and replayed 54,286 of 58,547 admission units
(55,718 of 59,979 declarations). The remaining 4,261 units reached a resource
limit. The scan used six workers, 32,768 rule rows, 12 seconds and 768 MiB
private memory per unit. It took 2,601.5 seconds on the shared host. Five
additional fit probes succeeded with a 700,826-row cap. The six estimate
runs used only freshly generated coverage, including the opening probes and
demonstration units. All roots and syntactic dependencies came from the
original Lean export under v3.

| Mode | Row budget | Covered declarations | Premises | Batches | Predicted sequential proving hours |
|---|---:|---:|---:|---:|---:|
| strict | 30,000 | 37,194 | 0 | 3,234 | 95.6 |
| assume | 30,000 | 55,611 | 3,280 | 5,926 | 175.1 |
| strict | 135,000 | 37,397 | 0 | 1,408 | 41.6 |
| assume | 135,000 | 55,721 | 3,255 | 1,974 | 58.3 |
| strict | 700,826 | 37,397 | 0 | 1,084 | 32.0 |
| assume | 700,826 | 55,722 | 3,254 | 1,225 | 36.2 |

The B4 estimates used an earlier recorder, a different collection of
higher-cap retries and the earlier memory reserve. Changes in coverage and
batch count therefore include changes in the measurement inputs. The two
matched certificate comparisons above isolate the hash-opening changes.
The report gives both sets of estimates, including roots, exclusions,
path depths, imports and joins. [Init estimates](docs/reports/s1-init-estimates.json)

#### Demonstrations and native theorem checks under v3

All six section 10.15 demonstrations published in `target/s1/`. The runs
used fresh v3 certificates and an independently constructed roots oracle.
The native verifier checked 25 theorem openings across 22 packages. Fifteen
checks were unconditional and ten used their prescribed conditional basis.
Every reported axiom bound was empty. The five policy and manifest
must-reject cases returned the expected errors.

| Section 10.15 demonstration | Final package | Batches | Declarations in the manifest | Encoded final proof bytes |
|---|---|---:|---:|---:|
| D1 | R0 | 5 | 14 | 333,946 |
| D2 | Aclosed | 6 | 15 | 333,946 |
| D3 | Bclosed | 6 | 15 | 333,946 |
| D4 | combined | 7 | 16 | 333,946 |
| D5 | finalC | 8 | 17 | 333,946 |
| D6 | reused | 8 | 17 | 267,722 |

For the five R0 batches the v3 K proof sizes decreased by 400, 704, 416,
704 and 192 bytes in batch order. A, B and C each decreased by 192 bytes
at K. Each measured link grew by 544 bytes. K's changed registered trace
widths and L's extra demands affect the encoded openings. The outer frames
retained their encoded sizes across all 22 packages, including the embedded
and mixed-base cases. The stale-context demonstration reused C's certificate
and K proof under v3 and performed a fresh link. All six final manifests and
the native policies commit to the new addresses.

The report records commands, timings on the shared host, proof/manifest
checksums, the per-job v2 and v3 figures and every policy, opening and
verification outcome. Recheck the saved packages with
`python3 scripts/b4-recheck.py --root target/s1`, then the same command
with `--must-reject`. The archived stale-file inventory lists 30,253
pre-S1 witnesses and related historical output paths. The raw Lean export
is reusable. The measurement directory was excluded from the inventory.
[Demonstrations and consumer checks](docs/reports/s1-demonstrations.json)
[Preserved historical artifact inventory](docs/reports/s1-stale-files.tsv.gz)

**Acceptance.** The isolated release workspace suite passed 415 tests, five
more than B5, with zero failures and one ignored external-data test. It took
36 minutes 54 seconds under the 10 GiB memory limit with swap disabled.
The ignored depth-20 link test passed separately using Init unit 25900.
Workspace formatting and release Clippy with warnings denied passed. The
independent vector checker matched all 139 fields in 81 cases, and a fresh
key-tool run reproduced all 64 pin limbs in the table above.
[Workspace checks, commands and commit list](docs/reports/s1-checks.json)

### 10.19 Greedy admission batches (S2)

K accepts multiple ordinary, mutual and nested inductive blocks in one proof.
The container premises of a nested site, its copied members and its constructor
seal use the provider's admission rank, or zero for an import. The block facts
include the block root. The v3 member opening authenticates the same address
for either slot role. Disjoint admission spans and strict premise ranks order
these uses. Each nested expansion allocates a fresh private namespace. The
emitter retains the namespaces until the batch is materialized and restores
the frozen boundary, temporary constants, names and scratch store on success
or error. K's export selection permits private admissions. Section 7.8 gives
the planner's whole-public-unit policy.

Three production K proofs exercise a nested block using its admitted
container, two nested blocks, and a mixed batch with a plain user. Each
certificate passed native reference replay. A forward container premise fails
rank checking. The reference checker accepts a certificate that exports only
part of a public block. Plan validation rejects that incomplete unit. A separate regression exposed the native checker's
ordering of address preparation: an ordinary family whose constructor mentions
a previously admitted nested type needs the published address while hashing
its specification. Replay now seeds these claims before hashing the families
and checks them at the publication rows, as K does.

**Calibration.** The following measurements used eight Rayon threads, one
swap-free job at a time on the 16-core host. With the previous 10,240 MiB
row fit, a 607,207-row allowance produced a 504,024-rule batch of 646 units
and 763 exports. Emission took 23.96 s and 1.73 GiB. Trace preparation took
18.78 s and produced 140,228,470 padded cells with maximum height 2¹⁸ and
common stacked width nine. The K scope reached its 10 GiB limit and was
killed after 46.94 s. There was no child proof to link.

| 250,000 summed-row allowance | First batch | Second batch |
|---|---:|---:|
| Units / exports / external imports | 439 / 548 / 0 | 142 / 148 / 192 |
| Certificate rule rows | 225,671 | 193,215 |
| Padded K cells / common stacked width | 71,516,816 / 5 | 60,781,310 / 4 |
| Maximum K height | 2¹⁷ | 2¹⁷ |
| Certificate job s / peak GiB | 18.61 / 1.01 | 18.45 / 0.92 |
| Pipeline K job s / peak GiB | 56.83 / 7.58 | 54.59 / 7.22 |
| L job s / peak GiB | 33.56 / 3.96 | 32.85 / 3.87 |

A binary J0 proved and verified the composition of these links in 34.87 s
at 3.66 GiB. Its final query table had 295,448 live rows padded to the 2¹⁹
ceiling. Its stacked widths were 97 common plus one cached, within 512.
The ordinary binary composition needed no preliminary lifts. A separate
real `Init` batch in assume mode exercised 1,500 exports and 1,120 imports.
Its L job took 32.45 s at 3.88 GiB. The fixed L key has nine spare registered
columns. Every measured L trace fit its 2²¹ height ceiling.

**Budget and recovery.** The default requests 250,000 catalogue rule rows
and 10,240 MiB. For R rule rows and X expression-store rows, estimate padded
cells as 1,000,000 + 160R + 256X and reserve 1,700 + ceil(112 × cells / 2²⁰)
MiB. The expression term accounts for the wide expression store: its arity-two
table alone contributed 65,011,712 cells in the failed fit. An old record
without X uses ceil(R/2). Accumulate both counts before testing a ready unit.
Recheck the actual counts after replay. If the projection consumes at least
half the memory available above the fixed reserve, construct the K traces
with one reusable local verifying key and check the reserve against their
actual padded cells. Bisect a group that fails this check. K workers check
actual cells before proving every fresh certificate. These are empirical
working-set reserves. The 10,240 MiB default admits up to 79,953,920 actual
padded cells. Rechecking the earlier oversized batch stopped before proving
with a 16,679 MiB estimate. For a multi-unit memory failure, repeat the plan
with the same inputs, selection and smaller `--rows` in the same directory.
For an indivisible singleton, the indicated `--failed-unit` matches by display
name. It excludes every unit with that spelling, including units at other
indices. Strict mode also excludes their dependents. Then rerun the pipeline.
Boundary-keyed artifacts are validated on reuse.

**Implementation review and witness correction.** Before implementation,
the S2 worker’s Claude Opus 5.5 pair review traced the ranked container
lookups and v3 block openings. It identified the missing admitted-container
fixture and the need to clean private members and cap recording on failed
attempts. The implementation covers both. The review proposed retaining per-AIR
row vectors and import cores in scan records. Existing records contain
expression-store counts and catalogue rows. The executable planner discovers
the implicit cores by singleton replay and checks actual padding on the
larger groups. Bisection follows admission order so the first half can provide
for the second even when export indices run backwards. The L and binary J0
measurements above address the review's recursion-fit finding.

In a 3,450-unit pilot, reference replay succeeded but verification of K batch
1 failed. CPU trace construction had assigned multiplicity nine to padding row
10 of the standalone `lsub-param-hit` table. Its zero-valued message matched
a request whose live provider occurred later. The existing AIR requires a zero
multiplicity on padding. The CPU witness filler now checks the standalone
row's valid flag, just as it checks a group's member selector. A regression
places the padding provider before the live `lsub-zero` provider and checks
where the count goes. The correction changes witness generation only.

The S2 worker’s second Claude Opus 5.5 pair review examined mixed admission,
reference replay, readiness, bisection, resource checks and the existing test
logs. It found no change to the kernel statement or the four keys. It raised
five points. First, a live row can carry several providers with different
enable expressions. The host now retains each variable-multiplicity
provider's gate as witness metadata and checks it as well as row validity or
the member selector. The existing AIR gate, multiplicity constraints, public
values and bus messages are identical. The regression gives two live
level-list rows the same message and checks that only the terminal row
receives the hash count. Second, the forward nested rank test now constructs
a witness even with missing providers and checks specifically for the
unbalanced 16-bit range bus at the wrapped rank difference. Third, an
injected replay failure tests bisection order, cross-half dependency
availability, one admission per unit and retention of neighbouring groups.
Fourth, a memory failure on an indivisible singleton now identifies the
unit for the existing `--failed-unit` option. A smaller `--rows` remains the
continuation for a multi-unit batch. Fifth, the formal workspace tests
include resume and cache validation after reordering.

The [independent S2 review](docs/reports/reviews/s2-greedy-batches.md) of
`fe2e412` found no way for an invalid statement to be accepted. It reproduced
the published theorem root and the three openings and reported seven findings.

- F1. Reference replay accepts RoseBox, and a production K proof verifies with
  the same import and export commitments. Removing Rose's seal leaves its
  address claims in place. Reference replay rejects the unsealed stage, K trace
  construction rejects the missing admission, and removing the seal row from
  the honest trace leaves the `BlockDone` bus unbalanced.
- F2. The [key regeneration record](docs/reports/greedy-init-s2/key-pins.json)
  gives all four cache commitments and pre-hashes. The
  [release suite record](docs/reports/greedy-init-s2/workspace-tests.txt)
  gives the workspace results after these resolutions.
- F3 and F4. The projection below identifies the in-sample timing fits and the
  static import undercount. The S2 report accounts for the pilot proof of
  batch 0, the retry of batch 1 and local checks of batches 2 through 19.
- F5. Specification construction asserts that each variable-multiplicity
  provider gate reads only current-row cells and that column zero is valid.
  All four regenerated pin pairs match section 10.18 and the S1 key record.
- F6. The zero-import must-reject case checks the residual of the first end
  row's empty-fold equation for each digest limb and each invalid seed.
- F7. The singleton recovery message and the recovery instructions above
  describe the scope of display-name matching.

**Strict publications.** The baseline prefix and S2's `--first 35` contain
the same 35 units and 70 public declarations. It takes one packed K, one L
and one unary J0 to go from the empty root to
`[1941844118,1593778707,1288404594,1705677426,706371335,850633988,1923712078,1396036091]`.
Native verification checked the empty before root explicitly. The baseline
used 16 Rayon threads and the old keys. Both S2 runs used eight threads and
the v3 keys. Times are sequential job seconds. Peaks are GiB charged to a
worker scope, except for planning, where they are process RSS.

| Stage | Baseline first 35, s / GiB | S2 first 35, s / GiB | S2 first 3,450, s / GiB |
|---|---:|---:|---:|
| Planning | 17.1 / 0.64 | 17.07 / 0.58 | 282.86 / 1.92 |
| Certificates | 393.5 / 0.47 | 15.78 / 0.44 | 395.37 / 1.06 |
| K | 493.9 / 1.69 | 34.73 / 1.74 | 1,154.43 / 7.59 |
| L | 444.0 / 3.55 | 30.21 / 3.57 | 712.07 / 3.99 |
| Joins | 576.2 / 4.05 | 33.39 / 1.94 | 756.99 / 3.69 |
| Final check and publication | 5.6 / 0.55 | 10.14 / 0.55 | 10.34 / 0.55 |
| Cold pipeline, including launches | 1,913.6 / 4.05 | 124.86 / 3.57 | 3,046.04 / 7.59 |
| Batches / jobs / external imports | 25 / 102 / 53 | 1 / 5 / 0 | 20 / 80 / 7,250 |
| Replayed K rules / covered declarations | 6,629 / 70 | 6,229 / 70 | 4,084,892 / 3,911 |

The theorem-bearing root took 43.72 min in K, L and J workers and 50.77 min
in the complete cold pipeline. Nineteen binary joins compose its 20 links.
The after root is
`[1495995775,1327111330,1625131371,1245605560,1539886315,933780368,1494221919,1019944281]`.
The native verifier in default unconditional mode accepted `Nat.add_assoc`
(batch 2, member 77), `Array.ext` (16, 2) and `Bool.and_assoc` (19, 0), all
with an empty before tree and empty axiom allowlist. Their leaf-to-root sides
are `RLRRLLRLLRLLL`, `LRLLLLLLLLR` and `LLLLLRRR` respectively. Asking
for the unselected `Int.mul_add` with the genuine first opening failed at
the theorem address. The published manifest, proof, policies, sibling
digests and verifier results are in `docs/reports/greedy-init-s2/theorems/`.


**Eight-thread timing model.** Let R be summed scan rule rows, B the batch
count and V each batch's projected MiB above the 1,700 MiB fixed reserve.
Planning costs 16.8 + 0.000055R seconds, including singleton and grouped
replay. Certificate jobs cost 15.7B + 0.000017R. A K job costs
34.5 + 0.0030V. An L job costs 30 + 1.15 × max(ceil(V/1,792) − 1, 0) +
0.00014 × import path rows, including each path end. These are empirical
fits on this export. One 2²⁴-cell common stacked column corresponds to
1,792 MiB in the working-set projection. A unary/binary J0 worker costs
33.4/49.4 s. A recursive lift costs 18.6 s, and binary J costs 29.2 s over
J0 or 29.3 s over J. Production J0 workers reconstruct a child link key for
each input. The direct 34.87 s fit above measured the composition with
decoded children. The model adds 10.1 s for the final check and 0.12 s per
worker launch. Estimate output exposes proof-only, whole-pipeline and
plan-plus-pipeline times separately. The historical 16-thread baseline
omitted certificate jobs and used 54.34 s for every K and 30 s for every L.


**Full `Init` projection.** The fresh v3 full scan covers 58,547 admission
units, or 59,979 addressed declarations. It records 54,286 successful units
and 4,261 default-cap stops. Combining it with the three existing S1 probe
files leaves 4,257 resource-limit declarations. S2 did no raised-cap retries.

| Strict estimate | Batches | Covered | Excluded | Imports | Proof-only h | Planning + pipeline h |
|---|---:|---:|---:|---:|---:|---:|
| Previous grouping, historical records, 135k | 1,471 | 32,515 | 27,464 | 139,498 | 43.46 | – |
| Previous grouping, fresh S1 records, 135k | 1,408 | 37,397 | 22,582 | 163,856 | 41.60 | – |
| Greedy, fresh S1 records, 135k and S2 reserve | 487 | 37,397 | 22,582 | 112,003 | 16.23 | 19.74 |
| Greedy, fresh S1 records, default 250k and S2 reserve | 263 | 37,397 | 22,582 | 86,968 | 9.76 | 12.26 |

At the default, 18,325 declarations lose a dependency and 4,257 hit the
scan cap. No declaration has an independent over-budget, uncovered or
recorder-defect reason. The 135k v3 plans classify one of the 18,325 as
over budget. The default gives 262 binary joins and one lift. The 12.26 h
includes 1.01 h planning and 11.26 h of pipeline time. Section 10.23 measures the stronger evidence required by executable judgment cuts. This estimate omits
implicit replay edges. In the 3,450-unit prefix it predicted 5,263 imports
against 7,250 in the executable plan and 50.49 pipeline minutes against
50.77 measured. For 35 units it predicted 2.09 minutes against 2.08 measured.
Both timing comparisons are in-sample because the coefficients were fitted on
those runs. The static import undercount probably understates full-`Init` link
time, since L's cost includes the paths for replayed imports.

On the independent study's 15 historical records and row-only caps of
135,000, 250,000 and 607,207, Rust reproduces its 538, 300 and 124 batches.
Its 13.9/8.9/5.1-hour projections use older costs and records. With v3
observations the row-only counts become 487/263/109. The 10 GiB experiment
rules out the 607,207-row fit on its first batch. At 250,000 the new
expression reserve changes placement and adds 1,221 estimated imports
against fresh row-only placement. The six previously uncovered
quotient-related declarations, including `funext`, are successful on v3.
Raised-cap retries of the historical 5,165 default-only failures remain
follow-up work. The release workspace rerun passed 423 tests with zero failures
and one ignored in 39.50 minutes (eight Rayon threads, serial tests, 10 GiB,
swap disabled). It includes the full resume and cache workflow. After the CPU
provider-gate correction two negative tests distinguish absent `ConstType`
and `ConstValue` lookups from an incorrect import address with its binding
enabled. Formatting and release Clippy passed. Regenerated K, L, J0 and J
cache/pre-hash pairs equal the four pairs in section 10.18.
Full measurements, comparable exclusion counts and publications are in [the S2 report](docs/reports/greedy-init-s2/report.md).

### 10.20 Certificate-wide reuse of derived facts (S3)

Section 8.4 gives typing, reduction and equality facts their meaning through the
terms on the bus. A free variable carries its type. Universe parameters carry
positions. The scope used to translate a kernel handle can differ between two
fields of one row. For example, level instantiation interprets the source
expression in the declaration's parameter order and the result in the caller's
order. The recorder interns these positional terms, levels and snoc arrays
for the lifetime of the certificate. The materializer uses the same identity
function to assign wire identifiers. Sorting out an unbound name or a carried
type remains part of the recorder's checks.

I found no implicit current declaration scope in a catalogue premise or
conclusion. The closed substitution shortcuts test a bound on a stored node.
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
prefix as a completed reduction operation.

Ambient and inductive telescope locals retain their identity. A private witness
for opening a binder can be shared once its carried type fits below the chosen
level and every subject has fv-bound at most that level. This freshness check
includes the types of reachable locals. Append-only provider and identity
indices save their lengths at a checkpoint. A failed outer attempt also drops
the insertions of committed children. The arena-retention and frozen-interface
checks delimit the batch. No failed search result enters either cache.

Admission stages, seals, publications and spans establish slot facts or balance
intervals at specific ranks. Nested specification rows also carry the axiom set
for the specification chain. These rows remain in their original sequence.
Constructor-parent openings and expression digests are emitted once by the
materializer for the requested pairs and roots. Source scope is fixed when a
row is constructed. The staged family interval can patch only its own retained
rows. The independent design review by Claude Opus 5.5 identified these
requirements, per-field translation, computed catalogue arguments, rollback at
the row cap and the need to check the current native answer for cross-hook
typing shortcuts. The recorder tests exercise positional renaming, reordered
source and target scopes, a full row buffer, child commit followed by parent
rollback, and an invalid admission between successful uses.

In the implementation review, Claude Opus 5.5 checked the ordinary bus
projections, free-variable identities, exclusions, rank floors and transaction
ownership against reference replay. Two findings led to changes. A missed fact
is now inserted only after its provider row is appended, including when a
depth-zero push reaches the cap. Opening a binder with the same raw domain and
depth now reuses the kernel local across scopes after checking that domain in
the new scope. Every optional expression comparison uses a single field scope.
Within that scope positional translation is injective on raw terms, since a
parameter position identifies one name, constructors are interned and an
opening identifies its domain and depth. Raw optional-premise decisions
therefore agree with their wire guards. The tests cover the two-scope opening.

The review also identified two masked fields of a nested visit. Both K and
reference replay use zero for the local sources and recipe of an original
member. The recorder and wire census now apply that mask. The nested-heavy
fixture exercises original and copied members. The lenient inequality and
equality switches can supply a missing rank to a must-reject case. The fallbacks
return that rank to the calling row without inserting an invented provider.
The existing negative tests check the named violated rule or missing premise.
One such test exposed a shared domain equality between `check-app` and
`defeq-eta`. Removing its provider makes replay stop at the earlier application.
The eta negative tests now change only eta's domain-premise rank and require the
missing equality at that lookup. Native replay also checks the missing field and
removal of the shared provider.
The review found the positive type shortcut copies the deciding port's options,
eager-reduction flag and parameter context.

The historical S2 planner's 20 kernel certificates contain 4,084,892 rule rows.
Their displayed conclusion tuples repeat 190,399 times by wire identity. A
comparison on six typical units attributes 1,925 additional structural matches
to treating distinct local identifiers with equal descriptors as interchangeable.
The S2 first-35 certificate shrank from 6,229 to 5,116 rows in the same strict
selection. The independent raised-cap reference estimate is 1,369 batches,
49,058 declarations and 63.45 hours, alongside S2's 263 batches, 37,397
declarations and 12.26 hours. [Measurement records](docs/reports/certificate-reuse.md).

The matched strict 3,450-unit, 3,911-declaration selection shrank from 20
batches and 4,084,892 rows to 17 and 2,613,970. An independent wire reader
counted zero repeated ordinary conclusions. The deepest rank was 2,585.
Keeping the old 20 groups produced 2,669,424 rows. At eight Rayon threads,
the cold pipeline took 2,595.49 s (43.26 min) against 3,046.04 s (50.77 min).
Planning took 247.53 s against 282.86 s. The default verifier accepted
Nat.add_assoc, Array.ext and Bool.and_assoc with an empty before basis.
Re-emitting all 17 batches and the first-35 batch after the implementation
review reproduced the exact certificates passed to K. [Verified root and stage timings](docs/reports/certificate-reuse/strict-proof.json).

The S2 packing rule in section 10.19 initially charged the sum of singleton
work. Certificate-wide sharing left the 17 measured batches between 130,009
and 171,860 rows. The coordinator requested refilling against the measured
packed work. The planner preserves the ready-unit dependency order and checks
the exact export sequence and availability of external imports before placing
a batch. An estimated charge can propose a replay. The returned rule and
expression counts, memory reserve and section 10.19 padded-cell check determine
whether the batch fits. Kernel workers also check the padding before proving.

Claude Opus 5.5 independently reviewed the refill and the eta negative tests.
It confirmed that speculative probes do not publish a boundary, that a checked
prefix precedes its deferred suffix and that the final import check applies to
cached results. Its findings identified silent trial failures, duplicate replay
of a failed first group, the cost of a suffix after a split, and missing tests
for the measurement cache. Rejected trials now report their cause. A failed
first group is split immediately. Repricing a tail can exceed the proposal
budget, so the tail has to pass replay before acceptance. The cache uses the
complete ordered group as its key. Tests cover a failed first trial, a failed
extension on memory, bounded refill and the distinct boundary of a bisected
half. The review also requested inspectable memory and membership records.
`vlean-plan estimate --replay` performs the actual planning pass and saves
each batch's indices, measured rows and projected MiB with the timing model.
Plain `estimate` continues to identify its work as the sum of singleton records.

On the matched selection the refilled planner retained all 3,450 units and
3,911 public addresses in 12 batches, totaling 2,575,267 rule rows. Eleven
batches used 193,581–243,798 rows. The remaining 103,030 rows formed the
last batch. Eight larger candidate groups exceeded the 10,240 MiB padded-cell
ceiling. Planning took 452.52 s with eight Rayon threads, compared with
247.53 s for the 17-batch plan. [Matched batch measurements](docs/reports/certificate-reuse/matched-plans.json).

The refilled cold pipeline took 1,797.41 s (29.96 min) with eight Rayon threads.
Including the plan gives 37.50 minutes, compared with 47.38 before refill
and 55.48 in S2. The verifier accepted the same three theorem openings under
the default policy and rejected the mismatched theorem opening. The twelve
certificates contained zero repeated conclusions and reached rank 3,511. [Refilled proof record](docs/reports/certificate-reuse/refilled-strict-proof.json).

The S3 first-pass binary is attributed to `f62ed46` in the archived binary
hash record. Its launch summary records a dirty checkout at `d146c59`.
It accepted 54,474 of 58,547 units, representing 55,906 of
59,979 declarations. It found 4,073 resource limits and zero rejections.
Strict closure leaves out those 4,073 declarations and 18,242 dependents.
The 36,314 eligible units cover 37,664 declarations. Their singleton volume
is 14.029 times that of the matched selection. Projecting the verified
12-batch refill gives 169 batches and 8.79 hours including planning, at eight
Rayon threads. Projected planning alone is 105.81 minutes. Under the
coordinator's 20-minute limit the full refilled selection was estimated
from the measured selection. S2 estimated 263 batches, 37,397 declarations
and 12.26 hours. The pre-S3 raised-cap records estimated 1,369 batches,
49,058 declarations and 63.45 hours. The eligibility inputs differ. Section 10.23 retains the first-pass graph as a projection input and separately audits packed replay from E.
[First-pass records and projection](docs/reports/certificate-reuse/full-estimate.json).

The coordinator stopped the retries and reconfirmations on 2026-11-20.
The closing recorder reconfirmed 8,142 of the 54,474 successes before the cutoff.
These reconfirmations and the 856 retained general retry records are separate
from the first-pass estimate. All 30 blockers in the companion
report's freed-alone ranking were measured on both recorders. Nineteen fit
and eleven exceed the default row budget on both. Nine of the ten largest
successful units took longer to emit under the measured loads, despite row
savings. Separating recorder CPU costs from contention on these units remains
open. [Paired timings and cutoff](docs/reports/certificate-reuse.md).

The closing release workspace suite passed 437 tests with zero failures and
one ignored, compared with 424 passed before S3. It ran with eight Rayon
threads, one test at a time, two build jobs, a 10 GiB memory ceiling and
swap disabled. Wall time was 2,333.06 s. Formatting and release Clippy with
warnings denied passed. K, L, J0 and J reproduce both values of every S2
key pin pair. [Workspace result](docs/reports/certificate-reuse/workspace-result.txt)
and [key pins](docs/reports/certificate-reuse/key-pins.json).

The subsequent review added regression tests for a changed native typing answer,
equality reuse across universe scopes and rollback after deriving a new provider.
On unit 44212, six timed emissions reached the typing shortcut's native oracle
zero times. The cause of the slowdown remains open. [Review checks](docs/reports/certificate-reuse/review-checks.txt)
and [emission timings](docs/reports/certificate-reuse/oracle-isolation.txt).

### 10.21 G2 kernel boundary and regenerated recursive keys

K uses the production app(24) parameters. L uses the leaf preset and both
joins use the internal preset. The G2 kernel registers 224 AIRs. The default
app preset's historical 100-AIR inventory assumption remains exceeded as
discussed in §8.12. Key generation enforces the VK-specific 100-bit floor.
L registers 47 of 50 AIRs and 1,992 of 2,000 columns. Each join registers
45 of 50 AIRs and 1,834 of 2,000 columns. In the generated verifier of K,
L AIR 19 grows by one column and one equation. Its custom accumulator
equations and the Join sources required no changes.

| Key | AIRs | Registered columns / interaction slots / scalar constraints | Cached expression rows | VK-specific bits |
|---|---:|---:|---:|---:|
| K | 224 | 27,676 / 12,419 / 10,556 | 154,048 | 100.089831 |
| L | 47 | 1,992 / 637 / 2,667 | 25,179 | 100.011720 |
| J0 | 45 | 1,834 / 636 / 2,600 | 22,378 | 100.107973 |
| J | 45 | 1,834 / 636 / 2,600 | 22,344 | 100.107973 |

WHIR remains the limiting term. K's largest individual width, interaction
count and scalar constraint count are 868, 948 and 696. The full per-AIR
inventory and security terms for both runs permit direct comparison.
[S1 key record](docs/reports/s1-keys.json).
[G2 key record](docs/reports/g2-keys.json).

| Layer / epoch | Cached commitment | VK pre-hash |
|---|---|---|
| K S1 | `[1175624173, 101559443, 1525067590, 1141563971, 1719994109, 125051994, 25841244, 1586169315]` | `[1301247606, 1728117414, 1434642919, 1499755416, 1351707076, 1190986759, 1685803510, 1106803573]` |
| K G2 | `[803408919, 1008696504, 999703896, 1082925531, 957253031, 1536834123, 249560489, 1854381549]` | `[2002400083, 1094520163, 589016349, 1094976091, 954915740, 752768900, 836442836, 404594971]` |
| L S1 | `[1738184708, 202310101, 1726398280, 1548331395, 1964329313, 406246744, 1691052186, 1124509237]` | `[494656419, 131745373, 1884615812, 1777835851, 1660926646, 241754719, 1089468750, 1123589375]` |
| L G2 | `[1014416950, 1955662487, 409781249, 967078798, 39346495, 93913033, 942717862, 662118715]` | `[1846671085, 1543039433, 885891918, 1001320822, 1903372028, 954152852, 278342276, 1244725805]` |
| J0 S1 | `[833663489, 724510983, 345664453, 14339592, 1446547449, 881963279, 1035168600, 1012863584]` | `[243486142, 281653039, 49442631, 1407000034, 779499687, 648575077, 1856241151, 1247537483]` |
| J0 G2 | `[1718166424, 1687492513, 1253794183, 1383800397, 1194759339, 706531949, 1519843813, 485424261]` | `[622562332, 855038905, 1670662613, 868394345, 1854867981, 268845133, 1360643289, 1920647462]` |
| J S1 | `[806430794, 1077538467, 226330282, 919309199, 353870990, 1798220518, 173972236, 1191699077]` | `[998271216, 479479737, 1591843406, 379032479, 1988819754, 1471804765, 576059015, 1327720974]` |
| J G2 | `[806430794, 1077538467, 226330282, 919309199, 353870990, 1798220518, 173972236, 1191699077]` | `[998271216, 479479737, 1591843406, 379032479, 1988819754, 1471804765, 576059015, 1327720974]` |

**Declaration-only controls.** With the same two v3 input files and the
real_fit driver of §10.18, both G2 K proofs verified. Peaks cover each
fresh memory-limited systemd scope and include key generation and proving.
The observed memory differences include run-to-run variation.

| Init unit | S1 → G2 padded cells | Change | S1 → G2 peak bytes | G2 proving seconds |
|---|---:|---:|---:|---:|
| 1383, Lean.Syntax | 3,017,070 → 3,017,474 | +404 | 1,840,185,344 → 1,844,092,928 | 37.35 |
| 25900, List.findFinIdx?_eq_none_iff | 2,492,044 → 2,492,884 | +840 | 1,838,321,664 → 1,841,283,072 | 38.46 |

The four widened tables account for the entire increase on both controls.
Imports, exports and export-leaf each gained two columns. The slot store
grew from 67 to 78 columns. At the observed padded heights these contributed
32, 4, 16 and 352 extra cells on unit 1383, and 128, 4, 4 and 704 on unit
25900. All 21 new judgment and open-expression AIRs were absent in both
declaration-only traces.

The stock recursion pipeline took the unit 25900 K proof through L, then
through a one-child J0 Replace and a one-child J Replace at the root. Each
production proof verified. Measured main trace cells use the registered
width times the padded height. The stack widths are common plus cached.

| Layer | Padded main cells | Tallest AIR | Stacked widths | Prove seconds | Scope peak bytes | Proof bytes |
|---|---:|---:|---:|---:|---:|---:|
| L | 30,102,956 | 262,144 | 13 + 2 | 27.73 | 4,068,294,656 | 474,738 |
| J0 | 26,187,728 | 262,144 | 50 + 1 | 16.94 | 2,065,604,608 | 408,442 |
| J | 15,030,756 | 32,768 | 28 + 1 | 11.50 | 1,204,142,080 | 311,034 |

L opened 51 declaration imports and one export. The J0 and J witnesses
used 2,924,160 and 1,653,980 lifted interactions respectively. The
internal preset fit checks succeeded on both. This measures the new
parent keys on a reference batch. The split-declaration Link and Join
composition is the G3 gate.

**Piece proofs.** All four app(24) K proofs verified. Each proof's two public
values equal native replay's ordered import fold and export root. The first
two are the halves of the baseP admission. The mixed control selects the
original axiom and the local typing judgment in one export tree. The open
control exports a check-fvar over two distinct same-level locals in a Pi.
The table gives CPU prove-call wall time and per-piece process peak RSS
(Linux VmHWM reset before the trace, including resident proving keys).

| Piece | Padded cells | Seconds | Peak KiB |
|---|---:|---:|---:|
| Closed producer | 138,818 | 34.22 | 1,793,724 |
| Consumer | 144,126 | 33.35 | 1,875,516 |
| Mixed exports | 144,506 | 32.44 | 1,876,600 |
| Open producer | 151,770 | 32.24 | 1,877,752 |

**G2 cost before decision 98.** Charge one opening row per occurrence and one open-hash
row per distinct operand node shared in the piece. Charge the reached level
and level-list hashes, the closed leaf bridges, the commitment compressions
and the support unions and subset walks. Padding rounds each active table
separately to a power of two with a minimum of two rows. For the two baseP
operands the open relation uses two sort rows (44 padded cells). Their two
closed expression rows and two level rows occupy 138 padded cells. The Check
import opening uses 186 padded cells and the export opening uses 196.
An opening occupies half of its padded table in these singleton pieces.
The open producer uses six open-expression rows (298 padded cells) and
the same 138 closed digest cells. Its support tables occupy 8,636 padded
cells and include auxiliary openings for unions.

The entries below are main field cells per live row before power-of-two
padding. A dash denotes a constructor with no closed digest AIR of its
own in this inventory. Literal digests have separate auxiliary relations.

| Expression | BVAR | FVAR | SORT | CONST | APP | LAM | PI | LET | PROJ | NAT | STR |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Open relation | 22 | 36 | 22 | 71 | 55 | 55 | 55 | 75 | 75 | 22 | 22 |
| Closed constructor AIR | 19 | — | 27 | 43 | 43 | 43 | 43 | 59 | 43 | — | — |

Check, Infer, Red and DefEq each use 93 cells per import row and 98 per
export row. LvlLeq uses 75 and 80 respectively. Each occurrence also uses
one step in its public fold or export tree.

In a debugger sample with one Check export, each distinct local is a type in
Sort 1 and supplies one domain of a Pi spine. The outer variable carries
that Pi. The following counts aggregate open-expression tables, internal
set tables, the judgment opening and the closed digest tables, respectively.

| Pi domains | Live rows (open / sets / opening / closed) | Padded cells in the same order | Remaining padded cells |
|---:|---:|---:|---:|
| 1 | 5 / 25 / 1 / 4 | 226 / 6,690 / 196 / 138 | 142,502 |
| 8 | 19 / 214 / 1 / 4 | 1,060 / 36,720 / 196 / 138 | 178,342 |
| 16 | 35 / 610 / 1 / 4 | 2,076 / 108,000 / 196 / 138 | 224,806 |
| 32 | 67 / 1,978 / 1 / 4 | 4,108 / 354,240 / 196 / 138 | 471,846 |

The removed check generated quadratically many support entries on this
spine. Its AXSET rows also added Poseidon2 compressions, included in the
remaining padded cells column. G3 costs the current per-AIR padded traces,
including every compression. The expression DAG still includes free-variable
types and recursively checks slot availability. The old inventory fingerprint
covered 734 equation roots and 1,001 interaction slots. Those counts measure
inventory coverage only. Behavioral evidence comes from invalid trace tests.

**Regression.** Native replay reproduced the complete G1 baseline outputs
on 1,022 Std, 544 Init and 29 other v3 certificates, and all 1,563 retained
pre-v3 refusal messages. The AIR debugger matched every v3 export root. The
focused boundary command passed 37 tests and the three native packages
passed 98. The isolated release workspace run passed 513 tests across 52
targets in 2,719.51 seconds, including the small Eq recursive integration
and the verify-and-resume workflow. Its two ignored tests, the four K
piece proofs and the external-input Link measurement, passed separately.
The [acceptance record and mutation table](docs/reports/reviews/g2-dispositions.md)
include commands, observed refusal stages and output tails. The parity harness exercised K
on negatives that reached trace construction. Certificate width and witness-construction
refusals establish intake behavior only.

**Decision 98 key regeneration.** The preceding tables record the historical
G2 keys. The revised K has 224 AIRs, 27,643 registered columns, 12,410
interactions, 10,556 scalar constraints and 153,918 cached expression rows.
Its largest table widths, interaction counts and equation counts remain
868, 948 and 696 respectively. L retains 1,992 columns and 47 AIRs.
Each Join retains 1,834 columns and 45 AIRs. All four keys satisfy their
VK-specific 100-bit floors. The J0 and J pins reproduce G2 because their
verifier inventories are unchanged and the child pins travel as checked
metadata. The old pairs appear above. New pairs and their measured security
levels follow. [Per-AIR key and security record](docs/reports/g3-keys.json).

| Layer | Cached commitment | VK pre-hash | Bits |
|---|---|---|---:|
| K | `[1993652955, 1456955960, 958621303, 402068833, 889829171, 972286818, 1814580443, 1018419490]` | `[420285056, 747108267, 1672040726, 1665732133, 568830762, 215068841, 1232727542, 347990927]` | 100.089831 |
| L | `[46626093, 426850937, 595126794, 164872565, 1958879495, 1531318526, 1732521459, 1934121154]` | `[1544626518, 115731052, 1402554227, 954913935, 1801354669, 1170411617, 1689215049, 535345251]` | 100.011720 |
| J0 | `[1718166424, 1687492513, 1253794183, 1383800397, 1194759339, 706531949, 1519843813, 485424261]` | `[622562332, 855038905, 1670662613, 868394345, 1854867981, 268845133, 1360643289, 1920647462]` | 100.107973 |
| J | `[806430794, 1077538467, 226330282, 919309199, 353870990, 1798220518, 173972236, 1191699077]` | `[998271216, 479479737, 1591843406, 379032479, 1988819754, 1471804765, 576059015, 1327720974]` | 100.107973 |

**Phase D kernel key regeneration.** The preceding G3 table is the baseline at
398f744. Range12 adds one required AIR and one bus. Changes to the kernel
constraints, slots, widths and AIR registration order change both K pins.
L embeds the revised K verifier. Its cached trace changes. Its stock
ProofShapeAir (index 19) enforces presence for each required child AIR. Range12
adds one such equation: its 57 columns and 78 slots now have 101 equations,
up from 100. L totals 1,992 columns, 637 slots and 2,668 scalar constraints,
up from 2,667. Its own cached expression count is 25,168, down from 25,179. J0 and J carry the child identities
in checked metadata and regenerate the same pin pairs. The table gives the
new values from the production key generators.

| Layer | Cached commitment | VK pre-hash | Security bits |
|---|---|---|---:|
| K | `[475510563, 1781757666, 1989349967, 125046419, 146995169, 1656310436, 1956337410, 1248561870]` | `[1213414517, 269026539, 1873130320, 591077940, 1605181792, 1951925831, 1350905939, 1076275516]` | 100.089831 |
| L | `[29086034, 1843489241, 1458076422, 606888742, 1629374792, 741927117, 56027956, 221831414]` | `[1909223477, 703610261, 1884761323, 817198431, 1932279477, 1731282206, 1236023835, 562826723]` | 100.011720 |
| J0 | `[1718166424, 1687492513, 1253794183, 1383800397, 1194759339, 706531949, 1519843813, 485424261]` | `[622562332, 855038905, 1670662613, 868394345, 1854867981, 268845133, 1360643289, 1920647462]` | 100.107973 |
| J | `[806430794, 1077538467, 226330282, 919309199, 353870990, 1798220518, 173972236, 1191699077]` | `[998271216, 479479737, 1591843406, 379032479, 1988819754, 1471804765, 576059015, 1327720974]` | 100.107973 |

K registers 225 AIRs (195 standalone and 30 groups) and 151 distinct bus
indices, previously 224 AIRs and 150 buses. Its 22,495 main columns, 9,206
interaction slots and 10,268 scalar constraints (per-AIR maxima of 646 columns,
643 slots and 644 scalar constraints) give 126,993 cached expression
rows in L. The G3 count was 153,918 and the earlier G2 count was 154,048.
The padded height falls from 262,144 to 131,072. With production app(24),
the VK-specific calculator gives 100.089831 bits for K, limited by WHIR.
L, J0 and J also clear the 100-bit floor. The serialized byte counts follow.

| Key file | Before bytes | Phase D bytes |
|---|---:|---:|
| J.pk | 549,142 | 549,142 |
| J.vk | 548,021 | 548,021 |
| J0.pk | 549,794 | 549,794 |
| J0.vk | 548,673 | 548,673 |
| K.pk | 2,779,838 | 2,367,744 |
| K.vk | 2,776,852 | 2,364,741 |
| L.pk | 621,390 | 621,290 |
| L.vk | 620,225 | 620,125 |

The artifacts contain the inventory for each AIR, every security term and all
eight before/after SHA-256 pairs. [Generated key record](docs/reports/proof-optimization/kernel-keys.json),
[serialized key digests](docs/reports/proof-optimization/kernel-key-files.json).

The current open-expression widths in BVAR, FVAR, SORT, CONST, APP, LAM,
PI, LET, PROJ, NAT, STR order are 22, 33, 22, 71, 52, 52, 52, 71, 74, 22,
22. Expression opening widths are 91 on import and 96 on export. LvlLeq
still uses 75 and 80. Each distinct operand node is charged once per piece.
Ordinary declaration AXSET accounting remains. Judgment support tables
contribute zero rows and zero compressions.

**Decision 98 measurements.** On the same Pi spine the only AXSET work
left is the ordinary declaration axiom store. The tables below count padded
main field cells, including Poseidon2. Each sample had four closed digest
rows, one export opening, five live declaration AXSET rows and zero support
rows. There are two closed sort bridge lookups in this fixture.

| Domains | Distinct open nodes | Open hashes | Declaration AXSET | Opening | Closed digests | Poseidon2 | Other | Total |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 1 | 5 | 214 | 1,676 | 192 | 138 | 4,816 | 132,870 | 139,906 |
| 8 | 19 | 988 | 1,676 | 192 | 138 | 19,264 | 139,814 | 162,072 |
| 16 | 35 | 1,932 | 1,676 | 192 | 138 | 19,264 | 147,750 | 170,952 |
| 32 | 67 | 3,820 | 1,676 | 192 | 138 | 38,528 | 163,622 | 207,976 |

At 32 domains the total fell from 830,528 to 207,976 cells. The review's
149,752 refers to the historical **one**-domain control with support enabled.
The previous 354,240 counts only the five set tables at 32 domains.

| Revised-key control | Padded main cells | Proving seconds | Scope peak bytes | Proof bytes |
|---|---:|---:|---:|---:|
| 1383 | 3,017,474 | 25.08 | 1,845,018,624 | 574,592 |
| 25900 | 2,492,884 | 24.69 | 1,843,036,160 | 512,416 |
| L | 30,102,956 | 18.41 | 3,803,103,232 | 474,738 |
| J0 | 26,187,728 | 15.85 | 2,069,585,920 | 408,442 |
| J | 15,030,756 | 9.50 | 1,204,727,808 | 311,034 |

Both K controls and the full 25900 K → L → J0 → J chain verified. With the
revised K the closed producer, consumer, mixed export and open producer
proved in 19.20, 24.12, 24.18 and 21.28 s. They used 137,714, 144,122, 144,502
and 139,972 padded cells and reached process peaks of 1,794,524, 1,877,972,
1,911,152 and 1,943,348 KiB respectively. Each proof verified both public
commitments against replay.

### 10.22 Recorded cuts and strict publication

For a single plain admission, observe the reference checker's successful
ranked and structural premise lookups. Start from the admission and traverse
the exact provider cone, stopping at providers already published. Select
only a Check, Infer, Red, DefEq or LvlLeq provider. For each candidate, copy
its remaining cone and the transitive store closure of its local rule fields
and boundary operands. This includes free-variable carried types, projection
owners, referenced slots with their interfaces, and axiom attributes. The last
piece keeps the complete type and value. Compact each store independently,
remap local ranks in increasing order, and replace the selected premise
rank by zero. A piece may import proof-only constants. All pieces must agree
on the full triple for every shared declaration address. An inductive block
always stays whole, with no judgment opening.

Choose a feasible candidate maximizing the number of rule rows removed
from the admitting cone per padded cell in the candidate. G3
sampled at most 32 evenly spaced providers per iteration and tried the
remaining providers if none fit. Section 10.23 adds a shortlist for large
row-limited sources. The cutter constructs actual padded kernel traces
for the candidates under consideration. It charges all tables, including
shared open DAG nodes and the compression table. Unused source rule rows
can disappear. Ordinary store and structural work can be repeated. This is
a greedy heuristic. Repeatedly cloning the source and constructing candidate
traces takes time, and carrying whole referenced slot interfaces adds rows.
One judgment export per producer and one K per piece simplify placement but
can add fixed proving costs. An over-budget single operation or final admission
is diagnosed with its rule, remaining rows, padded cells and budget. Failure
of this search does not establish an optimal lower bound. The implementation
needs the complete recorded certificate in memory before it can select a cut.

An executable G3 plan also measures the actual padded singleton and packed
traces before accepting them. A small rule or store count can hide large
auxiliary relations. The estimate-only command retains the S3 projection.
Assume mode can treat an over-budget declaration with a missing prerequisite
as an assumption. It attempts the cut only when the recording's imports are
available. Strict mode excludes the dependent unit and introduces zero
assumptions. The planner replays every piece. The glue check takes just the piece files,
matches judgment imports by typed commitments, equates their structurally
corresponding operands, merges compatible declaration slot interfaces and
allocates fresh store IDs in dependency order. It shifts the pieces' ranks
and rewires consuming premise ranks to the earlier local providers. Native
replay must accept the assembled ordinary certificate. The planner compares
the address, info and axiom-set digest with the unsplit replay and checks the
export against the importer's independent result. This check applies to cuts
of a single recording. The mixed-interface case in §8.14.3 remains open.

**Measured cuts.** The replay/debugger sample uses two saved Init v3
certificates from the passing 0/100 shard. Unit 3100 is
`_private.Init.Prelude.0.Fin.eq_of_val_eq.match_1_1` and 3400 is
`ByteArray.extract_same`. In the memory-bound runs the
normal limit of 250,000 rule rows is available but the K estimate is limited
to 1,828 MiB, equivalent to at most 1,198,372 padded cells at 112 bytes per
cell above a 1,700 MiB reserve. The quarter-row runs have 10,240 MiB. Neither
Init statement was linked into a published library by this experiment.
Every listed piece passed reference replay and the AIR debugger. Every
reassembled ordinary certificate passed replay with the original triple.

| Source | Budget | Unsplit rule rows / padded cells | Pieces | Sum of rule rows / padded cells | Padded work ratio | Cut selection, s |
|---|---|---:|---:|---:|---:|---:|
| idProof | 12 rows | 27 / 148,800 | 4 | 29 / 589,354 | 3.96× | 0.19 |
| 3100 | 1,828 MiB | 3,188 / 1,280,756 | 3 | 3,607 / 2,918,380 | 2.28× | 1.92 |
| 3400 | 1,828 MiB | 2,902 / 1,663,222 | 2 | 2,882 / 2,381,202 | 1.43× | 1.64 |
| 3100 | 797 rows | 3,188 / 1,280,756 | 9 | 4,089 / 5,430,318 | 4.24× | 4.83 |
| 3400 | 726 rows | 2,902 / 1,663,222 | 10 | 3,863 / 7,011,912 | 4.22× | 8.80 |

| Source / budget | Piece | Rule rows | Total padded cells | Opening cells | Open nodes / padded open cells | Closed bridges / padded closed digest cells | Poseidon2 cells |
|---|---:|---:|---:|---:|---:|---:|---:|
| idProof / 12 rows | 0 | 6 | 140,296 | 192 | 5 / 362 | 2 / 126 | 4,816 |
| idProof / 12 rows | 1 | 9 | 146,904 | 192 | 6 / 192 | 4 / 258 | 9,632 |
| idProof / 12 rows | 2 | 9 | 147,024 | 374 | 10 / 570 | 3 / 126 | 9,632 |
| idProof / 12 rows | 3 | 5 | 155,130 | 182 | 8 / 296 | 4 / 344 | 19,264 |
| 3100 / 1,828 MiB | 0 | 1,508 | 896,576 | 192 | 184 / 17,732 | 8 / 7,602 | 308,224 |
| 3100 / 1,828 MiB | 1 | 1,155 | 844,790 | 374 | 341 / 19,572 | 12 / 7,754 | 308,224 |
| 3100 / 1,828 MiB | 2 | 944 | 1,177,014 | 182 | 234 / 19,374 | 12 / 32,052 | 616,448 |
| 3400 / 1,828 MiB | 0 | 1,788 | 1,183,748 | 192 | 34 / 2,374 | 2 / 23,680 | 308,224 |
| 3400 / 1,828 MiB | 1 | 1,094 | 1,197,454 | 182 | 34 / 2,374 | 2 / 34,770 | 616,448 |
| 3100 / 797 rows | 0 | 462 | 483,892 | 192 | 92 / 5,484 | 4 / 6,226 | 154,112 |
| 3100 / 797 rows | 1 | 614 | 510,918 | 374 | 168 / 9,700 | 5 / 6,226 | 154,112 |
| 3100 / 797 rows | 2 | 512 | 646,526 | 374 | 170 / 9,700 | 5 / 7,602 | 308,224 |
| 3100 / 797 rows | 3 | 134 | 265,234 | 192 | 40 / 2,792 | 3 / 2,570 | 77,056 |
| 3100 / 797 rows | 4 | 523 | 663,914 | 374 | 229 / 17,996 | 8 / 7,602 | 308,224 |
| 3100 / 797 rows | 5 | 768 | 815,678 | 374 | 335 / 19,572 | 12 / 7,754 | 308,224 |
| 3100 / 797 rows | 6 | 90 | 263,454 | 374 | 57 / 4,708 | 5 / 2,842 | 77,056 |
| 3100 / 797 rows | 7 | 230 | 626,446 | 374 | 276 / 19,572 | 13 / 7,918 | 308,224 |
| 3100 / 797 rows | 8 | 756 | 1,154,256 | 182 | 235 / 19,374 | 13 / 32,216 | 616,448 |
| 3400 / 726 rows | 0 | 311 | 633,380 | 192 | 48 / 3,222 | 1 / 16,252 | 308,224 |
| 3400 / 726 rows | 1 | 199 | 304,566 | 192 | 21 / 1,718 | 1 / 3,172 | 77,056 |
| 3400 / 726 rows | 2 | 413 | 482,062 | 374 | 82 / 5,856 | 8 / 9,096 | 154,112 |
| 3400 / 726 rows | 3 | 691 | 805,740 | 374 | 45 / 3,118 | 1 / 17,628 | 308,224 |
| 3400 / 726 rows | 4 | 100 | 264,084 | 192 | 9 / 776 | 0 / 3,618 | 77,056 |
| 3400 / 726 rows | 5 | 435 | 483,272 | 192 | 53 / 4,678 | 1 / 8,630 | 154,112 |
| 3400 / 726 rows | 6 | 180 | 628,756 | 374 | 30 / 2,434 | 1 / 17,628 | 308,224 |
| 3400 / 726 rows | 7 | 725 | 1,142,988 | 738 | 133 / 11,656 | 8 / 23,508 | 616,448 |
| 3400 / 726 rows | 8 | 676 | 1,165,740 | 556 | 137 / 9,542 | 3 / 34,770 | 616,448 |
| 3400 / 726 rows | 9 | 133 | 1,101,324 | 182 | 100 / 9,290 | 2 / 34,770 | 616,448 |

The closed bridge count is the number of open BVAR, SORT, NAT and STR
rows that request a closed expression digest. Closed digest cells include
any ordinary declaration work sharing those tables. Poseidon2 also serves
both ordinary work and the boundary. Support-specific tables cost zero in
every row. The cost includes each table's padding and the fixed required
kernel tables. The quarter-row runs cost more than the census median of
1.95× at a quarter-size budget. Its model counted rule/store/hash work,
used a different selection of certificates and allowed several exports
per piece. The measured ratio counts actual padded K cells, including each
repeated fixed table. The memory-bound cuts use fewer pieces. The measured
greedy choices establish feasible cuts, without an optimality claim.

Reproduce a row with
`cargo run --release -p vlean-plan --example judgment_cut -- CERT quarter`
or use `250000 --memory-mib 1828` in place of `quarter`. Adding
`--prove-largest` proves and verifies the piece with the most padded cells.
In the quarter-row runs that piece was 3400 piece 8. Its 508,880-byte
production K proof verified both commitments in 19.82 s. Under the memory
bound, 3400 piece 1 was the largest at 1,197,454 cells. Its 527,200-byte K
proof verified in 20.14 s including proving and both commitment checks.
Peak RSS for that sample process was 1,822,672 KiB.

**Production proof from E.** At a limit of 12 rule rows, idProof required
four K proofs. The accepting worker found one completed certificate and
replaced a second, valid certificate left under the wrong input key.
The same real K commitments supplied four Links. Two J0 Replace proofs
and a recursive Replace composed the mixed transition. A unary recursive
Rearrange opened only the theorem leaf with its two siblings and dropped
all three temporary entries. One item and three path rows used 231 padded
item/path cells. The actual complete Rearrange context used 15,030,911
padded main cells. The final proof occupied 311,402 bytes.

| Job | Count | Worker seconds, in order | Largest worker scope peak, bytes |
|---|---:|---|---:|
| K | 4 | 20.51, 20.38, 19.68, 19.28 | 1,798,291,456 |
| L | 4 | 16.65, 17.30, 17.89, 17.64 | 2,319,138,816 |
| J0 Replace | 2 | 33.57, 33.22 | 4,283,252,736 |
| J Replace | 1 | 19.23 | 2,300,710,912 |
| J Rearrange | 1 | 14.50 | 1,198,055,424 |
| Final verification and publication | 1 | 5.76 | 581,332,992 |

The release end-to-end test took 265.33 s. Its final root is
`[361019930, 894047988, 31336967, 1605352820, 1117356637, 835892160, 1392375251, 1314140583]`.
The default native command and the strict-publication command both reported
`before_basis = empty`, `conditional = false` and an empty axiom bound for
idProof. The complete mixed layout with judgment leaves relabeled idProof
failed the strict interface check. A recomputed before policy filled with
the same labels failed to authenticate the mixed prefix. The actual closed
prior proof of that prefix verified. The verifier also rejected the wrong
conditional assumption policy in the PhaseA workflow.

A second E-rooted run placed idProof between the ordinary declarations
baseP and propAlias. Four K proofs were reused by their verified public
commitments and two new K proofs were produced. All six Links and ten Join
jobs used the actual new prefix. The nonempty-prefix Rearrange opened two
items with six path rows, consuming 564 padded item/path cells out of
15,031,244 padded main cells. The resulting three-declaration manifest
passed strict verification of idProof at
`[108249585, 770610652, 381234456, 12220004, 459137092, 1852867502, 185558255, 500929021]`.
The six K workers took 39.99 s in total including cache verification, the
Links 96.26 s, the Joins 214.49 s and final publication 5.82 s. The largest
worker scope reached 4,281,028,608 bytes. The run took 357.79 s. This covers
later ordinary admissions retaining their original insertion anchors.

**Regression.** The focused planner and verifier command passed 30 tests.
The circuit boundary command passed 42, the three native packages passed
98 and the isolated release workspace passed 525 across 52 targets in
2,406.80 s. Native corpus output matched the historical baseline byte for
byte. The 65-row PhaseA unsplit plan and manifest reproduced the pre-G3
files byte for byte. [Acceptance tails and review dispositions](docs/reports/reviews/g3-dispositions.md).

**G4 inputs and limits.** The 37,397/59,979 strict S2 count and the 37,664
S3 first-pass estimate are historical. G3 did not rescan or prove all of Init.
For a focused retry, obtain the full declaration name from the indexed
coverage record, include its recorded and replay-discovered prerequisites
in the selection, or start from a proved declaration-only base containing
them. Repeat `--name` for the required units. The planner reports exclusions,
including missing proof-only dependencies and failed recording limits.
Use a bounded memory scope and deadline around planning as well as the
existing per-proof workers.

```sh
vlean-plan plan EXPORT RUN --coverage COVERAGE --strict --name NAME \
  --base BASE/manifest.json --rows 250000 --record-rows 2097152 --memory-mib 10240
vlean-plan run EXPORT RUN
```

From E, omit `--base` and select the required closure. With a proved base,
compose its E-rooted transition with the extension at the root using the
§7.8 Replace driver and any required layer lifts. Audit the composed manifest
with the strict verifier. A coverage record or base manifest alone supplies
no unconditional proof. Inspect the selected declaration in the output
manifest because a strict plan can complete with exclusions. Unit 22756
(`Lean.Grind.Config.mk.injEq`) had a pre-S3 census recording of 221,112 rows dominated by
structural substitution. The pre-S3 raised-cap 26605 and 13263 recordings had
444,282 and 391,362 rows. The census found cuttable judgment providers in
all three. Full type/value residency, an indivisible structural operation,
the price of scoring many candidate cones and recorder timeouts can still
limit them. The figures above measure pieces with at most 1.2 million
padded cells. Larger candidates need their own bounded fit measurement.
[Saved census and cut candidates](docs/reports/judgment-census/twelve-certificates.md).

### 10.23 Focused Init recordings and strict coverage

The measurement uses the pinned 59,979-declaration Init export (58,547
admission units). The current recorder emits 204,256 rule rows for 22756,
439,733 for 26605 and 387,588 for 13263. Each completed native replay
matched the source export commitment. The two limits are 2,097,152 live
recorder rows and 250,000 rows per K. Recording each target gets 240 s and
3,072 MiB private memory. A K worker gets 10,240 MiB with swap disabled.
At 112 bytes per padded cell above the 1,700 MiB reserve this permits
79,953,920 cells. The three unsplit traces use 86,911,386, 119,479,664 and
114,651,844 cells respectively. An actual K proof remains the calibration
of the reserve for the table mix of its piece.

The focused driver starts from E, records the separate resource limits and
reconstructs strict membership in the declaration-only output. Proof workers
run consecutively in bounded scopes. The native-only sample measures a
certificate against its source export root, every cut piece against the
actual padded K tables, and the replay of the reassembled ordinary
certificate against the original triple. Per-unit success here still needs
a dependency-closed placement. For a split the direct pruning model reserves
up to 18 openings in a 59,979-unit canonical tree, including the retained
anchor and final declaration. It charges a padded item table of at most
35 items before padding and bounds the path rows by 18 times
(19 plus the ceiling of log base two of the piece count). Executable
publication uses the specific item paths and checks the actual recursive
context before proving.

At a four-row limit, the PhaseA `useAxiom` demonstration admits baseP,
baseProof and the theorem. Two physical batches consume both entry kinds.
Four fresh K proofs serve five K jobs, and five Links and eight Joins
(including two Rearranges) publish the three declaration leaves. The strict
verifier checks `before_basis = empty`, `conditional = false` and the
bound {baseP, baseProof}. The separate 12-row idProof run again verified
from E. Both are fixture results and contribute zero to Init proof coverage.
[useAxiom](docs/reports/judgment-split/small.json) and
[idProof](docs/reports/judgment-split/id-proof.json).

The strict verifier also accepted the Init theorem
`Lean.Grind.Config.mk.injEq` from E, with the exact axiom bound {propext}.
The declaration-only root covers 37 names. A dependency batch and the two
theorem pieces required three K proofs, three Links and five Join workers
including one Rearrange. The Rearrange used three postorder items, five
path rows and 564 padded item/path cells. The K peaks were 7.60, 2.29
and 7.30 GiB in order. Recording took 15.15 s, the separate native cut
screen took 37.52 s, executable planning took 114.90 s, the proof pipeline
took 494.23 s and strict verification took 26.21 s. Both theorem pieces
imported declarations. The admitting piece also consumed the earlier
judgment. [Proof stages, manifest members, root and theorem opening](docs/reports/judgment-split/unit-22756.json).

The reservation formula predicted 3,276 and 7,230 MiB for the two pieces.
Their workers used 2,345 and 7,470 MiB. The larger piece exceeded its point
estimate by 240 MiB and stayed 2,770 MiB below the scope limit.

Targets 26605 and 13263 recorded in 68.21 s and 61.06 s with sampled
private peaks of 1,149 and 1,001 MiB. The separate native screens took
181.88 s and 115.62 s, including source replay, padded sizing and glue-back.
The shared strict plan covered 1,674 declaration names in nine logical
admissions from E. Both target names occur in the manifest. The planner
repacked two over-budget trials (611 and 72 units). It took approximately
1,092 s and reached 4,305,868 KiB RSS. Seven ordinary dependency batches
and ten theorem pieces give 17 physical K jobs. The final two logical
admissions retain each theorem's complete type and value. The seven pieces
of 26605 have 104,495, 95,269, 192,095, 28,438, 137,124, 52,404 and
249,611 rule rows. The three pieces of 13263 have 163,910, 153,905 and
231,802. The original 360 s cut deadlines and the improved measurements
are saved separately. [Original limits](docs/reports/judgment-split/initial-cut-deadlines.json),
[26605](docs/reports/judgment-split/unit-26605.json) and
[13263](docs/reports/judgment-split/unit-13263.json).

Both target openings verified against the same declaration-only root from E
with the exact axiom bound {propext, Quot.sound}. Its proof pipeline took
2,993.29 s (49.89 min) and reached 8.78 GiB in its largest worker. It
produced 17 K, 17 Link and 23 Join proofs. The table separates each theorem
segment from prerequisite batches and the joins composing the whole root.
Stage times sum the actual workers. The Join column includes each theorem's
Rearrange. Peak is the maximum inside that theorem segment.

| Init unit | K / Link / Join | K seconds | Link seconds | Join seconds | Peak GiB | Strict verifier seconds |
|---|---:|---:|---:|---:|---:|---:|
| 22756 | 2 / 2 / 2 | 94.57 | 62.27 | 75.47 | 7.30 | 26.21 |
| 26605 | 7 / 7 / 8 | 342.54 | 239.63 | 321.57 | 8.12 | 25.67 |
| 13263 | 3 / 3 / 4 | 167.37 | 102.52 | 152.06 | 8.12 | 25.48 |

The 26605 Rearrange used three planned postorder items and six path rows (564
padded item/path cells). The 13263 Rearrange used seven planned postorder
items and 14 path rows (1,128 cells). The worker retained two openings for
22756, two for 26605 and four for 13263.
The worker measured 15,031,244 and 15,031,808 total padded main cells
respectively. Both verifications returned `before_basis = empty` and
`conditional = false`. Five batches of the shared plan proved mixed
declaration and judgment imports. [Per-piece workers, proof SHA-256 and strict verifier output](docs/reports/judgment-split/proof-summary.json).

Across the hard plans the K scope peak minus the reservation estimate
ranged from −1,661 to +786 MiB. Shared batch 0 used 8,365 MiB against
7,579 MiB estimated. The highest observed K peak was 8,993 MiB. The
margin for an estimate close to 10,240 MiB is unmeasured. The joint
planner overlapped the 22756 pipeline and its verification. The target
recording started with 1/5/15-minute load averages around 28/22/14 on
16 cores. The earlier 22756 plan and proof lack load samples.

For unit 26605 the original stride search reached the 360 s deadline.
In an instrumented run, after scoring 224 candidates it had reduced
439,206 reachable rows to 429,292. Many sampled providers have fewer than
100 rows while large structural cones survive. Ranking solely by rows with
a unique consumer also repeatedly proposed cones above the row limit.
The revised cutter computes a conservative removable subtree size by
charging a provider only to its unique consumer, and estimates inclusive
cone sizes with 32-register HyperLogLog sketches over the observed
premise graph. At four sizes up to half the remaining work or the K row
limit, whichever is smaller, it tries the two largest exclusive subtrees
whose estimated inclusive size is within that threshold. The shortlist is
used for sources over the K row limit with more than 4,096 remaining
judgment providers. Materialization, native replay and actual padded
fit decide every candidate. When a shortlisted candidate leaves a final
admission within both limits, choose the pair with the fewest total padded
cells. Otherwise use the previous removed-rows-per-cell score. The stride
and exhaustive fallback still apply if the shortlist has no feasible cut.
This describes the G4 cutter. In G6 the first pass evaluates the top candidate
at each scale. It evaluates each scale's runner-up only if none of the first
candidates fits. It also defers rebuilding the remaining admission while its
rule-row count alone exceeds the budget.
The estimates affect selection only. Candidate construction now copies
only the selected rule rows.

With inclusive and exclusive size estimates, 26605 completed in seven
pieces using 269,159,572 padded cells. Including the fitting admission
in the score retained seven pieces and used 268,937,064 cells, a reduction
of 222,508 (0.08%). The larger measured benefit was completing cut
selection and glue-back within the deadline. [Same-source comparisons](docs/reports/judgment-split/26605-cut-comparison.json).

| Unit | Pieces | Padded K cells, whole → split | Expression rows, whole → split | Declaration imports, whole → split | Open nodes / padded cells | Closed bridges / padded closed digest cells | Opening cells |
|---|---:|---:|---:|---:|---:|---:|---:|
| 22756 | 2 | 86,911,386 → 66,521,396 | 142,676 → 151,457 | 12 → 24 | 6,912 / 450,808 | 20 / 85,468 | 374 |
| 26605 | 7 | 119,479,664 → 268,937,064 | 202,411 → 418,369 | 375 → 2,203 | 5,567 / 402,924 | 45 / 1,956,232 | 2,062 |
| 13263 | 3 | 114,651,844 → 175,553,712 | 179,167 → 261,184 | 311 → 916 | 3,003 / 243,668 | 23 / 612,036 | 748 |

These native replays cost 0.77×, 2.25× and 1.53× the unsplit padded work.
For 22756 the 248-column expression table pads its 142,676 live rows to
2¹⁸ rows. The pieces pad their expression rows to 2¹⁷ and 2¹⁵, saving
24.38 million cells in that table. Live rule rows grow 7.6% and live
expression rows grow 6.2%. The unsplit trace exceeds the K ceiling, so the
0.77× ratio compares padded cells only. For 26605, the seven pieces re-intern over twice as many
expression rows and bring in nearly six times the original declaration
imports. Poseidon2 grows from 4,931,584 to 29,589,504 cells. For 13263
it grows from 4,931,584 to 14,794,752. Tables of padded height at most
16 occupy 31,028, 239,880 and 130,064 cells across the respective cuts,
including their live rows. Counting rows with no active selector in these
small tables gives 8,578, 62,657 and 37,927 actual padding cells. The same
counts before cutting are 3,941, 8,663 and 12,272. All twelve physical
piece sizes reproduced from the durable plans. [Small-table padding by piece](docs/reports/judgment-split/small-table-padding.json).
These allocations overlap the relation-specific
totals. Materialized store rows count repeated work across pieces. The
timings do not isolate the cost of each repeated import. [Whole traces and all piece costs](docs/reports/judgment-split/hard-cut-costs.json).

The S3 records carry rule and store counts and export roots. Their saved
graph tracks syntactic references. Both omit the per-import triples required
to replay a strict packed plan from E. Recomputing the first-pass closure
reproduces 37,664. For a current lower bound, all 17 archived S3 packed
certificates in the matched prefix were replayed and costed with the current
kernel. Each import core is available from earlier packed exports, and each
public member address matches the packed manifest. The 3,450 units cover
3,911 declarations and the largest batch has 72,451,788 padded cells. The
S3 recursive proofs use older keys. [Packed replay records](docs/reports/judgment-split/prefix.json).

A closing metadata pass read the pinned export with the importer and compared
the name, address and core of every prefix export, including the 2,343 names
outside the verified hard plans. It checked all 4,562 interfaces touched by
prefix and individual native replays. The core commits to the declaration's
info and axiom set. [Importer comparison](docs/reports/judgment-split/interface-audit.json).

The original G4 recording groups retain their launch commits. Three groups
and the target recording started in dirty checkouts. Their original executable
hashes were not captured. The expected-key labels were added after the
measurements. The production pin test regenerates the keys, and strict
verification of the saved proof bytes authenticates the two published roots.
The 2,368 additional names in the evidenced floor have native replay and
padded-trace fit evidence. [Provenance and record derivations](docs/reports/judgment-split/derivations.md).

The certainty set includes the top 30 by declarations freed alone in the
S3 first pass and the earlier companion top 30, with two units in common.
The remaining capped units are stratified by prior retries. For stratification
each unit is labelled by the last observed successful size in the archived
passes if any, and otherwise by whether its longest failed attempt lasted
at least 60 s. Selection uses Python's `Random(2026112104)` and sorted
populations. These historical measurements only select the sample. Coverage
can share a failed ancestor across thousands of declarations, so each model
draw assigns one outcome per untried unit, then closes the graph. The model
conditions on the first-pass successes fitting, and on the graph augmented
by the replay imports actually measured here. The 95% predictive interval
uses a separate Jeffreys beta posterior in each stratum. Unmeasured
proof-only imports and a systematic change in recorder behaviour are
outside that interval. [Frames and selected units](docs/reports/judgment-split/sampling.json).

Every import address recovered from the individually fitted targets and
sample had a provider in that unit's syntactic transitive closure. The
published count also checks agreement of measured core digests at shared
addresses. The first-pass singleton files lack that per-import comparison
for the rest of the graph.

The earlier census estimated that 98.9% of individual Init units would
record and fit or split under a converted rule/store budget. A strict
declaration count also needs every prerequisite and the actual padded
cost of each K. Each shared blocker is counted once when drawing a
scenario and can exclude many dependent declarations. [Earlier per-unit census](docs/reports/judgment-census/coverage.md).

**Measured units.** The 102-unit native campaign took 84.78 minutes wall
time including lock waits. The first 48 used three recorder workers and
the remaining 54 used five. All had the same per-unit limits. The three
target demonstrations bring the total screened to 105, including one
historical first-pass success in the companion ranking. The table counts
admission units. Fit includes glue-back and prune-table sizing for cuts.

| Selection | Units | Fit whole | Split and fit | Recorder 240 s | Cut search 120 s |
|---|---:|---:|---:|---:|---:|
| Union of the two top-30 rankings | 58 | 46 | 6 | 3 | 3 |
| Prior whole success, draw from 2,705 | 12 | 12 | 0 | 0 | 0 |
| Prior large success, draw from 24 | 12 | 0 | 9 | 3 | 0 |
| Prior failure under 60 s, draw from 1,127 | 12 | 4 | 1 | 7 | 0 |
| Prior failure at least 60 s, draw from 157 | 8 | 4 | 0 | 4 | 0 |
| Three named hard targets | 3 | 0 | 3 | 0 | 0 |
| **Total** | **105** | **66** | **19** | **17** | **3** |

The S3 top 30 alone gave 29 whole fits and one cut deadline. The companion
top 30 gave 18 whole fits, six split fits, three recorder deadlines and
three cut deadlines. No screened unit exhausted its raised live-row or
private-memory cap, demonstrated an indivisible over-budget rule, exceeded
the inductive-block budget, or failed for another cause. The first-pass
capped population contains 4,049 theorems and 24 definitions. The 605
inductive blocks passed the first-pass recorder.

The 17 recorder deadline indices were 3564, 3566, 3679, 4275, 4285,
4321, 5052, 7249, 7993, 17648, 18841, 24665, 34333, 46862, 50717,
50785 and 56673. A separate Lean v4.36.0 C++ kernel measurement ran
`Kernel.Environment.addDeclCore` seven times per unit with fresh caches and
checked negative controls. Across these 17 units, the three cut deadlines and
the three proof targets, the per-unit minimum was 0.24–84.19 ms. For example,
34333 checked in 0.24 ms, 56673 in 5.48 ms and 7993 in 49.46 ms. Several
240 s recorder attempts used under 60 MiB and none reached the live-row cap.
In the G4 model these recorder deadlines blocked 5,382 names when all other
units were assumed to fit. G6 located repeated construction and rollback
of witness rows on all 17 units. The revised recorder finished 16 of them.
Section 10.24 gives the measured memory and cut limits that remain.
[Native kernel measurements and controls](docs/reports/judgment-split/native-kernel-timing/report.md).

The three cut deadlines were
7302 (385,872 source rows), 18394 (538,877) and 24423 (324,141). The last
complete iteration reported 263,296, 444,721 and 264,764 remaining rows.
The record for 18394 includes a second 120 s screen with the revised cutter.
The G6 selector subsequently found fitting splits for all three within the
same 120 s deadline (§10.24). No observed failure establishes a need for a new judgment kind.
[Per-unit observations, caps, peers and elapsed times](docs/reports/judgment-split/sample.json.gz).

**Strict coverage.** Current replay and fit evidenced **4,051 of 59,979**
declarations. The union of the packed prefix and the two current hard plans
contains 4,026. Another 25 have compatible available import cores and a
measured fitting admission. Fifty-six further local fits still lack a
confirmed prerequisite, and 51,892 names have only historical first-pass
evidence. The other 3,980 names belong to 3,960 unscreened capped units and
the 20 observed recording or cut deadlines. The evidenced count is 33,346 below the historical
S2 projection and 33,613 below the S3 first-pass projection. Those broader
figures use historical singleton rows, estimated costs and syntactic edges.
The evidence floor includes 3,911 names from S3 recordings replayed and
costed with the current kernel. Those recordings were made with the earlier
recorder and provide no current-key proof receipt of their own. The
evidence index records the distinct status of every public member's unit.
[Full evidence index](docs/reports/judgment-split/g4-evidence-index.ndjson.gz).

The median **projected** count is **50,694 of 59,979** (84.52%), an increase
of 13,297 against S2 and 13,030 against S3. The 95% conditional predictive
interval is **46,304–52,149** in 1,000 draws with the Jeffreys prior. The
independent verifier obtained **49,488 (45,337–51,881)** with a uniform
Beta(1,1) prior. The archived driver's own seed gives 49,627
(45,708–51,975) under that prior. With 8–12 random draws per stratum, uncertainty in the
success rates accounts for most of the interval width. Giving members of the same
namespace a shared outcome within each stratum (first two name components,
or the module prefix before `.0.` for private names) gives a median
of 51,497 and an interval of 47,717–52,875 in 500 draws. Of 3,969 capped
units outside the individual screen, nine have packed evidence and 3,960
remain unmeasured. Under the same graph and first-pass assumptions, setting
all unmeasured outcomes to fail gives 40,794. Setting them all to fit gives
54,515. The observed recorder deadlines alone then block 5,382 names, and
the cut deadlines alone block 213, with 131 in both closures.

The independent verifier sampled 50 first-pass successes outside the G4
records, including 20 uniformly, 20 from the top decile by rows and 10 from
the slowest percentile. All 50 reproduced their rule counts and export roots
and fit one K. In a separate sensitivity run, a 0.5% independent failure
rate among first-pass successes lowered the median to 46,820. A failed
prerequisite can exclude many other units. [Independent G4 verification](docs/reports/reviews/g4-independent-verification.md).

This projection is conditional on 240 s for recording and 120 s for sampled
cut search. Four recorder-deadline units have historical successful emissions
longer than 240 s. These took 1,460.7 s (3564), 1,325.0 s (7993), 320.3 s
(4321) and 269.8 s (3566). The common deadline measures availability at a
single operating budget. Those four exclude 5,183 names if all other units
fit. In the reviewer's 400-draw sensitivity study the median moved from
50,409 to 51,139 when those four were assumed to fit, and to 51,529 when
all 12 sampled prior-large units were assumed to fit. These scenarios add
no current replay evidence. The two reported medians use the upper middle
order statistic. A different seed and 2,000 independent draws gave 50,738
with interval 46,179–52,190. Namespace sensitivity uses the same posteriors
and does not account for a smaller effective sample size under clustering.
[Independent derivations and deadline sensitivity](docs/reports/reviews/g4-results.md).

On the historical modelling basis the successive closures are 37,664
(first pass), 40,104 (whole admissions after row or memory caps), 40,146
(also after a first-pass recorder deadline), 40,760 (additional packed
prerequisites) and 40,794 (also the measured splits). This order attributes
34 additional names to measured splits after their packed prerequisites
are included. The 40,794 is a model that assumes every first-pass success
fits and every unmeasured capped unit fails. Changing the order changes marginal contributions because
blockers are shared. Earlier cap type identifies the retry cohort. Both
the recorder and its deadlines changed. [Count, input hashes and attribution](docs/reports/judgment-split/g4-count.json).

**Original G4 cost estimate.** The representative median draw repacks ready admissions
under the same row and memory ceilings, preserves whole inductive blocks,
and places split units in their own logical admissions. Costs of unsampled
successful retries are drawn from successful peers in their stratum. Nine
units measured only inside packed groups need singleton cost donors for
this forecast. Restricting their donors to measured whole fits gives
5,299 proofs and 62.01 proof hours, against 5,303 and 62.05 in the original
draw. Summed singleton costs approximate ordinary packed stores.
For Link timing, an ordinary batch charges its external provider units.
A split charges repeated declaration imports and one judgment import
per producer. The executable plan uses every actual occurrence, including
additional uses of a judgment or members of the same block.
The representative draw charges 382,564,727 rule rows across its physical
batches. The estimated 1,538 logical batches need **5,303 proofs** across 1,654 K, 1,654
Link, 1,653 binary Join and 342 unary Join including 88 Rearranges. The
model uses section 10.19's machine timings and the median measured Init
Rearrange time. It gives **about 62 proof hours**. Including certificate
generation, placement, worker overhead and publication gives **about 86 hours**.
The additional planning allowance uses the 35.11 s, 300-unit strict slice,
1.60 hours of estimated cut and glue work and 6.69 hours of recorder search
above the historic row charge. Repeated search in speculative packed trials
and unobserved proof-only edges remain sources of uncertainty. On the shared
1,478-unit plan a lower-bound application of the planning model gives about
536 s compared with 1,092 s under the observed contention. The planning
component of the 86-hour forecast could differ by roughly a factor of two.
This estimate
covers the reachable declarations in the sampled scenario. A time to a
59,979-member root requires recordings and fits for today's unresolved
classes. [Machine calibration](docs/reports/judgment-split/planning-300.json).

The independent review calibrated against all 17 measured prefix batches.
After packing, the measured traces occupied 1.08–1.49 times the cell estimate
from the packed rule and expression counts (median 1.33). Applying a
1.30–1.45 multiplier directly to the G4 forecast gave about 6,200–6,900
proofs, 74–82 proof hours and 99–109 hours end to end. The planner forecasts
a batch before store interning, when only the sums of its singleton sizes
are available. At those inputs the same 17 actual cell counts were
0.54–0.95 times the estimate (median 0.83). For example the first prefix
batch had 143,047 summed singleton expressions and 82,479 packed
expressions. The central recalculation uses the summed-input factor for
multi-unit batches, direct measurements for known singletons and a separate
singleton calibration for unmeasured ones (1.15 on 85 G4 fits). On the
original G4 median draw the matched-input recalculation gives **5,303 proofs,
60.11 proof hours and 84.06 h end to end**, including 8.84 h of additional
planning. The row ceiling keeps the original logical batch count at 1,538.
Using the packed-layout multiplier of 1.33 directly gives 6,321 proofs,
75.32 proof hours and 100.80 h. The prefix consists of early
Init declarations with substantial sharing. These ratios are empirical,
and both forecast sensitivities depend on how much later batches share.
[Independent verification](docs/reports/reviews/g4-independent-verification.md)
and [peer review of the calibration inputs](docs/reports/reviews/g6-forecast-and-cuts.md)
and [recalculated original G4 draw](docs/reports/recorder-search/g4-recalibration.json).

**G4 actually proved and joined 1,683 distinct Init names out of
59,979** (2.81%). The two strict roots cover 37 and 1,674 names with 28 in
common. This is the union of two verified publications. Its numerical
differences from S2 and S3 are −35,714 and −35,981. Those historical counts
estimated eligible declarations. The small PhaseA proofs do not contribute
to the Init numerator. [First strict manifest](docs/reports/judgment-split/manifest-22756.json.gz)
and [shared strict manifest](docs/reports/judgment-split/manifest-26605-13263.json.gz).

**Acceptance.** The separately identified build reverified both proof hashes
and all three strict openings. It also replayed and fitted the five
individually evidenced admissions from the early dirty recording groups.
Unit 1529 again needed two pieces. Units 1579, 1712, 2493 and 5140 fit whole.
All five reproduced their original import and export cores. The read-only
count check reproduced both outputs, and three negative tests rejected
changed evidence. The isolated release workspace passed 526 tests across
52 targets in 2,521.16 s, with three ignored. The K, L, J0 and J pins and
section 7.3 are unchanged. [Acceptance transcript](docs/reports/judgment-split/acceptance.txt)
and [independent review dispositions](docs/reports/reviews/g4-dispositions.md).

G7 measured a new 241,729-row singleton for 26605. The G4 piece counts
above describe the retained strict proofs. The same three openings remain
valid under the original keys.

### 10.24 Recorder search on the G4 deadlines

On the pinned Init export, the Rust port finished the decision for all 17
declarations in 0.78–99.53 ms. Each G4 recording then exceeded 240 s. During
the first 12 s of a repeat with CPU sampling, every unit spent most of its
samples inside a speculative recursor reduction. That attempt may normalize
a major premise, including its projections, before discovering it cannot
select a computation rule. The enclosing transaction rolls back the witness.
A subsequent cheap or full reduction can request the same work again.
[Per-unit decision times and loads](docs/reports/recorder-search/baseline.ndjson).

In separate 8 s runs, rollback removed over 93% of attempted rows on every
unit, and over 98% of failed iota/projection lookups had an expression and mode
seen earlier in the same run. Structural expansion touched literals at most
three bits wide on 34333, six bits on 56673, three on 4275 and one on 4285.
The measurements locate the early bottleneck in repeated reduction attempts.
The catalogue already has digit-based rules for literal powers and arithmetic.
[Counter measurements](docs/reports/recorder-search/counters.ndjson)
and [sampling method](docs/reports/recorder-search/method.md).

The simple-admission reconstruction oracle remembers an unchanged application
or projection and the refusal reported by that reduction. Its key includes
the expression handle and the delta flag. One oracle sees a single parameter
scope, declaration environment and growing expression arena. The cache has
no rank or row to invalidate on witness rollback. An error exits before
insertion. A fresh oracle starts each admission, and checkers used with
temporary family environments have this cache disabled.

Sixteen of the 17 admissions now emit in 0.13–16.61 s and replay against the
pinned importer with equal cores. Seven fit one K proof. Seven split into two to thirteen fitting pieces.
Units 3566 and 7993 still reach the 120 s cut-search deadline. Two of the
successful splits needed the revised selector, including 3564, the former
deadline with 4,623 downstream names in the G4 single-blocker scenario.
Unit 3679 exceeds the recorder's size budgets. The verifier raised the
private-memory limit to 8 GiB and the live-row limit to 8,388,608. Emission
took 50 s and retained 2,455,939 rule rows at a sampled peak of 6.39 GB.
Replay matched the pinned import and export cores. Memory tracked the retained
derivation, whose row count alone exceeds the standard 2,097,152-row cap.
The cutter exhausted its separate 8 GiB memory scope on that certificate.
The count retains the failure under the standard 3,072 MiB recorder cap.
[Independent verification, §G](docs/reports/reviews/g6-independent-verification.md).

All 30 control certificates matched their stored bytes.
[Per-unit results and loads](docs/reports/recorder-search/results.md),
[control comparisons](docs/reports/recorder-search/controls.md) and
[memory-limit samples](docs/reports/recorder-search/memory-limit.ndjson).

The revised selector evaluated one top-ranked provider per scale before
trying neighbouring alternatives. With exact replay, sizing and glue-back,
the three original cut deadlines all fit. On the verifier’s run, 18394 took
108 s, only 12 s inside the 120 s deadline. Its classification is sensitive
to host load. Among forty new fixed-seed draws
from the prior failure strata, sixteen of twenty long failures and fourteen
of twenty short failures fit. The other ten reached four cut deadlines and
five recorder private-memory limits, or exited during emission (one unit).
A separate uniform sample of fifty historical-only units reproduced every
first-pass export root and rule count. All fifty fit one K. These observations
enter the count with their actual native interfaces.
[Cut and timing comparisons](docs/reports/recorder-search/results.md),
[additional failure strata](docs/reports/recorder-search/extension.md) and
[first-pass sample](docs/reports/recorder-search/first-pass.md).

The two large G4 proof targets were also cut again under their original
360 s target-screen budget. For 13263 both cutters produced three pieces
with 175,553,712 padded cells. For 26605 the new selector produced eight
pieces with 263,754,212 cells. G4 produced seven with 268,937,064.
The forecast uses the new sizing. The two published roots used their
original executable plans.
[Before and after cuts, core checks and dispatch loads](docs/reports/recorder-search/hard-recut.md).

| Init names out of 59,979 | G4 | G6 | Change |
|---|---:|---:|---:|
| Current replay, measured fit and import closure | 4,051 | **4,071** | +20 |
| Model in which every first-pass success fits and every unmeasured capped unit fails | 40,794 | 40,842 | +48 |
| Conditional projection, Jeffreys median | 50,694 | **52,316** | +1,622 |
| Actually proved and joined from E | 1,683 | **1,683** | 0 |

The replay-and-fit floor includes 3,911 names from earlier S3 recordings
replayed and sized with the current kernel. The proof count comes from the
same two verified roots. Among the 14 newly fitting units, 3564 and 4321
have fully evidenced prerequisite closures. Including the target, these
contain at least 1,480 and 1,367 admission units respectively in the
syntactic graph augmented by measured G6 imports. G6 stopped at replay,
sizing and glue-back for these units. A strict run from E had no measured
plan within the 15-minute demonstration budget. The conditional 95% predictive interval moved from
46,304–52,149 to **47,107–53,970** (+803 and +1,821 at the endpoints).
It assumes that first-pass successes still fit and uses the 240 s recording
and 120 s cut screens for the failure strata. The uniform-prior median is
50,687 (46,032–53,596). Across the original and additional draws, 23 of
28 long-failure units and 26 of 32 short-failure units fit. Shared
prerequisites and uncertainty about the other strata still affect the
interval. Outside the 4,071-name floor, 133 names have a measured fit but
still lack an evidenced prerequisite. In separate scenarios where every
other unit fits, the six current cut deadlines block 5,152 names and the
six recorder memory limits block 3,596. Their closures can overlap.
[Count and input identities](docs/reports/judgment-split/count.json).

For the projected population of 52,316, one draw of costs borrowed from
measured units gives 1,861 logical batches and **9,111 proofs**. Resampling
each stratum's donor pool gives **6,512–11,905 proofs**, with median 8,669
over 30 fixed seeds. The single draw costs about **97 proof-hours (75–124)**
and **127 hours end to end (roughly 100–160)**. The time ranges use the
second through twenty-ninth ordered results and hold the additional planning
allowance fixed. The proof-count range uses all thirty results.
The cost rose from G4 because the projected population includes more recovered
units whose borrowed costs require more pieces (1,654 to 2,679 K jobs), while
the 250,000-row cap governs placement in all 17 measured calibration batches.
Their cell counts fit below the ceiling. The packing factor is 0.83 on summed
singleton inputs and the singleton factor is 1.06. Additional planning falls
from 8.84 to 8.21 h, including 4.60 h for cut search and glue and 3.04 h for
excess singleton recording.
[Cost and fixed-seed draws](docs/reports/judgment-split/count.json) and
[independent cost calculation](docs/reports/reviews/g6-independent-verification.md).

The G6 2,455,939-row result for 3679 is historical. With G7 emission
its complete certificate has 76,950 rows and fits one production K proof.

### 10.25 G7 whole-unit measurements

The decision and emission sources at b4f87b8 recorded and replayed 58,546
of the 58,547 Init units against the pinned export. Every recorded unit has
a measured unsplit K layout. The largest replayed certificate and measured layout belong to 4411,
a private Array.extract_append proof with 1,885,335 rule rows and 485,083,524
padded cells. Its stacked width is 29 of 2,048, its tallest table has
1,048,576 of 16,777,216 rows and it has 170,898,800 lifted interactions
against the field order 2,013,265,921. All layouts satisfy the production VK's size constraints.
The 1,700 MiB plus 112 bytes per cell formula gives 52.26 GiB (56.11 GB)
for 4411. This is an extrapolation beyond the real proof below.

All 59,978 locally recorded names fit at the 53,513 MiB threshold. After dependency closure,
59,977 of the 59,979 Init names fit at this capacity, at 64 GB and at 192 GB.
Unit 48690 exhausted 12 GiB while emitting its UTF-8 surrogate proof. Its
missing certificate blocks two names. Native checking took 572.11 ms. At
four million live rows its recorder had 2,591,316 instantiation witnesses,
2,845,800 undo entries and the same 97 unfolded constants as the port.
Emission was composing iota reductions. Relative to 4411 it took 1.84 times
the native milliseconds and 1.85 times the port calls. From 6.2 GB charged
at four million live rows the independent verifier inferred it might exceed
eight million unfinished rows at 12 GiB and estimated 220–380 GB unsplit.
The matching unfolded constants exclude the projection anomaly.

A count-only admission completed 48690 with 6,656,030 retained rows, the
largest Init count. Its measured live high-water mark of 6,655,722 supersedes
the eight-million-row inference. The count took 48.45 s at 3.49 GiB peak RSS.
Its 4,307,178 instantiation rows help explain 7.08 rows
per port call versus a 4.4 median. The large-unit regression gives 1.83
billion padded cells and 206.76 GB unsplit. The cell and RAM figures are
extrapolations. This makes 48690 probably the largest declaration by RAM.
The count-only diagnostic provides neither a replayed certificate nor a K
layout, so 48690 and its dependant remain outside the 59,977 recorded closures.
[Completed histogram and comparison](docs/reports/init-row-census/report.md#unrecorded-units).

The 99%, 99.9% and 100% thresholds for
recorded closures are all 52.26 GiB. Shared Array and Vector extraction proofs
occur at that threshold for 3,284 names. Of 58,439 paired baseline counts,
4,563 came from the first census itself (492,414,068 to 293,464,223 rows).
It reused 53,876 earlier recordings (118,876,765 to 106,777,327). Across
both sources the reduction was 611,290,833 to 400,241,550. The median
among units of at least 100,000 rows is 4.38 rows per port decision call.
[Rankings, per-AIR ceilings, RAM budgets and blockers](docs/reports/init-row-census/report.md).

At the 10,240 MiB / 250,000-row worker, the G7 strict evidence floor and
model each cover 54,315 names. The Jeffreys projection is 55,463 with a 95%
predictive interval of 54,337–56,197. The uniform prior gives 55,501
(54,362–56,196). The three retained G4 targets still verify and account,
with their roots' other declarations, for 1,683 actually joined names.
The G6 floor, model and Jeffreys projection were 4,071, 40,842 and 52,316
(47,107–53,970). The new standard-worker model gives 4,531 proofs
(4,342–5,307), 53.0 proof-hours and 67.9 hours overall. The G6 point
estimates were 9,111 proofs, 97.5 proof-hours and 127.5 hours overall.
The standard-worker proof-count range uses the extrema of 30 draws. Hour
ranges use their second and penultimate values. On the same projected population,
the independent verifier gives an unvalidated 192 GB range of 150–270 proofs,
11–19 proof-hours and 19–28 hours end to end. On all 59,977 reachable names,
the unvalidated point model gives 177 proofs, 12.5 proof-hours and 21.6 hours.
The unvalidated 192 GB scenario charges each packed batch 41–70% of the sum of
its members’ measured singleton cells. The largest is modeled at 1.70 billion
cells against 2.88 billion summed. Batches fill RAM with zero headroom. They
carry up to 3,149 imports and 7,277 exports. The largest measured Link had 303
imports and one export. RAM and K time per cell are extrapolated 13 times beyond
the calibration proof. Validation requires one packed K batch of at least one
billion padded cells and one Link with about 3,000 imports.
[Priors, packing assumptions and cost ranges](docs/reports/init-row-census/report.md#strict-coverage-and-modeled-proof-cost).

The extended K calibration proved and verified unit 3949 in one batch. Its
130,460,776 padded cells took 14,206.5 MiB peak RSS against a prediction of
15,634.7 MiB. The certificate came from the first census. The production
presets and VK-specific bounds in §10.21 apply to this run.
[Method and figures](docs/reports/init-row-census/report.md#g7-unsplit-k-calibration).

### 10.26 G8 splits and machine RAM for Init

**32 GB is a reasonable single-host size for the pinned Init export.** The
largest measured requirement was the complete 48690 recorder at 16.53 GiB,
including its loader. The verified 4411 publication peaked at 7.20 GiB for K,
3.84 GiB for Link and 3.70 GiB for Join. Ten surrogate K pieces had already
verified when the owner stopped the proof run; their maximum was 7.32 GiB.
The G8 result for 48690 is the full recorded admission and 105 independently
replayed pieces. There is no composed declaration proof for 48690.

| Nominal machine GB | Expected end-to-end coverage | Single K allowance (GiB) | Units fitting whole | Units requiring cuts | 10 GiB proof workers by RAM |
|---:|---|---:|---:|---:|---:|
| 16 | Record 48690 (16.53 GiB) and cut it (12.17 GiB RSS) on another host | 10 | 58,451 | 96 | 1 |
| 30 (current machine class) | All units expected | 23 | 58,453 | 94 | 2 |
| 32 | All units expected | 25 | 58,453 | 94 | 2 |
| 64 | All units expected | 55 | 58,453 | 94 | 5 |

The capacities use decimal GB with a 4 GiB reserve, rounding the remaining
per-process allowance down to whole GiB. The current host reports 30.60 GiB
in Linux. The table counts 58,547 admission units comprising 59,979 names.
The single-worker column keeps the 250,000-row cap for whole units. With a
10 GiB cap on every worker, the split count stays at 96 on every machine.
At 23 GiB or more, units 19360 and 22756 also fit whole. If RAM alone limits
a whole unit, the four rows instead admit 58,475, 58,529, 58,533 and 58,546
whole units respectively. The concurrent slot counts are capacity estimates.
Recording and proving ran sequentially, with each worker in its own scope.
On a nominal 16 GB host, 10.90 GiB remains after the reserve. Both the
48690 recorder and its cutter exceed that allowance.

The 95 oversized G7 recordings are all theorems. Adding the newly recorded
48690 gives 96. Excluding 4411 and 48690 leaves 94 ordinary-worker cut
searches. All 605 inductive blocks fit whole; the largest by cells, unit
16928, takes 9,541 rows, 4,292,422 padded cells and a modeled 2,159 MiB.
Unit 8197 is largest by rows, at 11,413 rows, 4,169,974 cells and 2,146 MiB.

89 of the 94 other theorems have a replayed plan within 150,000 rows and a modeled
10,240 MiB per piece. The overall deadline interrupted one search and left four
units unattempted. Together with 4411 and 48690, 91 of 96 oversized units have
measured cuts totaling 519 K pieces. Coverage of the five remaining units is
extrapolated from similar theorems. Combining observed plans with the two target
occupancy and duplication scenarios gives roughly 534–540 K pieces over all 96,
about 1.28× their original rows and 1.91× their original padded cells. The largest
planned piece requires 9,599 MiB under the K model. These are planning estimates.
The widest planned interface has 1,325 entries (unit 36196). Link RAM beyond 1,211
entries is extrapolated. [Per-unit
survey](docs/reports/judgment-split/g8/survey.md).

The cutter replays a saved ordinary certificate and follows the premise providers
used by the admitting row. It visits them in depth-first postorder. A judgment is a
candidate boundary when the sum of its prerequisite weights, counting shared paths,
reaches 512 rows. Smaller judgments and structural premises stay with their
consumers. Consecutive candidates share a piece until adding another would take it
over the row target. A later use of a judgment assigned to an earlier piece adds an
export there and an authenticated rank-zero import at the use. A piece may export
several judgments. Each piece carries its own restricted stores and undergoes native
replay and actual K trace generation. If the padded layout exceeds the memory model,
the planner subdivides the affected group and preserves its required outputs.

For unit 4411 the search targeted 150,000 rows per piece with the ordinary upper
limits of 250,000 rows and 10,240 MiB. The G7 source replays with 1,885,335 rows
and 485,083,524 padded cells. The 21 replayed pieces use 2,805,984 rows (1.49×)
and 1,275,229,464 padded cells (2.63×). Their maxima are 149,999 rows and
71,805,204 cells. The pieces export 3,930 distinct temporary judgment entries.
The largest interface, counting both directions, has 1,211 entries, and the
largest judgment-only interface has 876. Cut search took 148.1 seconds.
The native verifier accepted both the conditional transition on 337 declaration
imports and a strict publication from the empty root. Both have the same after
tree containing those 337 declarations and the theorem. Rearrange dropped the
3,930 temporary judgments. The strict proof reused the G4 publication and added
nine missing dependency units. The source recording, port/importer entry and
native opening agree on the declaration address, information and axiom-set digest.

The 4411 K, Link and Join workers used `RAYON_NUM_THREADS=8`. The separate
K fixed-cost measurements and the 48690 K workers used `RAYON_NUM_THREADS=16`.

| 4411 split stage (8 threads) | Proofs | Longest worker (s) | Total worker time (s) | Largest scope peak (GiB) | Sum of serial peaks (GiB) |
|---|---:|---:|---:|---:|---:|
| K | 21 | 54.90 | 1,100.31 | 7.20 | 136.64 |
| Link | 21 | 33.64 | 676.80 | 3.84 | 79.68 |
| Join | 23 | 48.93 | 851.47 | 3.70 | 61.17 |

The G7 recording took 39.34 seconds and peaked at 5,020,108 KiB of sampled
private memory. The G8 run took 59 minutes 2 seconds from the successful cut
invocation to strict verification, including recovery from an interruption.
The proved layout fits the planner's 9,370 MiB reserve.
[Piece sizes](docs/reports/judgment-split/g8/4411-plan.json),
[proofs and measurements](docs/reports/judgment-split/g8/4411.json).

Unit 48690 is the private proof of the surrogate case of
`String.fromUTF8Lossy_surrogate_append`. Its original recorder completed with a
22 GiB private limit. Emission took 53.24 seconds. The worker including replay
took 82.22 seconds and peaked at 16,802,572 KiB private. The port accepted,
replay agreed with the importer, and all 6,656,030 rows matched the earlier
count-only result by rule kind.

The whole layout can be counted within host RAM by indexing compact witness
inputs and sizing one AIR at a time against the ordinary verifying key. The
same distinct lookup requests determine the auxiliary table heights and the
Poseidon2 height. Every dimension matched the full trace build for 4411.
The whole surrogate has 1,757,504,506 padded cells across 101 AIRs, giving a
modeled unsplit K reserve of 198.62 GB. Its 105 replayed pieces total 9,083,568
rows and 4,507,170,540 padded cells (1.365× and 2.565×). They peak at
150,000 rows and 72,625,254 cells. They exchange 3,775 distinct judgments.
The maximum combined import/export interface has 482 entries and the largest
judgment-only interface has 268. Cut search took 712.94 seconds. The logical
transition starts with 217 declaration imports and appends the theorem.

Independent verification replayed each piece as a conditional derivation and
matched every judgment import to an earlier export by address, information
and axioms. The last piece alone exports the importer's declaration. This
establishes the logical derivation from those 217 imports under the reference
checker. The plan omits a source-row map. For the 95 pieces without K proofs,
AIR constraint acceptance remains open. To certify the transition, Link must
authenticate each piece's 0–191 judgment and 211–217 declaration imports at
the accumulated root, including rank-zero imports and multi-export prefix
leaves. Join and Rearrange must drop the 3,775 temporaries, and the native
verifier must accept the result. Strict publication from empty also requires
proof of the declaration imports.

The 105-piece layout fits 9,458 MiB in the planner model. A worker checks
all saved pieces in order with one read of importer metadata. Each K worker
also checks its own certificate and public commitments. For 4411, Links
with 339–340 interface entries used 3.472–3.473 GiB, those with 697–767
used 3.825–3.833 GiB, and those with 938–1,211 used 3.815–3.839 GiB.
The 21 Links authenticated 3,248–14,290 path rows each. Binary first-layer
Joins peaked at 3.696 GiB; binary recursive Joins at 2.171 GiB. The final
three-item, six-path-row Rearrange used 0.987 GiB. These observations cover
the measured shapes. Other layouts and longer paths can change those peaks.

*Lower-bound note.* On the fixed recorded provider graphs, mandatory row
and expression cones price K at a minimum of 3,781 MiB for 4411
(`check-lam` row 1,884,855) and 3,453 MiB for 48690 (`red-beta` row
6,046,266). At 6 and 8 GiB the 4411 search failed on its selected 8,412 MiB
piece. Those search failures do not establish a minimum machine size.
[Whole layout](docs/reports/judgment-split/g8/48690-size.json),
[piece costs](docs/reports/judgment-split/g8/48690-plan.json),
[mandatory cones](docs/reports/judgment-split/g8/48690-floor.json).

#### Independent estimate of proving time

The independent verifier projects **22–35 proof-hours for Init**, central
estimate **30 hours**, with about **700–800 K proofs** on one 64 GB, 16-core
host running one proof at a time. This forecast includes about 2–3 hours for
recording and cut searches. The 16-thread K worker model is 20 s plus
0.28–0.31 s per million padded cells, including replay, trace generation and
proving. The near-fixed cost was measured through stacked width 8 (about
134 million cells of capacity). The completed 16-thread 48690 K workers
took 36.6–38.5 s for roughly 60–71 million cells. The model assumes 22–33 s
for Link and 27–40 s for the Join share per K leaf at 16 threads, giving
about 70–95 s fixed per batch including K. The 4411 Link and Join calibration
used eight threads.

| Work on the 64 GB host | Independent estimate |
|---|---|
| Pack the 58,451 ordinary units | 123–261 batches and 7–16 h |
| Keep the 96 oversized units at the 10 GiB cut budget | 528–540 pieces and 12.6–16.5 h for this group |
| Re-cut the 96 for a 55 GiB K budget | Unmeasured scenario assuming 60–100 pieces and 3–5 h for this group, or 12–23 h for all Init |

The count of 519 pieces in 91 plans is measured. The verifier's 528–540 and
the G8 occupancy estimate of 534–540 both project all 96 units. The verifier
ranks four assumptions by impact. First, packing retains 41–70% of the
singleton padded cells, filling 80–100% of a modeled 511-million-cell batch.
Second, about 530 oversized pieces each incur K, Link and Join overhead.
Third, large batches extrapolate K cost to nearly four times the largest
timed input, beyond width 8. Fourth, Link and Join time at 16 threads and
Link with about 3,000 imports remain unmeasured.

Median rates on 48 large units give an estimated **51–57 s of native kernel
time for Init**. Per-call overhead on small units may raise that figure.
Measured Mathlib kernel-port time was 3,685.4 s against 104.1 s for Init,
about **35×**. Four Mathlib units hit the 1 GiB private limit, making this
a lower bound on port time. Using that ratio as a proxy for proof work gives
**750–1,250 proof-hours for Mathlib** with ordinary cuts. Mathlib's fraction
of oversized units and peak recorder RAM are unknown.
[Independent verification, section H](docs/reports/reviews/g8-independent-verification.md#h-coordinators-extrapolations),
[K timing evidence](docs/reports/judgment-split/g8/k-fixed-cost.md).

### 10.27 Prover performance on Init 3679 and PhaseA

The release benchmark at `docs/reports/proof-optimization/` uses a 16-core AMD EPYC Rome
with AVX2, 16 Rayon threads, the pinned Rust toolchain and release debug information disabled.
From the repository root, build with `RUSTFLAGS='' bash docs/reports/proof-optimization/build.sh`,
then run `unit.sh` and `phase.sh` with separate fresh output directories as documented there.
Unit 3679 has 76,950 rule rows. The unit timer includes reference replay, key generation, K
proving, verification and comparison of both public commitments. The PhaseA timer sums strict
planning, the production scheduler and independent verification of the published theorem.
At 79c9f3f two generic runs took 27.39 and 27.34 s for K (peak 3,687,800 KiB),
15.38 and 15.56 s to record identical certificates, and 122.00 and 113.95 s for the
two-batch PhaseA pipeline (respective peaks 4,202,096 and 4,201,856 KiB).

Targeting the build host CPU reduced K to 13.67 and 13.74 s, with peak RSS 3,687,856
KiB, and PhaseA to 51.68 and 54.23 s. Both builds verified both repetitions from the other
build. All eight serialized PK/VK hashes matched the G8 record. Thin LTO, one codegen unit,
their combination and jemalloc missed the 3% speed threshold on K. The first glibc
huge-page trial had a 5.10 s spread on K and gained 14% on PhaseA. Mimalloc raised K peak RSS
by 8.3%. The benchmark report records both workloads for every configuration.

Producer key reuse reduced a fresh J0 on the same PhaseA children from 13.54/12.63 s to
11.23/10.47 s. The two-batch pipeline took 50.29/51.30 s after this change. Each final
publication and independent verifier invocation generated its own local keys.

Repeated baseline trace generation at 79c9f3f gave different SHA-256 values for the
framed matrices and public values of each of 3679, 3949 and both PhaseA batches.
Randomized lookup-map iteration supplies witness row order for dependent tables.
An exact before/after trace comparison requires settling a reproducible baseline first.

Moving the certificate into normalization and the matrices into the K proving context
reduced peak unit 3679 RSS from 3,687,856 to 3,639,408 KiB. Wall times with ownership
transfer were 14.32 and 14.03 s versus 13.67 and 13.74 s with borrowed inputs.

Parsing each export line once for the importer and the recording environment reduced native
3679 recording from 14.06/13.47 to 11.87/11.68 s (peak RSS 703,012 to 720,856 KiB).
The 3679 certificate and both PhaseA batch files matched the originals byte for byte. Ordinary
multi-batch plans shared the source within a single memory-bounded certificate worker.
On the full export a G8 extension certificate worker validating a retained artifact took
13.54/13.35 s before and 11.43/11.31 s after. Its peak RSS rose from 497,676 to
745,892 KiB because the two full input representations coexist during the load.

#### Phase D circuit measurements

On the same native release configuration, unit 3679 took 14.05/13.87 seconds
at 398f744 and 11.65/11.32 seconds with the four re-encodings. Peak RSS
fell from 3,639,800/3,639,624 to 2,285,044/2,284,532 KiB. The 76,950 rule
rows used 30,210,046 and 21,585,428 padded main cells respectively. Lifted
interaction slots fell from 9,915,280 to 4,180,608. In both layouts the
expression-2 trace padded to 65,536 rows. Its main width fell from 248 to 156
and its interaction count from 116 to 39.

Two-batch PhaseA completed in 54.42/54.20 seconds before and 45.48/44.57
after. Peak RSS was 4,159,436/4,157,480 and 4,185,896/4,219,988 KiB,
respectively. All four verifier outputs agreed. Init 3949 also verified with
the new key in 28.97 seconds at 8,025,232 KiB RSS. Each K proof was checked
against the reference public commitments. The benchmark report records
the per-AIR costs, individual runs and review dispositions.
[Prover measurements](docs/reports/proof-optimization/README.md).

The `maximum` helper's result is unrestricted as a maximum when its gate is zero.
All ten callers consume it under the same gate, an obligation for future callers.
Both product-step maxima retain the two-branch encoding. The constraint review
derives equivalence there as well, leaving a potential saving of four columns
and three interactions per call on this cold rule.

#### Worker allocation policy

The default worker environment requests glibc transparent huge pages for eligible
malloc allocations on systems that support `MADV_HUGEPAGE`. Set `GLIBC_TUNABLES=''`
to disable the hint. The planner preserves any value the caller supplies.
See the three interleaved runs per workload in the [benchmark report](docs/reports/proof-optimization/README.md#worker-allocation-policy).

#### End-to-end comparison

| Source and configuration | 3679 proof wall s | 3679 maximum KiB | PhaseA two batches wall s | PhaseA maximum KiB |
|---|---|---:|---|---:|
| Original 79c9f3f, generic | 27.39, 27.34 | 3,687,800 | 122.00, 113.95 | 4,202,096 |
| Step 1 398f744, generic (independent verification) | 29.70, 29.85 | 3,644,660 | 119.38, 117.89 | 4,179,056 |
| Step 1 398f744, native (independent verification) | 14.30, 14.67 | 3,639,976 | 54.11, 54.20 | 4,175,676 |
| Step 2 ecd4b02, native | 11.65, 11.32 | 2,285,044 | 45.48, 44.57 | 4,219,988 |
| Step 3 1ba1153, generic + glibc hint | 20.63, 20.72, 21.06 | 2,304,192 | 96.25, 95.34, 93.63 | 4,200,716 |
| Step 3 1ba1153, native + glibc hint | 7.77, 7.69, 8.07 | 2,306,232 | 37.63, 37.51, 36.82 | 4,185,520 |

Both final profiles used the glibc allocation hint on this host. The PhaseA trace column sums its two kernel workers per publication.

| Final build / workload | Wall s | Trace generation s | Peak RSS KiB by run |
|---|---|---|---|
| native / 3679 K | 7.77, 7.69, 8.07 | 0.624, 0.593, 0.624 | 2,306,232, 2,302,560, 2,303,252 |
| native / 3679 record | 10.88, 11.22, 11.40 | — | 707,304, 708,252, 706,188 |
| native / PhaseA | 37.63, 37.51, 36.82 | 0.016, 0.015, 0.017 | 4,185,520, 4,179,264, 4,181,912 |
| native / 3949 K | 26.43 | 3.606 | 7,958,896 |
| generic / 3679 K | 20.63, 20.72, 21.06 | 0.625, 0.644, 0.642 | 2,304,192, 2,303,368, 2,304,048 |
| generic / 3679 record | 12.93, 13.34, 13.07 | — | 710,076, 713,964, 712,244 |
| generic / PhaseA | 96.25, 95.34, 93.63 | 0.016, 0.017, 0.017 | 4,182,636, 4,176,692, 4,200,716 |
| generic / 3949 K | 40.37 | 3.725 | 7,970,304 |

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

The A4 profile uses 28-bit identifiers, ranks, and naturals. A 16-bit table checks the low limb and a
12-bit table checks the high limb. The resulting bounds also keep differences away from BabyBear wraparound.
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

#### Bounded integer gadgets in Phase D

Let R = 2^28 and P = 2,013,265,921. In the A4 encoding, `max` under a
boolean gate uses a gated choice bit q. Its two branches check a 28-bit
difference (a-b or b-a) and set out to the corresponding operand. For bounded
operands, introduce the product cell p = q(a-b). Enforce q(q-1) = 0 and
out = b+p on enabled rows and range-check 2p-(a-b) on that gate.
`maximum` returns the affine expression b+p. Both differences have absolute
value less than R. Since P > 2R, the residue of a negative difference cannot
pass the check. At equality either bit gives the same result. Conversely an
old active witness supplies q and p satisfying all three equations. Inactive
products can be computed for any input and all consuming uses of the returned
value must be inactive there. The old returned maximum on a disabled row was
a. Only enabled rows give the returned affine expression a numeric meaning.
Witness generation orders the choice bit, product, and split limbs by their
dependencies. The range split equation is gated linear and
the gated bit check cubic. The product definition needs degree two.

For `max_by`, use d = ka-kb, p = q*d, and range-check 2p-d-(1-q).
For q=1 this checks ka-kb and for q=0 it checks kb-ka-1. Its minimum
possible signed value is -R, still outside the accepted residue interval
when negative. Select the payload with gated equation q(a-b) = out-b.
Only the keys need the bounds. Equal keys must select a.

Substitution of either bit gives the same field expression as the old branch
even for unbounded inputs. The integer-maximum interpretation uses the bounds
above. Phase D restricts the rewrite to sites with established input bounds.

| Sites | Source of the operand bounds |
|---|---|
| Expression child maxima, including LET intermediates | Every Expr provider checks all three numeric attributes. A saturating predecessor and a maximum of bounded attributes stay in range. |
| Level MAX and IMAX | Every Level provider range-checks lpb. |
| Array snoc attribute maxima and the family minor bound | The element attributes come from Expr or Level. Array nil forces its attributes to zero. Induction on the strictly decreasing range-checked prefix id proves the bound on every prefix attribute, hence on the maximum at snoc. The family rule reads these attributes from two authenticated expression arrays. |
| Natural literal reduction and sum completion | The NAT case of the Expr provider checks its digit count, field x. This includes counts read through literal_length. Chaining bounded maxima preserves the bound. |
| Product-step | Retain both original maximum gadgets for the pair starting with nu+1. The NAT check on nu alone permits nu+1 = R and the second comparison uses the first result. |
| Explicit and offset level simplification | Both ka and kb are catalogue naturals checked by rule::build. The authenticated LOffset premises continue to bind them to the input levels. |

For the two-lookup range encoding retain the existing witness limbs and gated
equation value = lo + 65536 hi. Consume lo on Range16 and hi on a fresh
Range12 bus with the same boolean gate and unit weight. The old Range16
lookups of hi and 16hi first implied hi ≤ 65535, hence 16hi < P. Their
intersection is exactly 0 through 4095. Conversely each such hi supplies
both old lookups. The largest reconstructed value is R-1 < P. On the new
bus the sole provider counts at value i in row i, enforces first value zero,
successor +1 on transitions and last value 4095. Allowed trace heights
are below P, fixing the height at 4096. Its field multiplicities match active
consumer occurrences as on Range16. Translating witnesses in either direction
recounts the two tables. All range messages are affine and their count checks
quadratic. The extra AIR fits the 256-AIR limit (224 at G2). Other uses of
Range16, including canonical field splits, keep their existing interactions.

[Proposal review](docs/reports/reviews/phase-d-gadget-proposals.md) and
[specification review](docs/reports/reviews/phase-d-gadget-specification.md).
The catalogue types both level-offset keys as natural, so rule::build checks
them directly. The strict payload selection uses one gated product equation
with an affine target and needs no second product cell. Both product-step
calls keep their old encoding under the explicit scope restriction above.
Less-than comparisons and FVAR sharing fall outside this change. Rows 107
and 108 record coordinator decisions in the requested form.

At the bounded-maximum change alone (3a52dd9), the app(24) inventory measured
221 main columns and 89 interaction slots for expression-2, down from 248 and
116. Across K it measured 27,559 columns, 12,239 slots and 10,309 constraints
in 224 AIRs with 100.089831 bits. Group padding and the grouped lowering are
covered by the existing construction and real-row mutation suites.
[Constraint review](docs/reports/reviews/phase-d-bounded-maximum.md).

With Range12 added, expression-2 has 221 columns and 65 interaction slots.
The key has 225 AIRs, 27,561 columns, 10,384 slots, 10,312 constraints and
100.089831 bits. Range16 and Range12 occupy AIRs 0 and 1. Poseidon2 is
registered last so imports and exports retain their public-value indices.
Both range AIRs are required. The 27 judgment-boundary fingerprints retain
the same equation counts and residuals. Message counts and sums change with
the replacement of the two old high-limb messages by one on the new bus.
Small-table padding statistics count only Spec and group selectors. The K DAG
has 145,412 cached rows at this stage.
[Range provider and consumer review](docs/reports/reviews/phase-d-range12.md).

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
`air.rs` implements sequence order and the 28-bit split with 16-bit low and 12-bit high limb lookups. Ranked rules in `rule.rs` bound their own rank and the difference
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
    AIRs. The Phase D inventory has 225 AIRs.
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
| 107 | Phase D integer ranges | Use dedicated 16-bit low and 12-bit high lookup tables for the 28-bit split in §11.10. This revises the single-table choice of row 45. | Coordinator, 2026-11-25 |
| 108 | Expression store slots | The owner approved sharing the APP, LAM and PI interaction slots inside the standalone expression store. Row 49 continues to forbid sharing interaction slots between members of a selector group. | Coordinator, 2026-11-25 |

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
