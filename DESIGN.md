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

vlean produces a succinct proof that a set of Lean 4 declarations is derivable in the reference theory,
subject to the intended divergences in section 5.5.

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

1. A succinct proof that every declaration in a committed set has a derivation under the reference
   theory of section 5.5, including inductive types, recursors, quotients, and literal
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
| App preset assumptions for 100-bit security: at most 100 AIRs, 30,000 columns, 2^24 rows per AIR, 2048 x 2^24 stacked cells. | The kernel inventory (256 AIRs and 30,538 columns, section 8.13) exceeds both assumptions; the soundness level of the actual verifying key is checked instead (section 8.12). |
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
- **Independent kernels**: `lean4lean` (Lean, with a formal typing judgment), `nanoda_lib` (Rust),
  and the `lean-kernel-arena` test suite. These are the references for rules and for testing.

VLean checks a certificate of the successful derivation. The proof omits failed kernel
heuristics. VLean uses the OpenVM recursion circuit and an accumulator so that proofs
of different sets of declarations can be composed.

### 3.3 Lean kernel facts that shape the design

- The kernel generates recursors; they are not supplied. Admitting an inductive type is the most
  complex part of the kernel, especially nested and mutual inductives.
- The input is lean4export's NDJSON, format version 3.1.0 (read at `df81913`, toolchain
  v4.36.0-rc1). The export includes the declarations the kernel generates itself (recursors, the
  quotient constants) and informational fields. Each definition carries a safety field: `safe`,
  `unsafe` or `partial`.
- The kernel refuses a safe declaration that mentions an `unsafe` or `partial` constant
  (`type_checker.cpp`, `infer_constant`).
- The kernel checks that every new name is fresh. vlean binds names and checks freshness across the public slots
  of each K proof. It does not check freshness across a tree (section 5.5).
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
| `vlean-prove` | Witness generation and proving for K, L and J: kernel traces from a certificate, link and join proving contexts. | No. |
| `vlean-hash` | The hashing spec in plain Rust: digests, addresses, info digests, cores, leaves, tree nodes. | Yes: the verifier uses it. |
| `vlean-verify` | Reads publication layouts, authenticates claims and their trust premises, hashes a consumer’s kernel statement and checks exported declaration interfaces (sections 5.2 and 7.6). | Yes. |
| `vlean-export` | Parses lean4export records and validates their structure and references. | Yes, for verifier statement binding (section 5.4). |
| `vlean-import` | Reads lean4export output; computes addresses, info digests and axiom sets with `vlean-hash`. | No. |
| `vlean-dag` | Portable derivation graph format and table access. | No. |
| `vlean-record` | Import, derivation recording, graph construction and per-unit decoding. | No. |
| `vlean-plan` | Batch selection and ordering, roots, paths, manifest and scoped proving pipeline (section 7.8). | No. |
| `vlean-cli` | The `vlean` binary, command dispatch and Lake challenge adapter. | Yes for consumer checks. |
| `vlean-coverage` | Measures and replays admission units for the planner. | No. |
| `vlean-refcheck` | Native certificate replay for recording and repair. | No. |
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
     (section 8.9). It does not require the info to be the most general one (open question 7).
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
one common type. LvlLeq gives the kernel's `is_geq`, which implies the
inequality at every numeric assignment. Check, Infer and Red preserve transitive structural support even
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
   consistency guarantees of section 10.12, and efficient composition of the extractors
   with controlled knowledge error over the whole tree. For unbounded depth the composition
   property is assumed, not proved here (decision 74, question 13). Instantiating the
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
`UnsetPvsAir`. For statement binding, the native verifier trusts `vlean-export` to parse and validate export
records, with its reader for the spelling lean4export prints and `serde_json`’s `arbitrary_precision` and `raw_value` features for any other, `vlean-hash` for the encodings and hashes, and `vlean-verify` to bind the exported
statement, its axiom bound and the accepted before tree to the authenticated public roots.
Proof verification uses `vlean-join` and the STARK configuration in `vlean-circuit`. The verifier embeds its
verifying keys, `crates/vlean-join/src/verifying_keys.bin`. The test `embedded_keys_match_the_circuits`
regenerates them and compares the bytes, so trust in the file reduces to trust in that key generation and in the circuit
definitions in `vlean-circuit`, `vlean-link` and `vlean-join`, including the rule schema that
`vlean-cert` supplies to `vlean-circuit`. Consumer checks also trust the
`vlean-cli` argument, dispatch, policy and result handling that `verify`, `hash` and `comparator` execute,
including the Lake adapter for module input and the comparator configuration and statement checks.
The dependency check covers the `vlean-verify` library. The binary also links the planner and recorder for its producer commands.

The recursion trust boundary includes the five bus properties in section 10.12.
The trusted base includes the knowledge and composition assumptions of layer 1 at unbounded
depth and the constructor, cross-construction, K-boundary and declaration-binding
assumptions of section 7.4. Extraction and semantic correctness of K's rules are
premises of the reduction. Constructor and encoding conflicts are outcomes it can exhibit.

A user also trusts Lean's elaborator and lean4export to the extent that the exported kernel-level
statement means what they intended. Every external kernel checker shares this.

Not trusted: the importer, planner, tracer, and prover. If they misbehave, proving fails or yields
a proof about different addresses than the user expects, which the user's own address calculation
detects. The importer, tracer and verifier share `vlean-export` and `vlean-hash`. The trusted
statement calculation uses those libraries on the verifier side. Independent address calculation
cannot detect a shared parsing or encoding error.

### 5.5 Reference and intended divergences

**Reference.** The soundness target is the typing judgment of lean4lean's formal theory: every
derivation the rule catalog accepts must correspond to a derivation there. The behavioural
reference, used for the tracer and for differential tests, is the C++ kernel of the pinned Lean
toolchain (section 3.3). Completeness relative to the C++ kernel is not claimed. It is measured.

Divergences are maintained as an explicit list, in the manner of lean4lean's `divergences.md`.

| Divergence | Effect |
|---|---|
| Rules are nondeterministic: the circuit accepts any derivation built from kernel steps, with no fixed strategy. | Each rule is a step the kernel may take, so an accepted derivation corresponds to a kernel that guesses every heuristic choice correctly. Soundness is argued per rule against the reference theory, not by comparison with the C++ search. This is the source of the efficiency. |
| C++ evaluation guards depend on the search path. Lean rejects `powGuard : Nat.pow 2 4294967296 = Nat.pow 2 (Nat.succ 4294967295) := rfl` because it evaluates the power, and K rejects it too. Wherever K evaluates, unfolds or compares a primitive application, or reduces it as a successor major premise, it requires the kernel's `reduce_nat` to pass there. Every comparison starts from terms that the kernel's `whnf_core` leaves unchanged, so K also rejects `Nat.rec 0 (fun _ ih => ih) (Nat.pow 2 4294967296) = Nat.rec (0 + 0) (fun _ ih => ih) (Nat.pow 2 4294967296) := rfl`. A free variable exempts a comparison only outside eager mode (`docs/rules.md` section 7.4). Unhashed reducibility hints and the kernel's fixed search still decide some evaluations K does not see: with `f n := 0`, applying `f` to both sides makes `rfl` succeed with `abbrev` and fail with `regular 1`. | K admits the `f` declaration in both cases by unfolding `f`. More generally K can admit a declaration whose guard fires only in a part of Lean's search that K's derivation does not contain: an abandoned argument comparison, the side the hints unfold first, a failed structure eta or unit-like test, the type comparison of proof irrelevance, or a reduction inside `infer_type`. The pinned examples cover argument comparison before the unit-like test, K-like recursors, let-bound variables, and congruence on function parts Lean unfolds first. `stuck-rec-opaque` also abstracts from Lean's unfolding of a theorem in the major premise, which depends on the theorem's proof. See `docs/rules.md` section 7.4. Recursion depth and heartbeat limits are not modelled. |
| Theorem bodies are never unfolded. | Completeness risk only. The native survey accepted all 739,452 declarations of pinned Mathlib with theorems opaque (decision 6, section 11.11). |
| `let` is typed and reduced by substituting the value, with no let-bound free variables. | Inferred types differ syntactically from the C++ kernel's but are definitionally equal. |
| Declarations are identified by name and content. Each public slot in a batch has a distinct name, including imported slots and every public inductive member. Kernel-reserved names require their pinned Init addresses on every slot. | A nested block's auxiliary types are not slots; its auxiliary recursors are public slots, as in Lean's environment. No private family can be sealed (`docs/rules.md` sections 3.9 and 9.3). The tree is addressed by content, so different batches can contribute leaves for the same non-reserved name. A name conflict with an indirect dependency outside the batch can evade the freshness check. |
| K opens admitted names and restricts some names (section 8.10). | Lean permits standalone declarations rooted at `_nested`, which K excludes. K requires nonanonymous inductive names. A macro-scoped inductive name requires a literal sort as its declared type. Ordinary constructor admission permits private and independently named constructors. |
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
mentions. Binder names and binder info are dropped; permitted metadata wrappers are stripped after the position check in `docs/hashing.md` section 4.
Universe parameters are positional. Declaration digests require closed terms; section 8.14
extends hashing to judgment operands.

Cost: about two permutations per distinct node. A serialised-stream hash would need about five
times fewer permutations but requires a canonical serialisation and a decoder; it stays an option
if hashing dominates (section 13).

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
- **Names are part of the address.** K opens the name of each admitted slot from its string and numeral components.
  The verifier computes the same digest from the exported name. The relative interface commits the names of all public
  inductive members. Opaque declarations and inductive members also open their name in the info;
  quotient imports check their fixed template name.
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
  Recursors are derived, and the interface fold binds their names and relative infos into the
  final block address together with the structural digest. A block and all its members are admitted in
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

- The name is bound through the address and info (section 6.3), so the leaf needs no separate
  name field.
- The kernel circuit works only with cores, so changing where an entry sits in a tree never
  invalidates a kernel proof. Renaming a declaration changes its address and the addresses of
  everything that mentions it, so their batches must be re-proven.

## 7. Accumulator

Decided by the user (Appendix A rows 66, 69, 71 and 72). Section 10.5 states what the link and
join circuits must check for this section.

### 7.1 Tree

One kind of binary Merkle tree holds the proved entries. In the notation of `docs/hashing.md`
section 7:

```
leaf  = hash(LEAF; core)
node  = hash(NODE; left, right)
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
align keys (section 10.5). With a non-empty path and one proof it moves a proof into a larger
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
and K boundary openings. They absorb their header from the fixed state ZERO,
then absorb each payload digest with feed-forward Poseidon2 compression.
Section 13 item 11 gives the ideal-model estimates.

(b) Assume binding of the two K occurrence sequences, including the count in
H(87,n), the ordered fold of K-opened imports and the canonical export tree.
Every L export leaf (each singleton subtree) must open its complete core from the CORE seed. Exposing only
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
A different reachable input pair with equal output requires a compression collision.
If one history runs out of inputs first, the other must have returned to ZERO.
Assume it is infeasible to exhibit incompatible completed openings under the
actual checks of both consumers. Binder names, reducibility hints and theorem
proofs do not distinguish openings. K checks the proof within the claimed axiom bound.

**Recursor imports (decision 87).** A locally valid INFO_REC opening (the
recursor interface info, tag 70 of `docs/hashing.md` section 3) passes K's
metadata, count and rule-chain checks even when its type digest and unused rule
items stay opaque. For a recursor info authenticated by admission or a
before-root interpretation, assume it is infeasible to supply a conflicting
opening usable by the kernel in that interpretation. Section 7.2 permits
arbitrary before roots. Local consistency alone cannot discharge that premise.
Question 11 of section 13 gives the estimates behind this assumption.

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
without type checking (section 11.1). The planner computes each batch's roots before
dispatching its proof.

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
describes the tree and its subtree expansions (section 7.8). In the example above,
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
(section 10.5, decision 74), so a root can be extended indefinitely.

**Upgrading.** A batch whose imports and exports are unchanged keeps its kernel proof. Only
links and joins are redone.

### 7.6 Verification and publication

The verifier holds the expected key pins (section 10.5), the before root it accepts, and a
final proof with public roots (P_0, R), always a join proof (section 10.5). Section 10.7 gives
the native checks of the proof and its roots.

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

For a recomputed P_0, the verifier checks the complete tree and retains every accepted triple.
The CLI checks the declaration hash preimages. The consumer supplies the meaning of the committed digests. Use this same environment
for all imports, including dependencies of proofs absent from theorem addresses. Compare any
exhibited leaf opening with this tree from the root down as in section 7.4. Unless
binding fails, the path reaches a listed entry with the same core, and the triple
agrees with the accepted assumption under (c). Any invalidity traced to P_0 is thus
among the assumptions the verifier explicitly accepted. This holds for the entire
candidate list, without sampling.

For strict declaration-only publication with judgment-capable keys, section 8.14
adds a complete after-tree check. The theorem membership check above remains
sufficient for its narrower claim.

A published library carries one proof, its endpoints and the after layout needed to derive
openings. Section 10.10 specifies how the file names a separately stored base subtree by root.

### 7.7 Why this design

- **No strata.** With a before and an after root the order between batches is in the
  statement, so leaves need no stratum. Proving every link against the final root would
  instead make "the import is in the tree" say nothing about order.
- **No map keyed by address.** A sparse Merkle tree keyed by address was
  rejected. Uniqueness per address is not needed for soundness, an insertion costs
  about 2 log n node hashes against about two for a plain tree, and the map of a new version
  does not contain the map of the old one, so versions would not share.
- **No second layer.** A tree of maps, one map per library, was considered. The
  rules never look at layers: a library is a subtree, and what is above the libraries is
  glue made of the same nodes.
- **Pruning** is allowed because it is the cheaper variant and removes nothing a verifier
  relies on: a verifier only ever checks that an entry is under the final root.
- **Toolchains** are not part of an entry. See section 13, question 8.

### 7.8 Planner, pipeline and manifest

The planner, the proving pipeline and the manifest are untrusted. The manifest lets others
compute paths; its subtree role labels convey no authority, and only the trees reconstructed
from it enter the commitment. A consumer chooses the root and the before evidence separately,
under section 7.6.

**Planning manifest.** A planning manifest gives the before tree as a postorder shape over `E`, entry leaves and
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

A composed planning manifest may instead give the after tree explicitly, as a postorder shape whose
items are entries, `E` and whole batches. Batch indices belong to one publication: an input
whose base is described as individual entries keeps those entries individually in the result,
and they are opened by leaf position.

**Admission units.** An admission unit is one plain declaration or a whole inductive block,
including its public types, constructors and recursors. K permits selective export because
its conclusion speaks only about the exported leaves. The planner checks the public
member sequence against the input after omitting cores already in the base so that readiness and strict exclusion apply to the same
indivisible unit. A nested block's public members are its original types and constructors
and all of its recursors, the auxiliary ones included.

**Library recording.** A [registry](crates/vlean-dag/README.md) holds a sequence of
independent derivation graphs before any proof sizes are chosen. Each partition covers
consecutive admission units, with 4,096 by default. The exporter finishes the current
graph and releases the deduplication index before recording the next one.
Only units within a partition share nodes. Imports can cross partitions by public
symbol and interface. During replay it observes which earlier fact
supplied each premise. A node identifies a rule row and its ordered providers.
Equal rows with different providers share the row payload and retain distinct
nodes. A rank-zero premise refers to a declaration symbol. The graph identifies
the unit admitting that symbol when it belongs to the same partition. Units retain their full membership,
including structural rows and mutual families. When several rows in a nested
block publish facts for one another, they form a single group. Between groups,
providers precede consumers. Membership and ordered roots
let a reader reconstruct a unit without searching for a derivation.

The file contains typed, fixed-stride tables with 64-bit logical IDs. The
directory specifies the width of each field on disk. A consumer can read ranges
of these tables independently of the Rust certificate representation. The
recorder does not choose K proofs, enforce their row budgets or decide which
shared nodes will occur in several proofs.

**Batch selection.** By default the planner proposes contiguous ranges in export order
using the expression-node counts of admission units. Given a derivation registry of
the same export, it also considers resizing those ranges and grouping units that
share derivation nodes. One greedy pass starts with providers. Another builds the groups
in reverse, starting with consumers so that units using a common derivation can
meet before their providers are placed. It then tries moving units between groups
in both directions, keeping each unit between its providers and consumers. The
planner estimates costs from unions of node IDs, sampling large graphs. A change requires at least 2% fewer estimated
rows and no more estimated batches. The order of the leaves and the final root can
change. A unit that needs a provider from a later group is retried in export order.

With a registry, the planner checks the input digest and ordered unit names.
It packs and assembles each proposed certificate within one partition, coalescing objects by
partition-local ID and slots by symbol. It assigns disjoint admission rank intervals
and redirects ranked premises to their retained providers. An import supplied
within the group uses its admission rank. External imports keep rank zero.
A shared step occurs once per certificate except where a structural row must
be instantiated for a particular admission interval. Splitting across K proofs
can repeat a step. The same lowering rebuilds a lost certificate from the pinned
graph. Without a registry the planner records each candidate in export context.

Both paths replay the certificate to obtain the exact ordered imports and public
exports. It accepts a batch only if all external import cores occur in the initial tree
or in earlier accepted batches. An over-budget batch is bisected unless the recorder
can isolate a single dense unit in a streamed full export (section 7.8). Strict mode
excludes a refused singleton together
with dependents that require its missing cores. Assume mode collects the missing
externally imported cores in a tree A of new assumptions. Its initial root is A on
an empty base or node(M, A) on a nonempty supplied base M. The CLI uses strict mode.

A strict plan publishes the first recorded batch immediately. After that it can hold
one accepted ordinary batch at or below 65% of the rule-row budget for a refill.
Refill is disabled with `--first`, `--name` or a row budget below 4,096.
It makes the exports available immediately but does not publish the descriptor.
If the next ordinary batch fits alongside it according to their recorded costs,
the planner records their union once. It publishes the merged batch only after
checking its boundaries, actual row count and padded cells. Otherwise the two
recordings keep their boundaries. A refill does not combine two compact batches
into a large-stack K workload. The classification uses recorded rows and cells,
not machine headroom. Cuts and isolated units are not merged.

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

**Reuse and resume.** The launcher checks each saved certificate checksum before
admitting a recording job. A scheduled certificate worker checks the source
selection and regenerates an ordinary certificate whose bytes or run binding lack a
matching checksum sidecar. Missing ordinary certificates can share one worker. If it fails, unmatched batches get individual scopes. K reuses a
proof only after native verification under the current key against the planned
statement. Before decoding its witness, K verifies the certificate bytes against
the checksum sidecar or the cut archive digest. An integrity failure is
operational and triggers one repair and a fresh K worker. The planner and repair
worker replay the certificate. K checks its row and padded-cell budgets and binds
the proof's public commitments to the planned import chain and export root.
Link and Join reuse requires native
verification under the current keys at the planned endpoints.

**Native verifier.** The verifier library implements the export-based theorem and strict
publication checks of sections 7.6 and 8.14. Its policy API can also discharge a before
root with a closed prior proof. Section 10.10 specifies the single-proof CLI and the
on-disk representation of the public layout. Internal planning manifests can carry expanded
bases and logical batch indices. A published file can refer to the same base by root.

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
The production key fixes the rank width at 28 bits (§11.7).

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
does not tie the heights of the store AIRs together. The production key bounds sequence numbers and identifiers to 28 bits (§11.7). A
depth attribute is the alternative (open question 5).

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
- Closed expression digests identify a constant by address and universe levels. Every public
  inductive member address includes the block's relative interface commitment. The publication
  rules derive the ordinary and relative interfaces from the same slots, metadata, and rule
  expressions. The authenticated leaf opening supplies the ordinary interface at import.

| Store | Contents |
|---|---|
| Expression | Four arity values select the store AIR. Tag 0 holds BVAR, 1 holds SORT/NAT/STR, 2 holds FVAR/CONST/APP/LAM/PI, and 3 holds LET/PROJ. A constant carries a slot and a level list. |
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

Composite expression rows take the componentwise maximum of their children's
`lbr`, `fvb` and `lpb`, after accounting for any binder in the body.
For two 28-bit operands `a` and `b`, `maximum` uses a boolean choice q and the
product t = q(a − b). The result is b + t. One 28-bit check on 2t − (a − b)
checks a − b when q = 1 and b − a when q = 0. A negative difference wraps
outside the allowed range in BabyBear, so either choice gives the larger operand,
including at a tie. This argument holds only when the gadget's gate is active.
Every caller must establish the operand bounds and consume the result under that
gate. Both product-step maxima retain a gated order check on each branch. For
either boolean choice, 2t − (a − b) equals the corresponding branch difference
as a polynomial identity for all field operands. The single check is therefore
equally sound for these maxima (section 13, question 17).

A rule may reuse a store record only within its own row and only for the same
bus, payload width, gate and identifier polynomial. Equality of witness IDs
does not suffice. The increasing store sequence and disjoint expression arities
give each ID one payload on its bus. Removing a repeated active lookup changes
only the provider multiplicity. Every use of the shared payload must respect
its lookup gate.

APP, LAM and PI share two child lookups, child-order checks, attribute maxima
and the axiom union inside the standalone `expression-2` AIR (156 columns and
39 interaction slots). Only LAM and PI apply the saturating predecessor to the
body's loose-variable bound. In `expression_air`, a gated zero test identifies
each kind tag and its indicator is multiplied by boolean validity. Distinct tags
and the requirement that the selectors sum to validity make them boolean and
mutually exclusive on every row, all zero on padding. Their sum therefore
activates exactly one copy of the shared checks (decision 105).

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
| `LInst(e, ls) = e'` | replace universe parameter i by `ls[i]` in every level inside e, without normalising. Defined when `lpb(e)` is at most the length of ls. A companion fact does the same on a single level. Used only to rename an inductive's parameters into its recursor's scope, where the kernel does not instantiate. |
| `LInstS(e, ls) = e'` | the substitution as Lean's `instantiate_lparams` performs it with argument levels that share no object with the constant: every `max` or `imax` node that mentions a parameter is rebuilt by exactly the kernel's `mk_max` or `mk_imax` (`docs/rules.md` section 3.10). Used for constant types, definition values, recursor rules and projections. |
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
| `Red(e, e')` | if e is well-typed, e' is well-typed and definitionally equal to e. Head reduction and pinned primitive computation produce this judgment. A primitive rule reduces each operand to its literal or `Nat.zero`, as the kernel's `whnf` does. |
| `DefEq(a, b)` | if a and b are well-typed, they are definitionally equal |
| `LvlLeq(u, v)` | the kernel's `is_geq(v, u)` on normal forms, with universe parameters ordered by position (`docs/rules.md` section 5); it implies that u is at most v under every assignment |

Level equality is the kernel's `is_equivalent`: equal normal forms, the structural relation
`LNorm` of `docs/rules.md` section 5.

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
  LInstS(t, ls) = T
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
already equal the rule skips the lookup. When the opened lambda bodies differ, each body
must also check at a type, and those types must compare. Eta checks the opened body and
compares its type with the instantiated function codomain. These type comparisons may use
either mode independently of the conclusion.

Projection typing uses an unindexed one-constructor family. Its declared type must end
syntactically in a nonzero sort, or the selected field and each earlier field on which
the remaining telescope depends must have sort Prop when opened at fresh variables.
Projection reduction checks the constructor ordinal, the level and argument counts,
and the unindexed single-constructor family metadata.

Iota checks the constructor arities and the recursor type at the rank of its recursor
metadata. The telescope must reach the major binder. A positive declared family sort
suffices for ordinary iota. Otherwise the recursor's major domain supplies the family,
levels and parameters. Opening the constructor telescope checks each argument at its
domain and compares the residual indices with those supplied to the recursor.
K recursors check that the inferred type of their major inhabits Prop, including when
the major is already a constructor. Structure eta checks the left type's family spine,
levels and parameters. Unit eta checks a right lambda against its inferred Pi type.
A quotient lift at a carrier level without a positivity witness checks the representative
and compares its inferred type with the carrier.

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

Each inductive block reserves a disjoint closed interval of admission ranks. Other admissions
occupy point intervals. The exact ordered type-slot array identifies the block within its
interval (a direct block uses its constructor array, a constructor-free one the empty array).
Only provisional type facts may become available inside the interval. A provisional fact must
require a completed block with the same owner and endpoints. This prevents a definition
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
   The member's interface info is the digest of the result. As in the kernel's `check_recursors`,
   each recursor type must check and each computation rule must preserve types, against
   provisional constant types of all members, before the block is published.

Mutual blocks fit this scheme directly. Nested blocks do not: K admits them through a
port that follows the nested rule of `fv/Spec`, a public certificate, case by case (with the
departures listed in `docs/rules.md` section 9.5), in place of the private
compile/check/restore pipeline that mirrored the kernel's `elim_nested_inductive_fn`, which is
removed (section 11.9, `docs/rules.md` section 9.5).
The block's address and member infos are specified in `docs/hashing.md` section 8.
The address also binds the relative interfaces of the public members, including the types and
rules of auxiliary recursors (`docs/hashing.md` section 8).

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

Open question 7 covers what remains to be confirmed here.

### 8.10 Literals and primitives

- **Nat literals.** Arithmetic uses canonical base-2^24 digits. A complete
  addition chain also checks subtraction by solving for the difference.
  Schoolbook products split a digit into two 12-bit halves to bound all field
  equations. Division and modulus certify a quotient and a strictly bounded
  remainder. Gcd checks divisibility and a signed Bezout identity. Power uses
  square-and-multiply. Bitwise operations authenticate all 24 bits and shifts
  authenticate adjacent digits split at the given bit offset. One-digit products
  use one helper row. Section 11.12 gives rule-row costs and section 7.1 of
  `docs/rules.md` gives each relation and its uniqueness argument.
- The pinned v4.36.0 kernel accelerates one unary natural operation, `Nat.succ`.
  Literal typing, both successor directions, and numeric primitive results require at most
  2^24 machine words. Power and nonzero left shift also check Lean's count and size estimates
  when evaluated. These bounds restrict the derivations K accepts. K unfolds a primitive only
  where `reduce_nat` returns no result or lazy delta skips it for a free variable. It requires
  evaluation evidence wherever the kernel calls `reduce_nat` on a term that K relates to
  another term or reduces as a successor major (`docs/rules.md` section 7.4).
  Applications of `Nat.log2` reduce through the exported definition.
- **String literals.** A literal of length n expands to `String.ofList` applied to
  a list of n characters. Each `Char.ofNat` argument is the Nat literal for the
  Unicode scalar at that position. The list constructors take universe zero.
  The literal header and each overflow chunk publish the scalar together with its
  position and expression identifier. Equality, iota and projection are the
  three consumers of the ranked expansion fact (section 11.14).
- **Primitive identities.** K pins 25 primitive addresses. Literal typing reads the former and the types of `Nat.zero` and `Nat.succ`.
  String literal typing also reads the types of `String.ofList`, `List.nil`, `List.cons` and
  `Char.ofNat`. Constructor and predicate results use `Nat.zero`, `Nat.succ`,
  `Bool.true`, and `Bool.false`. Binary reductions pin `Nat.add`, `Nat.ble`,
  `Nat.beq`, `Nat.sub`, `Nat.mul`, `Nat.div`, `Nat.mod`, `Nat.gcd`, `Nat.pow`,
  `Nat.land`, `Nat.lor`, `Nat.xor`, `Nat.shiftLeft`, and `Nat.shiftRight`.
  String expansion adds `List.nil`, `List.cons`, `Char`, `Char.ofNat` and `String.ofList`.
  Each implicit address selection authenticates the empty axiom set of the selected slot:
  the literal former and package members, the output Nat or Bool constructor, the expansion
  members, and the zero constructor used to pack a successor. The input constructor in
  successor packing and the right-hand head in string equality are explicit occurrences.
  Each arithmetic rule looks up its slot with eight constant address limbs.
  The verifying key binds these identities by construction (decision 22).
  The importer's tests rederive them from the pinned Lean v4.36.0 exports.

The quotient rules bind five additional constant identities, the address of
the canonical Eq block member and the four addresses derived from its quotient
package. K reserves these 30 names for every slot, including imports and unpublished slots. It also reserves
`outParam`, `semiOutParam`, `optParam` and `autoParam`, which Lean strips when deriving
inductive telescopes, and `eagerReduce`, which selects eager argument conversion.
The canonical `Quot.sound` axiom is also protected. For these 36 names only the genuine Init
v4.36.0 address is admissible. The slot
store compares the full name digest before requiring the pinned address.
The annotation rules use the authenticated address and exact application arity.
A direct external field must be unchanged by annotation stripping. Other fields
use family admission, whose telescope checks definitional equality and uses the
stripped domain in the derived recursor. The carried annotation, when changed, and every opened index domain
must themselves check as types. The major premise keeps the inductive type. Generated
recursor equations are closed over the recursor universes. A recursive field may not
occur in a later walked domain or a result index. Admitting `Quot.lift` also reads the
canonical `Quot.mk` type.

Lean obtains the Eq constructor from its inductive declaration. The Eq pin
already binds that constructor. Lean uses `dontcare` for unused substitution
entries, and the prefixes `_ind_fresh` and `_nested_fresh` for local names.
Lean also rejects any constant or projection owner rooted at `_nested` in an
inductive type or constructor type. K excludes that root component at every
slot admission, so no leaf can introduce such a reference. Lean allows the standalone declaration itself. K requires nonanonymous
inductive names to keep temporary types inside that namespace. An inductive name for which Lean’s `Name.hasMacroScopes` holds is allowed only
when its declared type is a sort. Such a type has no parameter binders. Since
mutual members share a parameter count, its block cannot serve as a nested container.
The nested certificate publishes no auxiliary type and no copied constructor: the only
generated names it publishes are the auxiliary recursors' `rec_<k>`. Blocks can publish
constructors outside their owner's namespace.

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

K registers 256 AIRs, filling the recursion verifier's 256-child-AIR limit (section 8.13).
Its 30,538 columns also exceed the preset assumption. The soundness level of the actual verifying key is
therefore computed and required to be at least 100 bits. K's own key generation in
`vlean-circuit` does not check it: the check is made when L is built over K
(`LinkKey::new` in `vlean-link`), so the pipeline, join key generation and the test of the native
verifier's embedded keys all fail on a K key below 100 bits. L, J0 and J key generation
check their own keys the same way. The VK-specific estimates are in section 10.17.

### 8.13 Selector groups of row-local rule AIRs

`VerifierSubCircuit` refuses a child verifying key with more than 256 AIRs (section 10.2). One AIR per rule can exceed this limit (decision 49). K compiles the cold-path
rule AIRs into **selector groups**: n member AIRs become one AIR in which every row belongs to at
most one member. Every other AIR is unchanged.

**Member form.** Every AIR of K other than the two range tables and Poseidon2 is a `Spec`: a list of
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
columns and could coincide with a looked-up message. The filler identifies the owner of the k-th
interaction of a group's key by evaluation order; a test checks that every interaction of every
group's key has the bus, message, count and `count_weight` of the builder's interaction with the
same index, so two interactions on one bus cannot trade places unnoticed. Both protect
completeness only: the filler is untrusted, and a count it put on the wrong row would be refused by the group's constraints.

**Which rules are grouped.** A group row carries the interactions of all members, so a group's
LogUp cost per row is the sum over its members, not the maximum, and every row of an active group
pays the group's full interaction width. Groups therefore hold the cold path: inductive admission
(including nested inductives), its structural helpers, the direct-admission AIRs, the
block-relative digest AIRs, quotients, Strings, level simplification, and natural-number
arithmetic. Two groups collect the projection and let rows of `inst`, `abs` and `linsts`,
one group per constructor. This frees four AIRs for the compact instantiation shortcuts.
The other base rules keep individual AIRs, including stores, expression and level digests,
`inst-*`, `abs-*`, `linst*`, `get-*`, `spine-*`, the level rules, `check-*`, `infer-*`, the base
`red-*` and `defeq-*` rules, the original iota, projection and structure eta rules, and the
admission rules of axioms, definitions, theorems, and opaque constants. The rules of the
nested certificate (`docs/rules.md` section 9.5) are in 17 groups `group-np-*`.
Eleven groups collect the less frequent rules by family. Six others collect the rules
that recur most often in large nested recursors, grouped by the observed number of
rows per interaction. This limits the cost of padding a whole family to the height
of its busiest rules. `NESTED_FREQUENT` in `crates/vlean-circuit/src/groups.rs`
lists the exceptions to the family assignment. The restored standalone
`block-spec-prefix` and these groups bring K from 238 to 256 AIRs.

A group is active in a batch exactly when the batch's certificate has a row of one of its
members. Buses that standalone rules outside admission consume but only group members provide
would activate a group in batches that admit no inductive. Their providers are kept in small
dedicated groups. The `concat-*`, `apps-*` and `ctor-parent` rules serve recursor reduction,
projection, and structure and unit eta in `group-reduction-helpers`. The `nat-add-*` and
`nat-safe-*` rules serve `red-nat-add` and `red-iota-succ` in `group-nat-add` and
`group-nat-safe`, respectively. The `group-level-combine` and `group-level-normal` groups
serve universe instantiation, `Pi` sort construction, and sort and universe-array equality.
The `shape-*` and `normal-*` rules, which tell the standalone comparison rules what the
kernel's `whnf_core` leaves unchanged, are in `group-shape` and `group-normal`. `red-iota-eta`
is the exception among the iota rules: it consumes `Stuck`, which only
`group-evaluation-guards` provides, so it is a member of that group.
Every other bus that a standalone rule
consumes and a group member provides also has a standalone provider, so it activates a group only
in a batch that admits an inductive. A test recomputes this from the AIRs' interactions.

**Interaction capacity.** The total across active AIRs of interaction slots times effective
height must be below p = 2,013,265,921 (section 8.12 and section 12, item 1), so an AIR with n interactions
has at most floor((p−1)/n) rows even before accounting for other tables. The widest group,
`group-natural-product` (741 interactions), is thereby limited to a power-of-two height of 2^21,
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
application then needs the two operands and an authenticated import. A
`DefEq` export requires evidence valid in eager mode, and its import supplies
both equality modes. Only the batch admitting the declaration makes its
interface available to dependents.

**Evidence.** A census of saved certificates (reports below) cut them at Check,
Infer, Red, DefEq and LvlLeq (including the catalog's two natural offsets);
LvlEqA and internal helpers remain local.
In twelve saved theorem certificates (eight Init, four Mathlib), all twelve fit
a quarter of their original modeled row cost, with median total work 1.95×
(range 1.31–2.33×), in a unit-weight row model that does not measure padded
trace memory or proving time. Adding Inst gave no extra fits.
[Certificate measurements](docs/reports/judgment-census/twelve-certificates.md).
[Coverage and limitations](docs/reports/judgment-census/coverage.md).

**Open terms and identity (decision 94).** The elaboration below of the owner's
identification is a drafting choice. Each store node denotes the term it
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
import or completed admission and block-relative self references cannot supply
this binding. To keep the scope check simple, K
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
interfaces or a further representation argument; section 13 question 14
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
cells and memory reserve as well as row count. The search measures trial
certificates by generating the rows and lookups needed to determine each
table height. It builds full traces for the selected pieces and checks
the winning provider's shape against the trial. Measure each recorded
batch, split it on excess, and report an indivisible unit if no feasible
cut is found; a failed greedy search is not a lower bound. A huge single
substitution, a huge term that must be resident, recording memory limits,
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
records kind, left and right digests, the LvlLeq offsets kl and kr (zero for
expression facts, `docs/hashing.md` section 4.1), the computed triple and a
reference to the piece certificate and boundary index that opens those
operands. Imports additionally carry before-tree paths. Bind the tagged records
back to their certificate occurrences and recompute each mixed batch root in
order. A mixed batch remains legal; expand it to its retained subtrees or
leaves at pruning. A strict manifest may use a whole-batch token only if its
expansion is declaration-only. If the rearrangement exceeds budget, prune
smaller subtrees with composable local proofs or prune earlier in stages,
checking the actual input paths and fit at every step; report a planning
failure if no layout fits. Publish the retained declaration layout in the publication file. Strict publication requires an empty before policy and a proof from
E, and reconstructs the *whole* after root from a complete declaration-only
layout, checking a declaration-tagged interface opening under 6.3 at each leaf
and binding it to its CORE. It recomputes address and info for each declaration
from the consumer's export; the display name is only a lookup hint and the
proof authenticates the opened axiom bound. Reject a judgment, an opaque unexpanded subtree, an unknown kind, or
a relabeled digest in this check. A single theorem path proves membership
only. For a recomputed before root the CLI checks the whole tree of declaration triples
as in section 7.6. Their interpretation remains a consumer premise. A judgment encountered in either publication check is an
error. Intermediate proof verification can authenticate mixed roots and compose
them without accepting judgment assumptions from the publisher.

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
parameter and selects the first field, of type Sort u. Check-proj also
requires ProjectionGuard. Nonempty's declared result is Prop and its selected
constructor field has a data type, so neither guard route succeeds. At u = 0 the context
x : Nonempty Prop is well-formed. This projection would extract a proposition
from a proof. Its field type Prop has type Type, so the kernel rejects it
(Lean v4.36.0 reports `(kernel) invalid projection` at u = 0).
The same distinction between “not identically zero” and “positive under
this assignment” must be accounted for wherever a rule selects that branch.

Decision 95 therefore defines judgment validity as derivability.
The conditional piece may use the assumption for proj-result-data. No derivation
from the genuine Nonempty interface supplies this Infer: infer-app returns Prop, and infer-check
would require the impossible universal comparison u+1 ≤ 1. Consequently no
chain from the empty root can discharge that leaf. The eta-data branch uses
the same negative zero test on the inferred sort. The validity requirement
applies to judgment imports independently of the projection guard.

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
PUnit.unit.{u}. Its declared result level u lacks a universal positivity witness.
The constructor certificate opens the recursor type to PUnit.{u} and checks the
nullary constructor with empty parameter and index lists. The rule selects its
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
and all carried types. Retain each side's slot witnesses. Axiom upper bounds can differ for
the same address. The relative interface commitment fixes the types and rules of inductive
members at that address, including nested recursors. An abstract proof can therefore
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

Decision 52 permits two nested-recursor interfaces at the same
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

#### 8.14.4 Judgment occurrences in K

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
constructor or recursor slot, the family seal (`adm-family-block`) and the nested
certificate's admission row (`np-seal-adm`) require mode zero. This covers orphan seals,
helpers requiring completion and direct blocks. The slot condition applies only to admitted members. Quotient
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
| Link | one K proof, with `VerifierSubCircuit` for K's verifying key | rebuilds the import list and export tree from witness cores and checks them against K's public values; opens every import leaf to `before`; hangs the export leaves at an anchor to obtain `after` (section 10.6) | `before`, `after`, verifying-key commitments |
| Join | one or two proofs under one child key (link, join-over-links or recursive join) | Replace: a path takes the right child's `before` to the left child's `after`, and the same path takes its `after` to the output. Or Rearrange: the output is rebuilt from subtrees of the child's `after`. Each child's actual cache and pre-hash are checked against its key profile (section 10.7). | `before`, `after`, verifying-key commitments, layer flag, saturated depth |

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
in OpenVM. The stack spike confirmed the two-key construction (section 10.3). Section 10.7
specifies the join layout.

Known constraints:

- J0 verifies the 47-AIR link. J verifies either join kind using one child frame and one
  cached DAG per node. Both join keys therefore have the same 45-AIR frame, including
  cached-trace and public-value layouts. Key generation must reproduce the recursive VK,
  including its pre-hash, when rebuilt over itself (section 10.7). A required AIR exposes the
  layer flag (section 12, item 3).
- A child may have at most 256 AIRs. K has 255, including the grouped cold-path rules and judgment boundary AIRs (sections 8.13 and 10.17).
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
  AIR (section 10.7), because the stock AIR requires equal child depths (section 10.3, item 4)
  and counts the depth.
- Layer parameters are the SDK's leaf and internal presets.

The final proof is a join proof, checked natively as in section 10.7. No root layer or SNARK
wrapper is planned for now.

### 10.3 Stack spike results

The spike was the crate `crates/vlean-spike`; its tests were the evidence for each item. The
production crates have replaced it, and it remains in the git history up to commit `d0dbbb8`. It built a
toy K with 9 AIRs (a range table, the recursion circuit's Poseidon2 AIR as K's hash table,
required import and export AIRs exposing `imports` and `exports`, two expression store AIRs on
one bus, a structural function and one ranked judgment provided by two rule AIRs), one
aggregation circuit serving the link layer and both join layers, and a tree of four kernel
batches, four links and joins at recursion depths 1 to 3, verified natively against the
expected key commitments.

1. **Several providers on one bus work.** Two store AIRs on the expression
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
3. **Keys and layout.** The circuits are K, link, join-for-link, and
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
   carry the same recursion depth. That is OpenVM's choice, not a backend limit (decision 28); vlean's join key AIR drops it and saturates the depth (section 10.5).
5. **`VerifierSubCircuit::new` accepts K's key**, padded to 56 AIRs as well. The exact criterion
   (`crates/vlean-link/src/tests/recursion_keys.rs`): every per-bus height constraint is implied by the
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
7. **Cost of one recursion node** (open question 3). On the CPU engine, toy nodes took about 10
   to 30 s and 1.4 to 4 GB, nearly independent of the child's AIR count; the machine was
   shared, so the times are upper bounds. The GPU engine and arity above two were not measured.
8. **OpenVM's Merkle sub-AIRs** do not fit vlean. They compute an untagged node
   `compress(left, right)` (the tagged variant uses two permutations per node).
   `MerklePathSubAir` checks one path per AIR, of fixed length and fixed leaf position, and
   `MerkleTreeSubAir` builds one complete tree from consecutive rows. vlean needs many paths per
   AIR, of variable length, in a positionless tree of arbitrary shape, so it writes its own path
   AIR on the same Poseidon2 bus.
9. **Toy parameters.** Every range check in the toy uses one 10-bit table. Section 11.7 gives
   the production kernel's widths and tables.

### 10.4 Recursive verification of real Init proofs

Real K proofs of single Init theorems verify recursively under a pass-through leaf layer and a
two-child internal layer. The pass-through used 42 of 50 AIRs, 1,654 of 2,000 columns, at most
78 interactions and 282 constraints per AIR, and peaked at 2^17 rows against the leaf bound of
2^21. The two-child level fits with no headroom in stacked height: its final polynomial query
AIR reached 2^19, the internal preset's stacked height.
[Per-AIR heights and widths](docs/reports/recursion-fit-init.json) ·
[measurements after decision 22](docs/reports/primitive-removal.json)

The final-polynomial query height of a parent depends only on the child preset and the arity,
not on the child's DAG or trace width. Two leaf-preset children give
2 × (119 × 520 + 85 × 516 + 82 × 512) = 295,448 live rows, padded to 524,288 = 2^19.

On single Init declarations, the largest K certificate proved had 700,826 rule rows and peaked
at 7.65 GiB; certificates of 934,613 and 978,468 rule rows were killed at 14 GiB during K
proving. Rule mix and per-AIR padding affect fit, so these are examples, not a row cutoff.
[Per-unit K, pass-through and two-child census](docs/reports/link-fit-init.json)

### 10.5 Link and join: keys, public values and checks

**Layers.** Four circuits: K, L (link), J0 (join over links) and J (recursive join). L uses the
SDK leaf preset, J0 and J the internal preset, and the arity is two. The aggregation layers
enable continuations and disable deferrals. Both children of a join are verified under one child
key and so have the same kind; a unary join is the lift from L to J0 and from J0 to J. A final
proof is always a join proof, because a link's actual cache is authenticated only by its parent
(section 10.7).

**Key pairs.** For a child VK V the pair is `(commit_child_vk(parent_engine, V).commitment,
V.pre_hash)`: the stack's cached-trace commitment of V's constraint DAG, computed with the
engine that verifies V inside its parent, followed by V's pre-hash under the stack's VK
serialization and transcript. These are stack commitments, never vlean object hashes. The
expected pairs are generated from trusted circuit definitions at the pinned toolchain and
presets: K with its pinned Lean primitive constants (decision 22), L over K with the leaf engine,
J0 over L and J over J0 with the internal engine. The native verifier holds these constants and
the trusted VK of the proof's layer. Setting the right pair in the trace generator alone
enforces nothing: each pair must be checked in a parent circuit and at the root. Current pins
are in section 10.17.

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
eight-limb cache commitment followed by the eight-limb pre-hash. Section 10.7 gives the join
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
fold, whose header carries the occurrence count. In the AIR equations below P(x,y)
denotes feed-forward compression, H(k) and H(k,s) the digests after absorbing the header
(k,0,…,0) or (k,s,0,…,0) from ZERO. Constant header digests are precomputed. Openings take free sibling digests; section 7.4 states the binding assumptions.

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
Each accumulator node uses two compress-bus lookups, absorbing the left and right children
in order from the precomputed NODE seed. A batch's export tree costs about three compressions per export for the
accumulator (the leaf and one node of two compressions), besides the `CORE` opening and the
mirror of K's own tree. A Replace with an empty path costs no compression. A Rearrange costs two
compressions per opened level and per inner node.

### 10.6 Link specification

Register 0–41 as required and 42–46 as optional. AIR 0 is the unchanged stock leaf
`VerifierPvsAir` (71 columns, 70 interactions, deferrals disabled). It checks K's **pre-hash**
by receiving one PreHashBus message per valid proof from ProofShape; its child-key receives and
its CachedCommitBus receive have count `valid · has_verifier_pvs`, hence zero for a K child. It
therefore leaves the advertised K cache free; the parent binds it to L's actual cache (section
10.7). AIR 2 is the unchanged `UnsetPvsAir` (no PVs, so `is_valid` is forced to zero). AIRs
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
missing table cannot balance an outstanding demand. The application compress demand P(x,y)=z sends
(x,y,z−x) to the stock table, byte(t) sends (t,8), power(e,m) sends (e,m), each with positive count and weight one.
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

**L42, import stream.** Columns item,end,total,i,k,Vrow,A,C,B,Lf,first. The item
and end flags partition the live rows. At row zero require i=0 for a live row
and look up A=H(87,total) with first=1. Constrain first=0 on all later rows. Require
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
limit (section 10.17). If L exceeds 2,000 columns, identify the excess by AIR and either reduce
width (for example, stage the two folds on separate rows with a constrained shared sibling and
direction) or derive leaf parameters for the actual key with the backend soundness calculator;
then recheck constraints and buses, the ≥100-bit target, padded heights and stacked widths, and
regenerate and recheck the consuming join keys and pins. Smaller batches alone cannot reduce
the registered column total.

A standalone link check (tests only) verifies with the trusted L VK, checks the flag-0, depth-0
profile at AIR 0 with the K pair pinned and the three other pairs zero, both roots at AIR 1,
zero PVs elsewhere, and exactly one actual cache, at AIR 3 index 0, equal to the trusted K
cache. Section 7.6 uses a join as the final proof.

### 10.7 Join specification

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
Both halves enter the argument (section 10.12).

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
are computed endpoints as required by section 10.5.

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

**Keys.** Each join key registers 45 AIRs (budgets in section 10.17) and fits 50 AIRs and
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
66 and 16 limbs on AIRs 0 and 1 and zero PVs elsewhere. Use the verifier's embedded VK for
(flag,depthOut)=(1,0),(2,1),(2,2) only; using that VK authenticates the root pre-hash.
Require exactly one actual cache at AIR 3 index 0, equal to L,J0,J's trusted
cache respectively, with no caches elsewhere. Compare both halves of each
initialized pair to the trusted pins: K,L in every profile, additionally J0 for
flag 2 (equivalently depthOut ≥ 1 among the accepted profiles) and J for depthOut=2. Require
zeros in every unset pair. Verify the STARK, compare
both statement roots with the accepted before and expected after and apply section
7.6, including the native theorem leaf and a path of unlimited length. Accept E, a
recomputed complete assumption tree or closure through a verified proof from E
as specified there. A root cannot be L; L alone is accepted only in a standalone key/cache test.

### 10.8 Link measurements

L's cached K constraint table occupies 168,161 rows, padded to 262,144,
within the leaf height limit of 2^21. Section 10.17 gives the key-specific estimates.

The planner supplies the link witness `vlean_prove::Boundary` alongside the K proof: the
`before` root, the anchor digest and its path from the anchor to `before` (each level a sibling
and a direction bit), the append/fill bit, one opening per K import occurrence in fold order,
and the export payload triples in K export order. The link computes the after root.

### 10.9 Join measurements

Key generation reproduces J byte for byte when rebuilt over itself, including its pre-hash, and
the four layer pre-hashes are distinct. The VK-specific calculator gives 100.107973 bits for each
join key, limited by WHIR. Over two link children the final-polynomial query table fills the
internal height ceiling 2^19 (section 10.4), so arity two is the limit for J0 under the internal
preset; over two join children it has 32,328 rows. All measured cases (binary and
unary joins over links and over joins, mixed child depths in both orders, a 256-level Replace and
a three-item Rearrange) fit the original parameters. A chain of 257 consecutive recursive lifts
verified at saturated depth two, which exercises the absence of a depth bound (decision 74).
[Per-AIR census, pins and chain record](docs/reports/b2-join.json)

### 10.10 Planner, pipeline and verifier

Section 7.8 describes the planner, the pipeline and the manifest. The host supplies Linux procfs,
sufficient physical memory, a writable target and working systemd cgroup v2 scopes with memory
and swap accounting. Planning rejects a budget above physical memory. Each job runs in a
swap-free scope with a separate execution limit.

The default build targets the host CPU. The executable requires those CPU features,
and proofs verify across native and portable builds. A join worker reuses its
locally generated child keys for proof decoding and validation. The native
verifier and the final publication check use the embedded verifying keys.
Kernel lookup requests on each bus are ordered
by canonical field limbs so dependent tables have reproducible row order. Join
proof bytes can vary even for identical children because OpenVM's EqBits witness
uses randomly seeded map iteration and parallel nonce grinding accepts any winner.

Link, Join and smaller kernel workers can request glibc's huge-page hint. At
launch the supervisor checks whether free blocks large enough for transparent
huge pages cover the worker's memory limit. This reduces synchronous compaction
on fragmented hosts. The estimate sums across zones and does not reserve pages.
Workers inherit any explicit `GLIBC_TUNABLES` setting. If the estimate is
unavailable the supervisor leaves the allocator defaults in place.

The supervisor admits ready jobs from one dependency graph. A certificate repair
precedes its K proof, a K proof precedes its Link, and a Join waits only for its
children. The last physical batch signals when it reaches the end of the input,
so the scheduler can lend spare cores while the planner finishes its manifest.
After the root Join self-check, the supervisor independently authenticates the
publication and saves the same bytes to `final.proof`. The scheduler charges each
job's hard scope limit against the machine budget. If no ready job fits, a single K
can start in an idle memory gap at a smaller certificate-read and trace limit. Its
full proving limit must fit beside the current planner lease after one active
proof exits. No new job or planner resize can take that space before the
scheduler grants it. K waits at the trace boundary and reads the lifted hard
limit before proving. A confirmed trace-scope kill or an unsuccessful resize
requeues K at its ordinary hard cap. The planner starts with idle admission
memory up to 25 GiB, the measured neighborhood of six recorders, within its
recording allowance. When a ready proof needs that memory, the planner parks new recording and
acknowledges once its remaining recording reservations plus 25% and the
coordinator allowance fit. The scheduler releases memory to proofs only after
checking the planner's working set and reading back
the lower hard scope limit. It can return idle memory to the planner between
proofs, but never offers it to recorders before raising the hard limit.
On a finite `VLEAN_WORKER_SLICE`, all scopes share the slice's aggregate limit.
Machine memory and available cores determine admission, not plan boundaries.
`VLEAN_MACHINE_MEMORY_MIB` can lower the aggregate admission budget. `VLEAN_JOBS`
caps proof concurrency. `RAYON_NUM_THREADS` can lower the effective core count,
and `VLEAN_KERNEL_THREADS` and `VLEAN_RECURSION_THREADS` set the per-job preferences.
The default sizes one concurrency lane per 8 GiB of admission memory, with a
minimum of one lane. The ceiling is the larger of three and the core count
divided by four rounded up. With at least 16 GiB and four cores it accounts
for measured CPU demand by job kind. Before proving K charges up to 1.5 cores. It then charges 65% of its
thread grant, compared with 82% for Link and 78% for Join. The planner charges for
its active recorders and coordinator. Grants do not change after spawn, and
phase changes can transiently exceed the soft CPU budget. The nominal thread cap
bounds oversubscription. With 16 cores and 24 GiB this gives five-thread
preferences and up to 26 nominal slots against a capacity of 16.8 estimated
cores. `VLEAN_CPU_SLOTS` instead charges each nominal thread up to a total of 125%
of the effective core count. Ready proofs can borrow above their preferences
from the remaining CPU budget. While planning or waiting for more kernels,
the launcher allows a share for future work and lends at most two threads
above the preference.
A kernel that needs over half the memory may take two extra threads
when they fit, without a larger minimum grant. The launcher can
suggest `--rows` but does not choose it for the caller.

A confirmed scope OOM can retry once at the job's original cap within the
machine budget. A retry reserves enough capacity to start after the proofs
already running finish. An aged large K uses the same backfill rule for
both threads and memory. Other jobs can use the remaining capacity. A retry
that cannot fit beside the planner waits without reserving the proof queue.
A restarted planner reconstructs the accepted prefix from recording checkpoints
and revalidates the streamed descriptors without cancelling proofs. A resource
failure cannot exclude a declaration. Partial
recovery acts on the lowest failing K batch only once all lower K batches have
succeeded and the planner has finished. Isolation or exclusion requires the
same K failure to reproduce in a fresh worker. An operational failure or interruption
stops and reaps outstanding workers before releasing the run lock.
Worker scopes have launch-specific names so cancellation can stop a scope even
when its launcher dies during registration. Failed scopes are collected.

The planning scope loads the export once and shares it with forked recorders using
copy-on-write pages. Available cores and swap-free host and cgroup memory set the
worker count. The streamed planner uses up to three recorders per eight cores,
subject to its current memory allowance. Its initial allowance is the larger
of the usual single-kernel allowance (up to 25,600 MiB) and the estimated
cost of the recorder pool (up to a third of machine memory). The recording
cap applies to both. When lending memory to proofs, the planner keeps its
minimum for the coordinator and ordinary recordings. On wider hosts it also
protects up to an eighth of machine memory for the pool, limited by the
pool estimate and the space left after reserving a full kernel. If the
proof queue empties, the planner can reclaim the available portion of its
initial allowance in one grant after the resize cooldown. The planner reserves
for shape measurement from expected live rows. Judgment cuts that inspect
materialized traces retain a higher reservation. When an isolated extended recording
can start with at least 13,056 MiB and leave room for a Link, its initial
request leaves that room. It keeps any larger grant already held and can
retry up to the same maximum after a confirmed scope OOM.
`VLEAN_PLAN_WORKERS` caps the count.
`VLEAN_RECORD_MEMORY_MIB` can lower the swap-free planning scope allowance
from the host/slice default, independently of `--memory-mib`. It cannot raise
the allowance above the host/slice headroom policy. Neither setting
is part of the plan binding. The planner uses free storage to set its lookahead
above one range per worker. Recorders can start the
halves of a measured over-budget range before that range reaches the consumer.
If the split window fills, the planner keeps a reference to each deferred
reply and schedules the earliest ranges as slots open. It reserves half
the split window for the current range where possible, always allowing at
least one pair of speculative children when two slots fit. A replacement pool
resumes outstanding splits with their original job indices and reuses
replies received while draining the old pool.
When a singleton reaches the default live-row probe limit, the planner can
retry it without a row ceiling in the same pool, even before its turn in
export order. It schedules the required retry first and leaves a worker slot
and memory for ordinary recording. Each extended recorder reserves at least
19,584 MiB. The streaming planner can request up to half its recording
allowance for the combined pool or use a larger existing grant. A fixed
scope cannot grow. If there is no room for overlap, the required singleton
retries alone. An explicit `--record-rows` limit remains binding.
Completed rows and padded shape determine whether the singleton fits whole
or needs a cut. A `plan_extension` event reports each pooled retry. The
planning timings count pooled retries, speculative starts, and other
recordings completed while a retry was running.

For full strict streaming runs the planner spends one in three proposal
dispatches on ranges containing large estimated units, then on ranges from
the far end of the export. These requests count against the same lookahead.
If an admission added at least half the live-row cap before its range failed,
a `plan_outlier` event identifies it. The planner queues a single extended
retry and records the ranges on either side separately. If attribution is
ambiguous it keeps bisecting. A waiting extension can reserve the next
available memory ahead of speculative work.

While waiting for a recording, the planner can publish a completed batch
whose dependencies are available from the base, earlier batches or earlier
members of that batch. The replayed external imports must also be available.
When a batch depends on an active extended recording, the planner may set
aside the affected units and their dependents and record the independent
remainder again, preserving relative order and whole admission units.
These batches pass the same export, row and shape checks. Each receives
the next publication index and bypasses refill. The timing report counts
these logical batches in `ready_batches`. Completion order can change
packing and the resulting accumulator root. Standalone planning, partial
runs, restricted selections, recovery selections and explicit recording
limits retain ordered acceptance.

A signal, cgroup kill or transport error
permits a retry alone in the scope. If an isolated recorder is killed by the
scope limit, the planner can wait for a larger allowance and retry that
recording, up to its full cap. The planner accounts for active recorders
through the cut and archive writes. Running out of scope
memory fails planning, even with `--partial`. Only a killed planner process with a corresponding
scope kill count can trigger a planner restart. On restart the supervisor
passes the published descriptor IDs alongside the new planning lease. The
planner replays that prefix in publication order before scheduling remaining
units. A prefix ending inside a cut replays the whole logical admission.
The supervisor checks each replayed ID against the original stream.
A capped census result is advisory, including for a declaration block.
Classification of an emitted failure uses the native checker on that singleton.
A recorder defect, importer commitment mismatch or internal panic fails planning.

The coordinator compares each reply's whole-unit exports with the importer and
uses the replayed import order to construct authenticated prefix paths. Each
strict batch has a stable physical index when accepted, including any pieces of a
cut. The planner publishes its checksum-addressed batch descriptor at that point.
A `plan_batch` event identifies the descriptor and reports whether the certificate
is ready or requires repair. K uses the certificate
and the import and export commitments. Link also uses the kernel proof, before and
after roots, and openings against that prefix. An aligned power-of-two block of
logical batches has the same internal joins in every extension of the prefix.
Those joins and the joins inside accepted cuts can start from the stream. Their
proofs are keyed by layer and endpoints. The final plan supplies global indices,
joins along the ragged right spine and any lifts required by its siblings.
The supervisor checks the streamed descriptors against the completed plan before
adopting early proofs at their canonical indices.

The run lock protects the binding, recording checkpoints and published index.
A recording checkpoint identifies the exact unit request and row cap under the
binding. A resumed planner checks its certificate checksum and applies the same
dependency and budget checks. Each ordinary certificate is
`certificates/<statement-key>.bin` with a `.check` sidecar binding the bytes and
row count to the run configuration. Cut certificates are addressed by their
witness SHA-256 in `jobs/`. The certificate cache hard-links those witnesses on
the same filesystem, with a copy fallback. Repair uses the archived witness.

The scheduling index and publication manifest live in `plan.json`. Batch
descriptors reference separate binary link openings. Each Join descriptor holds
its endpoints, children and any Rearrange input reference. Planning checks
paths and reconstructs before roots before committing the index. Proof workers
load the descriptor named on their command line. The K preflight still uses the
plan's padded-cell budget, independent of the actual scope cap. Join self-verification authenticates the planned
endpoints under locally generated keys. Publication authenticates the full
manifest independently.

Planning syncs the job files before publishing the index by rename. It retains
the active index's referenced job files through replacement and storage retries.
`manifest.json` copies the authoritative manifest from the index. A pinned proof
requires the index and its referenced files to match their checksums. Cache
write failures can leave ordinary certificates for repair. The planner refuses
a symlinked cache directory.
If the streamed planner runs out of storage while committing the index, it fails
without pruning files workers may still be using. After freeing storage, rerun in
the same work directory to resume.

The `plan_timing` event includes export import, recording, native replay, trace
measurement, certificate writes, consumption and cuts. It reports process CPU
for the measured phases, as well as splits, filtered batches and cache hits.
`plan_progress` counts committed export units and estimates singleton rows.
Scoped jobs report phase wall times, CPU time, faults and memory peaks.
`prove_progress` reports planned and proved batches, completed Links and Joins,
running jobs, committed memory and CPU, sampled worker memory and busy cores,
elapsed time and the estimated singleton row rate.

#### Command line

```text
vlean prove EXPORT [--initial FILE] [--partial] -o PUB [planning options] [--base FILE]... [--json]
vlean plan EXPORT [--initial FILE] [planning options] [--base FILE]... [--json]
vlean aggregate FIRST SECOND -o PUB [--base FILE]... [--work-dir DIR] [--json]
vlean attach LIBRARY --take CLAIM I[,J]... [--take CLAIM I[,J]...]... --export FILE -o PUB [--base FILE]... [--work-dir DIR] [--json]
vlean inspect FILE [--depth N] [--base FILE]... [--module-map FILE] [--full] [--json]
vlean rearrange INPUT [--tree EXPR | --recipe FILE] [-o PUB] [--dry-run] [--base FILE]... [--work-dir DIR] [--json]
vlean open PUB SELECTOR... -o CLAIM [--base FILE]... [--json]
vlean seal PUB SELECTOR... --axioms AXIOMS [--name NAME]... [--with CLAIM]... -o CLAIM [--base FILE]... [--work-dir DIR] [--json]
vlean hash NAME (--export FILE | --module MOD [--project DIR]) [--json]
vlean verify CLAIM [--initial FILE] [--export FILE] [--allow-unresolved-initial] --address H [--address H]... (--no-axioms | --allow-axiom H [--allow-axiom H]... | --allow-any-axioms) [--base FILE]... [--json]
vlean verify CLAIM --strict-publication PUB --export FILE --address H [--address H]... (--no-axioms | --allow-axiom H [--allow-axiom H]... | --allow-any-axioms) [--base FILE]... [--json]
vlean comparator --claim CLAIM [--config FILE] [--challenge-from-export FILE] [--json]
```

From the repository root, using the small PhaseA fixtures:

```sh
cargo build --release --bin vlean                                     # Build the CLI.
v=target/release/vlean; f=tests/lean; d=target/phase-example
mkdir -p "$d"
"$v" plan "$f/PhaseBase.ndjson" --work-dir "$d/base.work"             # Inspect the batches and pin the planned root.
"$v" prove "$f/PhaseBase.ndjson" --work-dir "$d/base.work" -o "$d/base.vlean"  # Prove the base from the empty accumulator.
"$v" prove "$f/PhaseA.ndjson" --initial "$d/base.vlean" --work-dir "$d/ext.work" -o "$d/ext.vlean"  # Prove the extension conditional on the base.
"$v" aggregate "$d/base.vlean" "$d/ext.vlean" -o "$d/closed.vlean"    # Discharge the base premises.
"$v" open "$d/closed.vlean" useAxiom -o "$d/theorem.vclaim"          # Extract the theorem opening.
address=$("$v" hash useAxiom --export "$f/PhaseA.ndjson")                       # Compute its address independently.
"$v" verify "$d/theorem.vclaim" --address "$address" --allow-any-axioms                                      # Read the proven address, axiom bound and trust basis.
"$v" comparator --config "$f/PhaseA.comparator.json" --challenge-from-export "$f/PhaseA.ndjson" --claim "$d/theorem.vclaim"  # Check the statement and permitted axioms.
```

All commands accept `--json`. With this flag the result is one UTF-8 JSON object followed by LF on stdout.
Otherwise stdout carries the human result. Progress, child process output and diagnostics go to stderr. Exit 0
means success, 1 means a rejected input, failed check or failed operation, 2 means bad invocation or inability
to start (including an unreadable explicit input, an unusable output path, or a missing tool). Missing or invalid
data discovered during checking, including an unresolved base or an absent required initial set, exits 1. Failed
verification prints only `Result: rejected` or `{"result":"rejected"}` on stdout and the reason on stderr. Other
failures leave stdout empty except for a completed planning report or comparator verdict. File-producing
commands sync the staged file before atomically replacing the file named by `-o` (also `--output`) on success. An output aliasing an input, including a resolved base, is a bad invocation (2). Failure preserves the previous file.
Repeatable `--base FILE` supplies a subtree source to any command that reads a layout, including references inside `--initial`. See “Layers and openings”
below.

#### Wire format

Publication (`.vlean`), claim (`.vclaim`) and declaration list (conventional suffix `.vlist`) share the reader
and writer in the `vlean-verify` library. Dispatch on the header, independent of filename. Each line is one
UTF-8 JSON object, terminated by LF. JSON whitespace and field order are free; digests commit to parsed values. Reject a byte order mark and CR before LF. The first is
`{"k":"header","format":"vlean","version":V,"hash_version":6,"kind":K,"before":P,"after":R}`, where K is
`"publication"`, `"claim"` or `"list"`. V is 2 for a claim and 1 for the others. P and R are accumulator digests. Every digest is a string of 64
lowercase hex digits: elements 0 through 7, each as eight big-endian hex digits with value below 2013265921.
Integers use decimal digits only, without sign, fraction or exponent. IDs are unsigned 64-bit integers.
Versions and tags take only the specified values, declaration header fields are below 2^30, and direction is 0 or 1. The remaining records have precisely the following fields.

| Record | Fields after `k` | Meaning |
|---|---|---|
| `set` | `id`, `axioms` | Define a local axiom list. IDs start at 0 in definition order. |
| `leaf` | `name,address,info,decl,set` | Display name (string), address and info digests, declaration opening, set ID. Push the section 6.5 leaf. |
| `empty` | none | Push E. |
| `base` | `root` | Push the referenced after root. |
| `node` | none | Pop right, then left. Push node(left,right). |
| `opening` | `name,address,info,decl,set,path` | One opened leaf with its exact name, local set ID and bottom-up path. |
| `proof` | `codec,data` | Exactly one final join proof. |

`decl` is a pair of outer hash preimages, address first, then interface. Each is `[tag,fields,payload]`, with arrays of
header integers and payload digests in the ranges, arities and order of `docs/hashing.md` sections 2–5.
Require a declaration pair (48/64, 49/65, 50/66, 51/67, 54/68–70 according to role, or 56/72), consistent shared
fields (including type and universe count where shared), and recompute both digests, requiring equality with
`address` and `info`. Tag 54 takes [role,i,j]: roles 0 (inductive) and 2 (recursor) require j = 0, while
role 1 (constructor) takes its constructor index j. The info tags are respectively 68, 70 and 69. This distinguishes
declaration leaves from section 8.14 judgment cores even in an assumption file. Digest-valued operands commit to
the user's interpretation of types, blocks and other dependencies. A leaf's display name is a lookup hint. It
supplies no evidence of their identity or soundness.

An opening's name is exact, and its digest must be the name digest in `decl`. Dots separate the components. A numeric
component is a decimal numeral. A string component stands in « » only if it is empty, contains a dot or consists of ASCII
digits, so `Foo.bar.1` ends in a number and `Foo.bar.«1»` in a string. Any other spelling is rejected. A name with « or »
in a component has no spelling and cannot be opened.

A set definition precedes its first use. Axiom addresses strictly increase in limb order. Recompute the section
6.4 set digest. Reject two definitions with equal axiom lists, unused definitions and dangling IDs. Each path step is
`[direction,sibling]`, where 0 means the running value is the left child and 1 the right child. Native openings
have no circuit depth limit. The proof codec is `"openvm-stark-v1"`: RFC 4648 standard padded base64, no
whitespace, of the pinned backend's `Proof<SC>::encode_to_vec` bytes, decoded for verification under the verifier's J0 VK (the shared join frame). Require
canonical base64 and exact consumption of the proof bytes when decoding. No keys come from the file.

- **Publication.** After the header, read only set, leaf, empty, base and node records. Fold the postorder tree,
  then read the final proof. Require a local leaf, exactly one stack result R and no underflow. Preserve
  left/right order, empty subtrees and repeated leaves. At most one base record is allowed, for a nonempty left
  child of the root. The base root need not equal the header's before root (after aggregation from E, P = E). A directly proved extension of
  nonempty P uses base(P).
- **Claim.** After the header, read one or more openings and their set definitions, then the proof. Each path
  ends at R. At P = E ordinary verification needs only this file and the verifier’s embedded keys.
- **List.** P must be E. Read leaf, empty, node and set records until EOF. Fold the postorder operations as
  above, then take the canonical tree of `docs/hashing.md` section 7 over the remaining stack items in bottom-to-top order. A plain
  sequence therefore hashes its leaves in file order, splitting at the largest power of two strictly below each
  length, with E for zero leaves. Explicit nodes can preserve a planned batch layout. Require the computed root
  to equal R. A list can hold one base record under the same rules as a publication. It represents trusted data and
  carries no proof. Interpreting it as assumptions resolves the base and visits every entry.

Reject unknown version, hash version, codec, kind, record, field, duplicate field (at any depth), missing field,
wrong type or arity, noncanonical digest, invalid order, malformed tree, blank line, extra header, and data
following the final proof. Never reduce malformed limbs modulo the field order. Use the same checks in planner
and verifier. Check the library boundary with
`cargo tree -p vlean-verify -e normal`. Its production graph must exclude `vlean-import`, `vlean-refcheck` and `vlean-plan`.

**Sealed claims.** `seal` writes claims of version 3, which `vlean_verify::bundle` reads. They have no roots, sets or paths. Each
line is exactly what the writer gives for its content, so that a claim has one encoding. The header is
`{"k":"header","format":"vlean","version":3,"hash_version":6,"kind":"claim"}`. One or more nodes follow, each with these records in
this order:

| Record | Fields after `k` | Meaning |
|---|---|---|
| `node` | `release` | Start a node. The release fixes the proof system, its keys and the codec. |
| `assumption` | `address,info,axioms` | A theorem that the node rests on, with its permitted axioms. Zero or more, with strictly increasing addresses. |
| `statement` | `name,address,info,decl,axioms` | A theorem that the node claims. 1 to 64, with distinct addresses. |
| `proof` | `codec,data` | The node's proof in base64. |

`axioms` is a strictly increasing list of standard axiom addresses. A statement's name and `decl` obey the rules of an opening, and
its tag is 50. The leaf of an assumption or statement is that of section 6.5 with the permitted axioms. The proof connects two
roots, which the reader computes: `after` is the canonical tree over the statements in file order, and `before` is E without
assumptions, otherwise node(E, A), where A is the canonical tree over the assumptions.

The last node is what the file claims. An assumption is discharged by the first node that states the same address, info and axioms.
That node has to be an earlier one. Every node but the last has to discharge an assumption. No node occurs twice. Another claim
takes over nodes byte for byte. A file has at most 64 MiB, 256 nodes and 1024 assumptions. All of this is checked before any proof.

**One-leaf examples.** The following are complete line sequences using string substitutions to fit a proof on
the page. The example is `axiom baseP : Prop` (the first four lines of `tests/lean/PhaseA.ndjson`). E, L, A, I,
N and T stand for these exact hex strings, in order:

```text
4eb417df5e6350e323b8fc7a1cdbe1f76c4be3d866b5e0a153ca947f2382ad07
701b4e58403204514d73fc2d275a9e447488f37f402d26fb390444353c81554e
6e3209d269e6c231671763f01e94b6574844eb9d46e59bc81022ccc402c7fa81
1ccf03a36a791afb441ec93117fbd6c8669eebd642f13afc271f1bf3056cf3de
5b0728d3189fe71116f9d4bf6d6430a5007a0e50384f25375abbb14a0f44bbb2
0d48f2454c058b8e6242906b3b0e4422529e3d960fa50ddd6769a3204abbca50
```

B stands for the padded base64 of the final proof produced by proving that four-line export from E. The claim
copies those exact bytes. In publication, claim and list order:

```jsonl
{"k":"header","format":"vlean","version":1,"hash_version":6,"kind":"publication","before":"E","after":"L"}
{"k":"set","id":0,"axioms":["A"]}
{"k":"leaf","name":"baseP","address":"A","info":"I","decl":[[48,[0],["N","T"]],[64,[0],["T"]]],"set":0}
{"k":"proof","codec":"openvm-stark-v1","data":"B"}
```

```jsonl
{"k":"header","format":"vlean","version":2,"hash_version":6,"kind":"claim","before":"E","after":"L"}
{"k":"set","id":0,"axioms":["A"]}
{"k":"opening","name":"baseP","address":"A","info":"I","decl":[[48,[0],["N","T"]],[64,[0],["T"]]],"set":0,"path":[]}
{"k":"proof","codec":"openvm-stark-v1","data":"B"}
```

```jsonl
{"k":"header","format":"vlean","version":1,"hash_version":6,"kind":"list","before":"E","after":"L"}
{"k":"set","id":0,"axioms":["A"]}
{"k":"leaf","name":"baseP","address":"A","info":"I","decl":[[48,[0],["N","T"]],[64,[0],["T"]]],"set":0}
```

#### Planning and proving

`prove` requests every public declaration in the export, including imported declarations present there. A plain
declaration is one unit; a block and all its public members are one unit. Inventory exclusions too, including
unsafe, unsupported and unaddressable units. Malformed input is a file error. Fully expand the supplied
initial layout (default E). Skip a unit only when all its public cores occur there. Equal names or theorem
addresses with different interfaces or axiom bounds do not qualify. For a partially present block, admit the
whole unit and export its missing members. An existing core supplies a prerequisite.

**Omitted proofs.** A `thm` record without `value` is a theorem that a claim or publication already proves, so the
project no longer has its proof. It must be a leaf of the initial tree with the same address and info, and it keeps
the axiom set recorded there. If the tree has it with several sets, the one contained in all others is used, and the command
fails if there is none. It also fails if the tree lacks the theorem, with `--partial` too, or if the export does not
declare every axiom of the set before the theorem. The theorem is only ever imported. Dependents compute their axiom
sets from it, so a dependent with an unchanged proof keeps its core if the original run used the same set. The
supervisor resolves the sets with the verifier's export reader and writes them as `axioms`, a list of name indices,
into the theorem's record in the work directory's copy of the export, which every worker reads. Other readers reject
this field. A derivation registry needs an export with every proof.

A theorem renamed after its proof was replaced has another address than its claim's opening. The export then contains the
theorem under its old name without a proof, and the new name as a theorem whose proof is the old one. Its axioms are those
of the old one and of its statement. `prove` and `attach` point out a statement that is only proved under another name. That
is a hint, since many theorems can share a statement.

Both commands inventory the export and record proposed batches through a scoped
worker of the same executable as in section 7.8. Native replay supplies the exact
external imports for each accepted batch. Report every
excluded unit, its members and reason, including exclusions propagated to dependents with missing prerequisites.
No exclusion ever creates a premise. With exclusions `prove` fails before publishing unless `--partial` is
given. In partial mode, isolate reproducible unit failures, exclude them and their dependents, replan from the
original base and prove the remainder. Successful partial publication exits 0 and reports all exclusions. Exclusions name unsupported or unaddressable inputs, kernel or declaration replay rejections, per-unit row or memory limits, reproducible singleton K failures, or missing prerequisites. A reference-check rejection of an emitted singleton is a `replay-reject: reference-check` exclusion. A reference-check failure on a batch of two or more declarations aborts planning without bisection, as do other internal errors. Without `--partial` the first failed K batch stops proving. An unavailable worker, an operating-system resource failure or a failed memory preflight fails the operation. With zero new batches there is no proof to publish
(section 7.8); `prove` exits 1, including with `--partial`.

Planning options are `--rows N` (rule rows per physical K batch, default 250000), `--memory-mib N` (K worker
limit, default 10240), `--record-rows N` (optional per-unit live recording row
limit), `--registry FILE.vreg` (optional derivation registry), and
`--work-dir DIR` (default `EXPORT.work`, appending the suffix to the
input path). The explicit row limit first records each unit separately and
excludes units exceeding it. Units that pass can still pack together. When
present the limit is part of the plan binding and keeps grouping in export order. With a graph the limit applies to the saved unit before decoding and to the assembled certificate.
The registry checksum is also part of the binding when supplied. Use the same
registry for planning and proving.
Budgets are positive. Memory below the fixed K floor (1807 MiB, 1700 MiB plus a planning reserve of 1,000,000 cells at 112 bytes each) or above physical memory is a startup error (2). For a split declaration, each piece’s estimate uses its measured padded cell count and can fall below the planning floor. Lock the work directory during updates. A busy work directory exits 1. Bind the plan and recording cache to the export
content, base tree, budgets and executable. Rerunning resumes by validating boundaries, certificates,
paths, roots and proofs as in section 7.8, regenerating stale or missing work. Use the same executable for
internal workers. `plan` stops before STARK proving. Only a plan with no exclusions writes its
after layout to `DIR/after.vlist`, which refers to a nonempty initial tree as its base. A changed planning configuration moves the old pin to `previous-after.vlist` and reports its replacement, even when exclusions prevent a new pin. In a work directory holding such a plan, `prove` produces exactly that
root or fails without replanning. A publication built on a nonempty list stays conditional until aggregation
with the proof from E of the initial layer.

Both commands report before/after roots, covered, skipped and excluded units, and the ordered physical batches
with their members, rule rows and estimated MiB. In JSON use `{before,after,covered,skipped,excluded,batches}`,
where a block’s unit name is its first inductive type’s name in export order. Covered and skipped are arrays of unit names, excluded entries are `{unit,members,reason}` and batches are
`{members,rows,memory_mib}`. The `prove` JSON report also includes `timing` with elapsed seconds,
summed job seconds and core-seconds by kind, unassigned CPU-capacity seconds by admission constraint,
selected units, physical batches, measured packed rule rows and an estimated
singleton row count and rate. A split unit contributes its expression-based estimate once. A completed dry run exits 0 even with exclusions or zero batches. On exclusion or
zero-batch refusal `prove` prints this report and exits 1.

#### Layers and openings

Let X be the canonical tree over logical batch roots, each the canonical tree of declaration leaves in export
order within that batch. From E, `prove` writes E → X. From M ≠ E it writes M → node(M,X), retaining M as one
left subtree and storing only base(M), its own leaves, sets, shape and proof. The reader checks the initial publication’s wire framing and base64 spelling without decoding its proof bytes. This is section 7.5's anchored extension. Circuit import and anchor paths must fit 256 levels.

**Large bases.** A run needs only the initial entries whose names its export declares. The work directory keeps the
initial tree with those entries, and with the digest of every maximal subtree that has none. The before root and all
import and anchor paths are those of the complete tree. An index of each base file finds the entries: the digests of its
tree and the record of each name. Building it checks the whole file. Indexes of files from 16 MiB are kept in
`$XDG_CACHE_HOME/vlean` (default `~/.cache/vlean`) under the file's SHA-256. The index and the pruned tree are producer data.
Verification never reads them.

Resolve a base by its after root among explicit files first, then sibling `.vlean` and `.vlist` files of the
referring file, in filename order. Check candidate kind and recomputed after root; fully expand recursively when
initial leaves, deep openings or an audit require them. Reject unresolved or cyclic references when expansion is
required. Equal-root files may have different proof histories. Never select a proof by a filename or a display
name.

`aggregate` authenticates both final join proofs under the local pins, checks each declared root pair and
layout, and requires FIRST.after = SECOND.before. Apply unary empty-path Replace lifts to the lower layer until
child layer flags match, then binary empty-path Replace (section 7.5 Extend). Verify the result at FIRST.before →
SECOND.after before writing it. Copy SECOND's after layout, including its base reference, with the composed proof and new
before root. Resolve its retained base chain using `--base` files, FIRST and then siblings, and reject an output that aliases any resolved layer. Refuse an existing busy work directory before parsing either publication. Resolve output conflicts before creating a work directory and hold the lock throughout authentication and proving. Cache intermediate proofs under `PUB.work` (or `--work-dir`), keyed by both input proofs. Authenticate cached results before reuse. Even an E-rooted aggregate keeps that base reference. The base's leaves and proof do not recur in
the file. General subtree embedding is outside version 1. Internal pruning of
split batches follows section 8.14.

`open` copies the publication proof and roots, checks the layout and emits the selected openings in argument
order, interning just their sets. SELECTOR is a display name, `address=H`, or `core=H`. Search the newest layer first,
resolving its base only for a miss; repeat per layer. Within the first matching layer require one distinct core
(otherwise request its core), choosing the first left-to-right occurrence of that core. Append the path above
each resolved base to its local path. Missing selectors fail. Opening a new entry needs only the top file. A
claim from an aggregate inherits its composed before root. Both `aggregate` and `open` print the output path, or
`{file,before,after}` as JSON.

**Attaching claims.** `attach LIBRARY --take CLAIM I,J --export FILE` puts theorems of claims next to a library, so that more
can be proved on top of both when only the claims are left. I and J are positions in the claim from 0. Each theorem has to
match an omitted proof of the export by address and info, and can be taken once. The export supplies the display names. The
library must start at `E`. Library and claims are authenticated first, and so is the result, which refers to the library by
root.

From `E → M` and claims `E → R` of version 2 it proves `E → node(M, C)`, where C holds the openings that were taken. Each claim
costs a Rearrange, to its own leaves with an `E` to be filled on their left, and a Replace, which fills it with the claims before
it. The last Replace puts the library left of all claims. A library proved by the first join layer is lifted once.

A sealed claim has no join proof to compose with. Its theorems are assumed. Let A be the canonical tree over them, in the order
of their addresses. A unary Replace proves `node(E, A) → node(M, A)`. With claims of both kinds a Rearrange then gives
`node(E, A) → node(M, node(C, A))`. A set of assumptions is not extended later, because a library starts at `E`.

**Sealing claims.** `seal PUB SELECTOR... --axioms AXIOMS` makes a claim of version 3. Its purpose is a proof that shows nothing but
the statements, which needs a proof system that hides its witness.

- *Selection.* A Rearrange takes PUB's proof `B → R` to `B → X`, where X is the canonical tree over the selected theorems with the
  axioms they use. Its paths can have 256 levels. The rule keeps any `B`.
- *Permitted axioms.* The claim states the set AXIOMS for every theorem, whether a proof uses all of it or not. It is a subset of
  `Classical.choice`, `Quot.sound` and `propext`. Let Y be the tree over the same theorems with this set.
- *Relation.* The proof of the claim shows that there is an X with a recursive join proof of `B → X`, and that Y is X with wider axiom
  sets at theorems. The circuit Z0 (`vlean-z0`) checks both. It walks X and Y as one paired tree of branches, theorems and
  copies. For a theorem it opens the address, so that only theorems are widened. All its tables are present with fixed heights, and the
  join proof is lifted twice first, so that no height depends on how it was made.
- *Assumptions.* If B is not `E`, it is `node(E, A)` as `attach` made it. The claims given by `--with` have to state every theorem of A,
  and the new claim contains those of their nodes that it rests on.

The proof system is a parameter of the format. A *release* is a number that fixes the proof system, its keys and the codec:

- Release 0 (feature `clear-release`) is for tests of everything else. It does not use Z0. Its proof is the join proof with the
  axioms that each theorem uses, which the verifier checks directly, and it hides nothing.
- Release 1 (feature `draft-release`) proves Z0 with the hiding proof system of `vlean-zk-prove`. The verifier `vlean-zk-verify` links
  no prover. Its key is embedded in `vlean-verify`, and `VLEAN_BLESS=1 cargo test --release -p vlean-prove --test z0 -- z0_key` writes it.
  All proofs have the same length. A verifier that takes release 1 relies on the soundness of this proof system, so a build
  without the feature takes no sealed claim.
- Release 2 (feature `draft-release`) is what `seal` makes with this feature. It hides which claims a claim rests on, and whether it
  rests on any. The file has one node without assumptions.

`seal` warns that the proofs of release 0 hide nothing, and that the proof system of the others is not reviewed.

**Hiding claims.** The recursive circuit Z (`vlean-zk-rec`) takes one or two proofs of its own proof system and shows a step between two
roots. It takes proofs of Z itself, and of Z1, which is the same circuit with another fixed table and lifts a proof of Z0. Its public
values are the roots and the keys of the three circuits, which a verifier compares with its own constants. A file never supplies them.

Say that a claim states Y and assumes the theorems A, and that the claims given by `--with` state A.

- Z0 proves `node(E, A) → Y` as for release 1, and Z1 lifts it.
- Each claim that states some of A is proved from `E`. A claim of release 2 is such a proof. One of release 1 is lifted, and if it
  assumes something, that is proved from the claims before it in the same way.
- JoinEmpty puts their trees together, and a Rearrange opens A in the order of the assumptions, next to an empty tree. This proves
  `E → node(E, A)`. For more than 63 assumptions it takes several Rearranges, whose trees are joined first.
- Replace appends the lifted proof, which gives `E → Y`.
- Without assumptions there is only the lifted proof, and Z proves the same step again. So a claim that rests on nothing looks the same.

`fv/` covers neither Z0 and Z, nor `vlean-zk-prove`, `vlean-zk-verify` and `vlean-zk-rec`, nor sealed claims.

#### Inspecting and rearranging accumulators

`inspect` expands a publication or declaration list, including its referenced bases.
It prints a tree in preorder, left child first, with paths, root digests, declaration
counts, heights and names. The terminal shows the first 12 hex digits of each root.
Use `--full` or `--json` to get complete digests for recipes.

Subtrees with one declaration show its name once. Larger subtrees show the first and last declarations
in left-to-right tree order, skipping empty children. These endpoints describe the
layout order even after reordering or duplication. A subtree without declarations
shows `empty`. The root is at depth zero. A leaf or an empty node has height zero.
`--depth N` shows nodes through depth N, with counts, heights and names computed
over each entire subtree.

JSON has `{before,after,nodes}` with one `{path,root,declarations,height,first_name,last_name}`
per displayed node. Both names are null for a subtree without declarations and
equal for a single declaration.

Declaration names include their Lean namespace. The defining module is separate.
For example, the name `Subtype.mk` belongs to module `Init.Prelude`. To display
both as `Init.Prelude - Subtype.mk`, generate a map from the compiled modules
in the project and toolchain used for the export.

```sh
lean +leanprover/lean4:v4.36.0 --run scripts/inspect-modules.lean Init > modules.json
vlean inspect init.vlean --module-map modules.json --depth 2
```

For a Lake project, run `lake env lean --run /path/to/scripts/inspect-modules.lean MyModule`
from the project root after building it. The script accepts one or more module
names and includes their imports. It omits
ambiguous spellings that map to multiple modules. The file is a JSON object such
as `{"Subtype.mk":"Init.Prelude"}`. Unmapped names still appear on their own.
With `--module-map`, JSON nodes also include `first_module` and `last_module`, each
null if unknown. Module labels come from the supplied file and are unauthenticated.
They have no effect on digests, selectors, proofs or verification.

For example, after appending four libraries the tree might be `(((A,B),C),D)`. Inspect the
boundaries, preview a balanced layout, then prove it before extending the accumulator again.

```sh
vlean inspect accumulated.vlean --depth 3
vlean rearrange accumulated.vlean --tree 'balance(LLL,LLR,LR,R)' --dry-run
vlean rearrange accumulated.vlean --tree 'balance(LLL,LLR,LR,R)' -o balanced.vlean
vlean prove next.ndjson --initial balanced.vlean -o next.vlean
```

Every selector starts at the original input's after root. Use `.` for that root (the default)
or a sequence of `L` and `R` for a path. A pair `(A,B)` builds a branch, and `empty` inserts
the empty accumulator. Thus `(R,L)` swaps the two children, `L` drops the right child and
`(L,(L,empty))` retains two copies of the left child. `balance` takes one or more expressions
in order and recursively splits at the largest power of two strictly below the argument count,
preserving each argument's internal shape.

Use `--recipe layout.json` in place of `--tree` to name subtrees. For the same four libraries,
the file can contain

```json
{
  "version": 1,
  "subtrees": {"A": "LLL", "B": {"path": "LLR"}, "C": "LR", "D": "R"},
  "tree": "balance(@A,@B,@C,@D)"
}
```

A binding can also be `{"digest":"H"}` where H is the full digest from `inspect --full`. This selects
a shortest matching path, breaking ties leftmost. Names start with an ASCII letter or underscore
and may continue with ASCII letters, digits, underscores, dots or hyphens.

`inspect` and `rearrange --dry-run` check layouts without authenticating proofs. A dry run
creates no files. The report gives the initial root, input and output roots, declaration counts
and heights, selected subtrees, removed and duplicated declarations, item and path row counts
and maximum opening depth. Counts track input occurrences. An unselected occurrence counts
as removed and each selection beyond its first counts as a duplicate, even for overlapping
subtrees. The dry run checks two table limits of the Rearrange circuit, up to 2¹⁹
items (selections, empty trees and branches) and
2¹⁹ path rows (one plus the path length per selection), with at most 256 levels per opening.
In JSON, `capacity_check` is `item_and_path_limits`. The dry run cannot guarantee that
the full recursive trace fits. Check the output height when planning a later extension,
since a new import may need to open a leaf all the way to the new root.
An all-empty result can be previewed, but has `publishable: false` because a publication
must contain a declaration.

Without `--dry-run`, `-o` is required. For an input proof P → A, `rearrange` authenticates
the input, proves P → B by a recursive Rearrange and authenticates the result before saving.
The output includes the entire selected layout, including any leaves copied from bases.
This can increase the file size. The original initial root P and its obligations remain
unchanged. The prover checks the complete trace against the Join key's capacity before
proving. It uses a 10 GiB systemd scope with scratch space under `PUB.work` or `--work-dir`.
On success the command prints the output path and reports removed and duplicated
occurrences on stderr, or prints `{file,before,after,removed,duplicated}` as JSON.
Use the resulting publication with `open`, `aggregate` or `prove --initial`.

#### What verification establishes

1. Parse the claim, supplied initial data and options under the format rules. For each opening check the declaration preimages, hash its sorted axiom list, core and leaf, and fold its directed path to the declared after root.
2. For E accept the empty accumulator. If an initial file was supplied require its fully expanded root to equal
   E as well. For P ≠ E require `--initial` naming a publication or list. Expand and hash every initial leaf
   occurrence, set and branch, compare the result to P and retain all premises. A missing file argument, opaque
   subtree or mismatch rejects. An initial publication supplies trusted interfaces and bounds even when it
   carries a proof. Reject a reserved name at any address other than its pin. When `--export` is
   supplied, derive and compare the address and info for each initial declaration named in it.
   An incomplete derivation or an interface mismatch rejects. By default, entries absent from
   the export also reject. With `--allow-unresolved-initial`, keep absent entries as premises
   and report their publication labels, addresses and committed name digests. The option
   requires `--initial` and `--export`.
3. In strict mode, audit the complete publication against the supplied export as described below.
4. Generate the local K, L, J0 and J pins, decode the final proof, check its allowed profile, public-value
   layout, commitment/pre-hash pairs and cached commitment, and natively verify its STARK as in section 10.7.
   Match both authenticated public roots to the header.
5. Require at least one `--address` and an opening for each requested address. An opening whose
   full core occurs in the initial tree cannot by itself satisfy the request. A requested inductive type,
   constructor or recursor also requires `--export` and a matching address and info from that
   export. Require one axiom policy. Repeat `--allow-axiom` to set an allowlist, which each
   opening's bound must be a subset of. `--no-axioms` requires every opening to have an empty
   bound. `--allow-any-axioms` accepts any bound and prints it.

Under sections 5.2–5.5 and 7.4, from E each opened declaration in the consumer's interpretation satisfies
section 5.1: its addressed environment is accepted by the reference theory, its interface is sound, and its
dependencies use only axioms in the exhibited bound. For a theorem some proof of that statement exists within
the bound. P ≠ E gives this same conclusion **conditional on every listed initial core being valid in the same
interpretation**, including its interface and axiom bound. Other openings in the same claim may be premises. Verification
does not identify a particular proof term, establish minimal axiom use, or validate the meaning of
publisher-chosen addresses. Compare against addresses computed independently with `vlean hash`; for an
interface-specific claim also compare the info digest in the JSON result.

Human success output is exactly the following lines, replacing braces with values. For P ≠ E replace the first
line with `Initial: {N} trusted declarations ({P})` and the last with
`Result: accepted (conditional on {N} trusted declarations)`. N counts leaf occurrences. If any trusted
axiom leaf (tag 48) omits its own address from its bound, print `Trusted axioms missing self: [{addresses}]`
immediately after the Initial line. List every such occurrence in tree order. These premises can hide axioms from derived bounds. Repeat the Proven line for each
opening in claim order; brackets contain comma-separated addresses, with no spaces, and can be empty.

```text
Initial: empty accumulator ({P})
Proven root: {R}
Proven: {address} axioms=[{addresses}]{premise_suffix}
Result: accepted
```

JSON success is `{"result":"accepted","conditional":C,"before":P,"after":R,"initial":S,"assumed_axioms_missing_self":A,"proven":O}`. C is true exactly when P differs from E. A lists the addresses of trusted axioms missing themselves, in the same order as the human report. S is
`{"basis":"empty","trusted":[]}` or `{"basis":"trusted","trusted":[...]}`. Trusted entries (left-to-right, all
occurrences) and O (all openings in claim order) contain `{address,info,axioms}` with the actual address lists.
When an initial export audit runs, the human verdict lists unresolved initial entries and S includes
`unresolved` with their publication labels, addresses and committed name digests. Rejection for unresolved entries reports the same
list on stderr and, in JSON mode, under `initial.unresolved`.
Each opening also has a boolean `premise`. When its full core occurs in the initial set, the human suffix is ` (trusted premise)`; otherwise it is empty.
The proof of a claim authenticates membership. `--strict-publication PUB --export FILE` additionally requires P
= E, the same proof bytes and roots in PUB, resolves its entire tree, and recomputes each address and info from
the consumer's export before folding every declaration leaf to R (section 8.14). Reject any unmatched interface,
judgment or unexpanded subtree. This mode excludes `--initial`. Address and axiom requirements apply only to the claim openings.
Strict success prints the same empty-accumulator success lines shown above.

#### Hashing and comparison with a challenge

`hash` resolves NAME in a kernel export, or runs `lake build +MOD` in the given project (default current
directory, requiring an existing `lake-manifest.json`) then runs the selected toolchain's bundled `leanexport MOD -- NAME` in its Lake environment. Look up
the exact exported name by components. Dots separate components. Unquoted ASCII decimal digits denote a numeric
component of arbitrary size with no leading zero. Other nonempty unquoted components are strings and cannot contain guillemets.
Enclose a string in `«…»` to include dots, use the empty string, or preserve digits as text (the closing `»`
cannot occur inside). Thus `A.1`, `A.«1»` and `«A.1»` are distinct. Reject duplicate declarations
and absent, ambiguous or unaddressable targets. Stdout is the address alone plus LF.
JSON gives `{kind,address,info,axioms,core}`, with kind one of axiom, definition, theorem, opaque, inductive,
constructor, recursor, quotient. Compute the section 6.4 list including proof dependencies when available; if
the statement resolves but a theorem body or a proof dependency declaration is absent, axioms and core are null.
The consumer-side resolver agrees with the importer on the address and info digest of all 59,979 declarations in the [pinned Init export](docs/reports/b4-checks.json).
Consumer hashing traverses term, universe and declaration dependencies iteratively and rejects cycles. Intake in `vlean-export` rejects a dangling or forward name, level or expression table index in every table row and in the root references of every safe declaration, so only declaration dependencies can form a cycle; the resolver refuses an unsafe declaration, or a dangling reference in one, when it reaches it. The theorem tag, universe-parameter count, name digest
and type digest (including the addressed statement closure) determine a theorem address. Keep Serde JSON’s arbitrary-precision feature unified across the workspace so numeric Lean name components above u64 remain exact. Replacing a challenge proof containing
`sorry` leaves that address and info unchanged and may change the axiom bound.

`comparator` uses the current project and Lean 4.36's `comparator.json` (or `--config FILE`). Require string
challenge_module and solution_module, a nonempty theorem_names string array, and an explicit permitted_axioms
string array (possibly empty). Treat null optional fields as omitted. Accept omitted or empty definition_names. Nonempty definition_names is an unsupported request (2).
Require `solution_module` as a module name. Never read or build that module. Warn about unknown configuration keys on stderr. Unquoted numeric name components denote numeric Lean name components in vlean. Lake’s `String.toName` reads them as string components. Unsupported checker requests (nonempty external_kernels,
enable_nanoda=true or `--paranoid`) are startup errors (2). The options `--solution-from-export` and `--inadvisably-no-sandbox` are unavailable. On every build report `Challenge build sandbox:
disabled` on stderr.

1. Validate configuration and required files/tools. For a build require the project's `lake-manifest.json`. A
   missing or malformed configuration or inability to start exits 2.
2. Build challenge_module and export the named theorems **and permitted axioms** in the project toolchain as for
   `hash`. With `--challenge-from-export` use that export directly. Its correspondence with project source is a
   premise. A started build or export that fails exits 1.
3. Require each target to be a theorem and each allowed name to resolve to an axiom in that export. Compute
   theorem address and info and the set of allowed axiom addresses locally.
4. Verify the entire claim as above, requiring P = E. For every named theorem require an opening with that exact
   address and info. Enforce the challenge allowlist on all openings, including the empty-list case. A missing or wrong-kind challenge declaration and any other rejection exit 1. Human acceptance lists each theorem name, address and opening axiom names before the verdict. Rejection identifies the failed check on stderr. Print `Result: accepted` or `Result: rejected`, or the single JSON field `result` with
   that value. Acceptance exits 0.

The verdict preserves kernel-level statement identity modulo section 6.2’s erasure of binder names, binder info,
metadata and universe parameter names. Lake compares universe parameter names. Three requirements are stricter
than Lake’s: every configured theorem needs an opening, the permitted list applies to every opening, and each
permitted name must resolve to an axiom. The claim establishes the permitted-axiom upper bound under vlean’s
pinned theory and assumptions. The solution source is never built or compared. Challenge configuration and
build code run with the caller’s privileges.

### 10.11 Composition demonstrations

Six strict demonstrations over the pinned `Init` export exercise each composition operation of
section 7.5: a base publication from E, links of independent theorems closed by extending the
base proof, binary Replace with one copy of the base in the manifest, a further extension, and a
link against a stale duplicate root that reuses the validated K proof and certificate, whose
duplicate base Rearrange removes. Attaching the closed stale-root proof and rearranging yields
the same root as extending directly; a mixed before tree shows conditional composition on a
single premise. The native verifier accepted every theorem opening, unconditional or conditional
on its prescribed basis, and rejected a conditional proof under an unconditional policy, an incorrect expected
root and an incorrect before tree
([demonstrations and consumer checks](docs/reports/s1-demonstrations.json)).

A kernel key with the same frame but a 17-bit range table gives L and J0 proofs whose STARKs
verify under the production keys, yet the native root check rejects them at the kernel pair,
although L's pre-hash agrees: K is bound by the kernel pair of section 10.7, not by L's pre-hash
([native checks and pins](docs/reports/b4-checks.json)).

### 10.12 Interface of the stock verifier that the argument relies on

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
comparison and recursive rebuild in section 10.7 permit both child profiles under J.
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

### 10.13 Limits of the independent review

The independent soundness review of the recursion layer stopped at K's two public digests. It
did not compare the verifier's export hashing with K, audit the stock GKR/LogUp internals or the
native trace-height checks, or assess the binding of the accumulator node or questions 11 and 13.
The stock verifier's internal correctness and the cryptographic and recursive extraction
assumptions remain premises. Review records are in `docs/reports/reviews/`.

### 10.14 Block openings in K

For a block with m members the independent `block-type` opening requires m spec
digests and m compressions. K shares a prefix table across occurrences with identical
(u, params, count, member specs). Each distinct opening contributes m+1 live rows (the
base and m absorptions), m recursive prefix lookups and one terminal prefix lookup per
occurrence, so t openings of the same block perform m block compressions rather than
t. Member-address compressions cost one per occurrence. A reusable block opening must
bind (root,u,params,count), enforce exactly one increment per member spec and require
its terminal index to equal count; the reference checker checks the same list length.
`docs/rules.md` gives the streamed hash premise of every rule.

### 10.15 Admission batches and the K memory budget

K accepts multiple ordinary, mutual and nested inductive blocks in one proof.
A nested certificate reads the context before its block at rank `first`, and
its admission and publication rows are at `q` (`docs/rules.md` section 9.5);
imports have rank zero. The block facts
include the structural root. The member address opening combines it with the interface root
before checking `ADDR_MEMBER` (`docs/hashing.md` section 5.2). Disjoint admission spans and strict premise ranks order
these uses. The recorder emits a nested certificate's rows when the batch is
materialized. K's export selection can omit ordinary public members. Section 7.8 gives
the planner's whole-public-unit policy: the reference checker accepts a
certificate that exports only part of a public block. Plan validation requires every
missing public member, in admission order. An ordinary family whose constructor mentions a previously
admitted nested type needs the published address while hashing its specification;
replay seeds these claims before hashing the families and checks them at the
publication rows, as K does.

**Budget.** The default requests 250,000 catalogue rule rows and 10,240 MiB per K.
The planner prices an admission unit at 34 singleton rule rows per distinct
expression node. For an inductive block it uses the block's node count once. The
initial cut prices each unit at 25% of estimated singleton work up to one eighth
of the row budget (one sixteenth for expression rows) and 55% on the excess.
This accounts for reuse among small declarations. The planner aims at 88%
of the row and variable memory budgets.
These estimates only affect which ranges it tries. For R rule rows and X
estimated expression rows, the variable memory model uses 1,000,000 + 160R + 256X
padded cells with X estimated at half the rule count. The total estimate includes
a fixed 1,700 MiB reserve and ceil(112 × cells / 2²⁰) MiB for the variable part.

A nested block is one admission unit, so the planner cannot split it. Measured on 2026-12-11
under a 14 GB memory scope: one kernel proof of `Lean.PersistentHashMap.Node` (25,359 rows)
proved and verified at a 5.7 GB peak, and `Lean.Json` (50,202 rows) did not fit in 14 GB. These
are measurements on one machine, not guarantees.

The planner checks the recorded rule count and measures the exact padded K shape
without constructing the trace matrices for ordinary batches. K checks the shape
again from its materialized traces. The 10,240 MiB default admits up to 79,953,920
actual padded cells. Accepted batches retain their boundaries even when they
leave spare capacity. Runtime K admission takes the larger of the packed-row and
padded-cell working-set predictors outside its measured working-set bands.
The K reservation has a minimum for the worker's startup overhead, a separate
band at 2²⁵ LogUp GKR leaves and a floor for shapes with at least 2²⁶ leaves.
Each present AIR contributes its number
of interactions times its height lifted to the backend's minimum. The backend
pads the sum to a power of two with room for an additional leaf. The planner
records this shape for both ordinary and cut batches. When the shape is absent,
rows and padded cells conservatively estimate the larger memory band.
K and Join estimates generally include an 8% margin rounded up to 256 MiB.
The measured medium K and ordinary Link bands use caps based on their observed
spread. All execution limits are subject to the job's full scope cap.
These execution reservations do not change which batches fit the plan. The reserve is empirical. Unit 3949 proves inside
10,240 MiB when run directly with 88,126,700 padded cells (section 13, question 19).

**Witness gates.** The AIR requires a zero multiplicity on a disabled provider row, and
a padding row's zero-valued message can match a live request. The CPU witness filler
therefore checks each variable-multiplicity provider's gate as well as row validity or
the member selector before assigning a count. Specification construction asserts that
each such gate reads only current-row cells and that column zero is valid.

### 10.16 Certificate-wide reuse of derived facts

Section 8.4 gives typing, reduction and equality facts their meaning through the
terms on the bus. A free variable carries its type. Universe parameters carry
positions. The scope used to translate a kernel handle can differ between two
fields of one row. For example, level instantiation interprets the source
expression in the declaration's parameter order and the result in the caller's
order.

No catalogue premise or conclusion has an implicit current declaration scope.
The closed substitution shortcuts test a bound on a stored node.
The declaration interface and recursor rules bind universe bounds to their slot
or explicit count. A completed fact can therefore serve any later consumer of
the same tuple. Reordering two parameters can change that tuple. Renaming them
while preserving their positions can preserve it.

The recorder indexes each ordinary conclusion by its relation and all bus
arguments. A hit supplies the first provider's rank. The consumer computes its
rank from its actual premises and its admission floor. Section 8's free
multiplicities account for all uses. Every optional expression comparison uses
a single field scope. Within that scope positional translation is injective on
raw terms, since a parameter position identifies one name, constructors are
interned and an opening identifies its domain and depth, so raw optional-premise
decisions agree with their wire guards.

On the matched strict 3,450-unit prefix, reuse reduced the certificates from
4,084,892 to 2,613,970 rule rows ([measurement records](docs/reports/certificate-reuse.md)).

### 10.17 Recursive keys and budgets

K uses the production app(24) parameters. L uses the leaf preset and both joins use
the internal preset. Each key must meet the VK-specific 100-bit floor (section 8.12 says where
it is checked); WHIR is the limiting term for all four keys. The default app preset's 100-AIR inventory
assumption is exceeded (section 8.12). Registered budgets:

| Key | AIRs | Registered columns / interaction slots / scalar constraints | Constraint-DAG rows cached by the parent | VK-specific bits |
|---|---:|---:|---:|---:|
| K | 238 (before the nested port) | 25,146 / 9,841 / 12,446 | 148,520 | 100.089831 |
| L | 47 of 50 | 1,994 of 2,000 / 638 / 2,655 | 25,524 | 100.011720 |
| J0 | 45 of 50 | 1,834 of 2,000 / 636 / 2,600 | 22,460 | 100.107973 |
| J | 45 of 50 | 1,834 of 2,000 / 636 / 2,600 | 22,426 | 100.107973 |

K's figures above were measured before the nested certificate (`docs/rules.md` section 9.5)
added 18 AIRs and 255 buses. With compact instantiation K has 256 AIRs (46 groups),
420 buses and 30,538 columns. The app(24) calculator reports 100.089831 bits for this key.
The table's DAG rows and VK-specific bits predate the port. Before the port K used 165 buses, and its largest
individual width, interaction count and scalar constraint count were 791, 741 and 761. Every
measured L trace fit its 2²¹ height ceiling; a measured binary J0 had stacked widths 97
plus one cached, within 512 (its final query table is in section 10.9). The
`judgment_boundary_production_key_pins` test in `vlean-join` checks all four
cache/pre-hash pairs. Next to it, `embedded_keys_match_the_circuits` compares the
verifying keys embedded in the verifier with the generated ones. With `VLEAN_BLESS` set, both
tests record the generated values. The crate's `keys` example regenerates the pairs,
per-AIR inventories and security terms.

### 10.18 Cutting an admission into judgment pieces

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

**Selecting cuts in the planner.** The planner chooses cuts greedily by rule rows removed
from the admitting cone per padded cell. For large sources, estimated cone sizes shortlist the
candidates. The planner scores trial certificates by exact padded table heights, including
shared open DAG nodes and the compression table. It rebuilds the winning provider and checks
its shape against the actual K traces. One judgment export per producer and one K per piece
simplify placement but can add fixed proving costs. For an over-budget single operation or
final admission, the planner reports the rule, remaining rows, padded cells and budget.
The implementation needs the complete recorded
certificate in memory, and failure of this greedy search does not establish an optimal lower
bound.

For large cuts the planner writes each accepted piece to private scratch with a digest.
After checking the junctions and assigning store IDs, it moves the reloaded rule rows into
the assembled witness and rewrites their references in place. It replays that witness,
then reloads the original pieces and verifies their digests again before archiving them.

The planner measures the padded traces of accepted batches and cut pieces,
including auxiliary relations. A cut is accepted only when the unsplit recording's
imports occur in the accepted prefix. Assume mode can treat a refused declaration
as an assumption. Strict mode excludes the dependent unit.

**Partitioning a saved recording.** The planner partitions a saved ordinary
certificate along the premise providers of its admitting row. Small judgments and structural
premises stay with their consumers. A later use of a judgment assigned to an earlier piece adds
an export there and an authenticated rank-zero import at the use. A piece may export several
judgments. Each piece carries its own restricted stores and undergoes native replay and actual K
trace generation. If the padded layout exceeds the memory model, the planner subdivides the
affected group and preserves its required outputs.

Cuts cost more total work than the unsplit admission: on the two largest Init units the
pieces use 1.49× and 1.365× the rows and 2.63× and 2.565× the padded cells, and across
all oversized Init units about 1.28× and 1.91×
([survey](docs/reports/judgment-split/g8/survey.md)). The planner prices the
mandatory row and expression cones of a fixed recorded provider graph; for those two
units K needs at least 3,781 and 3,453 MiB, but search failures at a given budget do not
establish a minimum machine size
([mandatory cones](docs/reports/judgment-split/g8/48690-floor.json)).

### 10.19 Init coverage, machine size and open items

On the pinned export the recorder records and replays all 58,547 admission units. At the
standard worker (250,000 rows, 10,240 MiB) all but 96 units fit one K proof whole, including all
605 inductive blocks, which K cannot cut; the 96 require judgment cuts (section 10.18)
([census](docs/reports/init-row-census/report.md)).

**Machine RAM.** A plan-only run of the pinned Init export at `ed29927`, with
`--rows 1000000 --memory-mib 28000`, covered all 58,547 units with none skipped or
excluded in 57 min 18.71 s. Its planning scope peaked at 19.75 GiB and the work
directory occupied 48.09 GiB. The plan had 370 logical batches, 397 physical K
batches, and 8 units cut into 35 pieces. It generated no proofs. G8
separately measured the recorder of unit 48690 (the largest Init unit by rows) at 16.53 GiB, under a
22 GiB private limit. The verified publication of unit 4411 peaked at 7.20 GiB for K, 3.84 GiB
for Link and 3.70 GiB for Join, and ten verified K pieces of 48690 at 7.32 GiB. A nominal 16 GB host
(10.90 GiB after a 4 GiB reserve) cannot record or cut 48690; it would have to be recorded and
cut on another host ([per-unit survey](docs/reports/judgment-split/g8/survey.md)).

**Full Init publication.** With an empty initial accumulator, the pinned Lean 4.36 export
produced 626 contiguous logical batches covering all 58,547 units, with no assumptions,
exclusions or skips. Thirteen units split into 87 pieces. The resulting 700 kernel proofs,
700 Links and 763 Joins yielded one proof for 59,979 distinct declaration addresses.
The release v2.1.0 verifier accepted the aggregate with the compact instantiation keys.
Strict publication checking matched the leaf interfaces to the export. See
[the full run](https://github.com/zksecurity/vlean/pull/74) for the input digest, parameters
and measured resource use.

## 11. Witness generation

```
lean4export  ->  import  ->  plan  ->  trace  ->  certificate  ->  trace generation  ->  prove
```

- **Import.** Parse the NDJSON export, drop names and metadata into a side table, drop `unsafe` and
  `partial` declarations, compute addresses, info digests, and axiom sets with `vlean-hash`, and
  build the declaration DAG. The export already contains the kernel-generated recursors, which
  give the canonical info of block members and which the tracer uses as hints.
- **Plan.** Pack ready admission units greedily under the row and memory budgets of section
  10.15. Compute every batch root and import path as in section 7.5.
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

The tracing kernel is a function-by-function Rust port of
[Lean v4.36.0's C++ kernel](https://github.com/leanprover/lean4/tree/611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9/src/kernel),
since emitting rule instances touches every function of a kernel (decision 18).
`nanoda_lib` and `lean4lean` remain references. `nanoda_lib` checks the pinned `Init` export
without error and serves as a second oracle. The port is tested differentially
against the official checker on the `lean-kernel-arena` suite, which includes proofs that must be
rejected. Its divergences from the C++ kernel are listed in `crates/vlean-trace/PORT.md`.

### 11.1 Import

`crates/vlean-import` reads lean4export output (from a file or a pipe) and computes addresses,
infos, and axiom sets without type checking. Reports for the `Init`, `Std`, `Lean` and `Mathlib`
exports are in `docs/reports/import-*.json`. Use the default lean4export settings. They remove `mdata` and normalize
let `nondep` flags to false. With `--export-mdata`, readers reject the whole file if any
addressable declaration violates the metadata position rule in `docs/hashing.md`, even when a user selects
a different declaration. The pinned Init export with that option contained 8,610 metadata
rows and 6,909 lets with `nondep: true`. Of 58,547 declarations, 4,754 violated the position
rule. The default export had no metadata rows or true flags.

The importer and tracer size some tables by the greatest ID, so a sufficiently sparse ID can cause
allocation failure. Both follow every reference chain iteratively. They run in `vlean`’s producer
commands on a 128 MiB stack, which bounds the recorder’s recursive term walks. The verifier reader
uses hash maps that accommodate sparse IDs, but storing the full spelling at each name row costs
quadratic memory along a name chain; `plan` and `prove` also read the export with it. It traverses
expressions, levels and declaration dependencies with explicit work lists, so their depth is bounded
by memory rather than by the stack. Genuine lean4export output for Init is far from these limits.

The design relies on the following properties of the pinned exports.

1. **Axiom sets.** Every export has exactly nine distinct axiom sets, over the four axioms
   `propext`, `Quot.sound`, `Classical.choice`, and `sorryAx` (the last only in its own set).
   On sampled theorems of Mathlib and `Lean`, the importer's sets agree with an exact
   reachability computation in Lean that follows `CollectAxioms`' edges. They differ from `#print axioms` once
   (`Float32.ofModel.inj`), where `#print axioms` is wrong: its cache records an inductive's
   axioms while one of its constructors is still being processed, so the inductive's set misses
   that constructor's axioms. vlean's set is the correct one for the rule of section 6.4.
2. **Recursor order.** lean4export lists the recursors of mutual and nested blocks in no fixed
   order. The importer identifies them by name (`docs/hashing.md` section 5.2). The `types` of
   every block follow its `all` list.
3. **Nested blocks** are hashed with the non-nested rules over the original types and
   constructors; their auxiliary recursors get indices after the block's types (`docs/hashing.md`
   section 8, Appendix A, row 52). Nested types reach far: `Lean.Syntax` (in `Init`) is nested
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
  type id, optional value id, name digest and component opening, axiom-set id, and role (`imported` or `admitted` with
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
eight canonical BabyBear `u32` limbs. The circuit bounds identifiers, ranks and naturals as in section 11.7,
and intake checks wire values as in section 11.14.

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
ordered import and export cores, the import chain, and the export root. The caller
authenticates imports; opaque and block-member address provenance stays conditional on the
import core. The paper context-extension argument is in the rule catalogue, section 4; section 7
there documents the open sort and pi injectivity obligations behind unique typing and subject
reduction, and the unfinished lean4lean environment model for valid inductive imports.

### 11.3 Declaration-local rule recording

The recorder records catalogue rule instances for base-calculus operations. The ordinary port
remains the acceptance oracle for checked inference, equality, and reduction; a deliberately
naive reconstruction pass (section 11.13 gives its cost) expands successful operations into
catalogue-sized derivations. All hooks return the port's result. Admission first runs the pure
port, then reconstructs the admission and its premises in a separate oracle checker with
independent caches, so a hook-only reconstruction failure cannot reject an otherwise
representable admission and oracle sub-decisions cannot modify the deciding port's caches.

**Comparison order.** Emission follows the kernel's order of comparison (decision 102), with the
exceptions of decision 103: literal universe congruence is checked early, closed Bool
reflection is tried in either orientation (and again on re-entry), an explicit string literal
against `String.ofList` uses its catalogue rule before delta, and quotient eliminators use their
saturated prefix and carry surplus arguments through `red-app`. Each successful step uses the
existing catalogue and each speculative branch rolls back on failure. The audit of the
comparison order is in `docs/reports/reviews/g7-dispositions.md`.

**Universe scopes.** Facts are declaration-local because their expressions mention universe
parameters by index, and indices mean different things in different declarations. Rules that
instantiate a constant's universes (`linst-*`, `linstl-*`, linsta-snoc, check-const/infer-const,
red-delta) take their source fields in the constant's scope and their outputs and universe
arguments in the caller's scope. This keeps equal raw handles from conflating parameter indices
of different declarations.

**Search bound.** Attempt/rollback backtracking is unbounded: the row budget counts live rows,
so it bounds neither search time nor total work.

### 11.4 Typed free-variable mapping

The recorder maps each recorded kernel free variable to the declaration-local representation
of `fvar(d, A)`. Every recorded lambda/pi opening computes `d` as exactly `fvb(e)` for its
subject; the binding-equality and eta rules use the maximum of both subjects' bounds. This is the
honest generator's choice within the catalogue's `d >= fvb(...)` condition, not a stronger
circuit rule, so unused nested binders may have equal levels. Under decision 94 identical
carried types at that level denote the same variable.

Creation and registration require `lbr(A) = 0`, all variables reached from `A` already mapped,
`fvb(A) <= d`, and representable `d + 1`. Types need not be rechecked here: the typing rule's
premises or conditional interpretation establish that they are types, and the checkers validate
the completed witness.

### 11.5 Judgment and admission ranks

Ranks order the derivation: every ranked premise of a rule instance is a fact at a strictly
smaller rank, which the checkers enforce, so the facts a certificate uses are well founded. The
honest recorder assigns every judgment (including the auxiliary `LvlEqA`) rank
`1 + max(actual ranked premise ranks)`, taking the maximum of an empty list as zero. Structural
facts have no rank. Optional premises omitted by equal identifiers contribute no rank; imported
constant facts contribute rank zero.

Admission also has an ordering requirement. Two independent axioms with `Check(sort 0, sort 1)`
at rank 1 would both get rank 2 from premise depth alone. The recorder instead assigns
`q = 1 + max(previous admission rank, actual admission premise ranks)`, with initial previous
rank zero. The previous admission rank is an ordering bound, not a fabricated rule premise or
a new bus fact. Every judgment premise is still strictly below `q`, and admission ranks increase
strictly in batch order. This refines the naive generation policy without changing the catalogue's
soundness conditions or imposing an exact-rank requirement on the verifier.

Each admission publishes its constant facts at `q`; only definitions expose `ConstValue`.
Unadmitted environment constants are conditional imports at rank zero; the materializer binds
one consistent interface per imported slot, and the checkers check that binding. No API can
assign arbitrary constant ranks. Self-references, forward references and duplicate admissions
are rejected.

### 11.6 Fragment observations and materialization

The port's counts of excluded operations (projections, literals, accelerated Nat operations,
quotients, theorem unfolding, structure eta, unit-like equality, inductive admission) are
diagnostics only: they describe execution of the selected attempt, and an excluded node can
survive without executing a counted operation, for example when an unfolded body containing a
literal is closed by pointer equality. Materialization must therefore validate every reachable
node kind, including unfolded imported bodies. Per-declaration labels do not propagate through
dependencies; materialization must require an admission provider for every batch-local constant
fact, or move the dependency to the import boundary and bind its interface there.

Materialization recomputes attributes, axiom unions and boundary hashes, and checks every
materialized slot against the original interface. Unselected dependencies become explicit
conditional imports when their interfaces are representable. Only definitions may bind an imported value, and values are opened when a
recorded delta step uses them.

### 11.7 Kernel circuit stores and boundary

Hot-path rules have one AIR each and cold-path rules are members of selector-group AIRs
(section 8.13), all with static interactions; the three digest assertions look up facts from
additional per-constructor digest AIRs. Counts and multiplicities follow section 8.2 and ranks
section 8.3. Optional judgment premises use a constrained comparison of the actual identifiers.

Identifiers, ranks, naturals and the numeric expression attributes `lbr`,
`fvb` and `lpb` are 28-bit. The gated split reconstructs
lo + 2^16 hi and looks up each limb under the same gate on its own bus.
Range16 supplies the low limb. Range12 must supply exactly 0 through 4095.
Its first value is zero, each transition adds one, and its last value is 4095.
The trace-height bound keeps the counter from wrapping. In an order comparison of two
28-bit values, a negative difference wraps outside the allowed range. Expression,
level, and array store edges decrease within their own identifier spaces. The expression store has four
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

The required import AIR absorbs every active row into the import chain (`docs/hashing.md`
section 7). The opening
for each import binds the slot and core to a row in that chain. It exposes a rank-zero
constant fact only when the matching type or definition body is bound by digest. Axiom,
theorem, and definition import addresses are recomputed from their openings. Opaque and
block-member addresses are commitments of the imported core. The required export AIR reads
the canonical tree over the prover-selected sequence of cores computed during admission.
Section 8.11 describes the ordering guarantee. The AIR count is discussed in sections 8.12
and 8.13.

### 11.8 Constructor-free and direct-constructor admission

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
pinned Lean kernel's recursor construction in
[`inductive.cpp`](https://github.com/leanprover/lean4/blob/611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9/src/kernel/inductive.cpp).
The corresponding lean4lean well-formedness model remains unfinished.

### 11.9 Nested inductive admission

K admits a nested block through the rules `np-…` of `docs/rules.md` section 9.5, a port that
follows the nested arm of the Lean admission rules
(`fv/Spec/Rules/Families/NestedPublicRelaxedCertificate.lean`) case by case: one circuit rule per
Lean derivation rule and per case of each con-leche function its premises use, except for the
departures listed in `docs/rules.md` section 9.5, 865 rules in 18 families
(`docs/nested-public/contract.md` gives every bus and rule). The certificate states the block's public data, a witness (the
walked constructor data and the generated recursor types and right-hand sides) and positive
derivations of every premise; no premise is a verdict of a checker run. The recorder
builds it, accepts it only when `vlean-conleche`'s `check_relaxed` does, and emits its rows;
`vlean-refcheck` replays every rule. The private pipeline that admitted nested blocks before
(discovery, expansion, a private mutual family, restoration, a specification fold and a public
seal) is removed, together with its 15 AIRs; the port restores its specification fold,
publication rows and the `block-spec-prefix` AIR, keyed by the certificate. Only the family seal
provides the completion `BlockDone(block, first, q)`, which the certificate neither provides nor
reads, no rule consumes the `PrivateFamilyUse` message of a private family seal, and the family
rows refuse a constructor field with a block
occurrence inside a container argument (`docs/rules.md` section 9.3), so the certificate is the
only way a nested block is admitted.

The port is checked against the Lean rule by inspection: it was inspected family by family (the
review reports are not part of the repository), and `fv/verify.py` pins the family sources so
that an edit forces a new inspection. Only `vlean-conleche`, a Rust mirror of the con-leche
functions, is compared with the real con-leche and with the Lean definitions of the nested rule
(`crates/vlean-conleche/tests/lean/Corpus.lean`, `Nested.lean`). Twelve of the eighteen family
test suites (`crates/vlean-circuit/tests/kernel/tests/nested_public/np_*.rs`) compare the circuit
rules with that mirror; the `view`, `infer`, `compare`, `select`, `apart` and `seal` suites have
hand-built accepted and rejected rows, and those families meet the mirror's checker only through
the blocks the recorder emits. No circuit rule is compared with Lean. All 48 nested blocks of
the eight test inputs, including `OptRose`, are recorded, replay with nothing assumed and pass
the constraint debugger. `Lean.Syntax` passes too. Kernel tests prove and verify `ApLevels`,
`OptRose` and `Lean.Syntax`. The external run covers the 46 distinct safe nested blocks of Lean 4.36.0's
`Init`, `Std` and `Lean` and Mathlib `v4.36.0`. All 46 are accepted by con-leche, recorded
and replayed, and pass the constraint debugger, including `Lean.Meta.Grind.Arith.Cutsat.EqCnstr`.
The ignored test
`tests::nested::export_nested_blocks_full_path` reproduces the run. See `fv/README.md`
for debugger coverage and proving limits.

The recorded repository blocks reach 666 of the 865 rules. Nothing links the Lean rule text to
the circuit rows mechanically. The circuit is stricter than the rule in five places (at most 99
auxiliary recursors, naturals in the certificate's facts and packed codes below 2^28,
level-comparison offsets below 2^20, positive equality by store id, which needs interned terms,
recursor types and rule right-hand sides inside the block's axiom set); its per-rule requirement
that a level list cover the instantiated declaration's universe parameters is implied by the
Lean rule's other premises and refuses no certificate the rule accepts. For an `optParam` or `autoParam`
field the comparison rule accepts a rigid type or a monomorphic type alias whose stored
body is rigid. It does not follow arbitrary chains of aliases (`docs/rules.md` section 9.5).

One shape is still admitted as an ordinary family although Lean's kernel treats it as nested.
Lean's `elim_nested_inductive` finds container applications syntactically, so for
`def Ignores (_ : Type) := Nat` and `inductive E | mk : Ignores (VecLike E 0) → E` it builds an
auxiliary type, exports `numNested = 1`, and gives `E.rec` a second motive. K accepts the field
through `family-hyps-erased` (the field mentions the block, but its type reduces to `Nat`), so a
certificate can admit `E` as an ordinary family whose recursor has one motive and differs from
Lean's. The Lean rules have the same erased case (`RecursiveFields.erased`), so the admission is
inside them. The honest recorder sends `E` to the nested certificate because its export is
nested. This reading is from the source (`rule/family.rs`, `family-hyps-erased`); no test pins
it.

### 11.10 Adversarial certificates for inductive admission

Every other test certificate comes from the honest tracer, which emits a certificate only for a
declaration its port already accepted, or is a single-field mutation of one. A check that the
port performs but the trusted checkers lack would never be noticed. These tests build
certificates for inductive declarations **the kernel rejects** and check that the reference
checker and the circuit reject them too.

**Lenient switches.** Each switch names one of the port's acceptance checks for inductive
admission; with it on, the port carries on as if that check had passed and the recorder attempts
the certificate as usual. Further `Forge*` switches make the recorder write the rows a malicious
prover would write where it would otherwise refuse. The switches exist only with the test-only
cargo feature `lenient-admission`, which only the trusted checkers' dev-dependencies enable; no
binary or library entry point enters a lenient scope, and a test compares certificates emitted
outside and inside an empty lenient scope. The default behaviour is therefore unchanged.

**Classes.** For every case the ordinary port must reject the declaration with the intended
check. Then: *P*, even the lenient port cannot carry on; *N*, the recorder cannot write the rule
rows, because a row needs the violated property (weak evidence, so every N case has a forgery
where one could be built); *C*, a certificate is produced and both checkers must reject it;
*H*, a certificate is produced and accepted, but it certifies the kernel's member, because the
checker recomputes the recursor's info from its construction; *A*, a positive control. **No
certificate of class C and no forgery is accepted by either checker.**

Not built: forgeries for nested parameters with a loose bound variable, for a container applied
to too few parameters, for a constructor whose result is another type or too short, and for a
definition admitted inside a block's admission interval and used in a constructor field. The
duplicate-name forgery is weak: the name is hashed into the block address, so renaming a slot
changes every member address. These tests do not prove that the trusted checks are complete:
other bad declarations, other forgeries, and kernel checks not listed are untested.

### 11.11 Coverage harness

`vlean plan` and `vlean prove` use the coverage library to record and replay admission units. A live-row cap bounds recording and can precede a smaller successful derivation.

**Mathlib coverage.** The Mathlib native survey predates the name-admission restrictions in section 8.10 and the export erasure checks in hashing section 4.
It accepted all 739,452 declarations with opaque theorems and zero theorem unfolds (`docs/reports/coverage-mathlib-native.json`). On
Mathlib shard 0/50 at default caps the recorder replayed 12,765 of 14,783 declarations and the
other 2,018 hit resource limits, with no uncovered step and no replay rejection
(`docs/reports/quotient-string-run.json`). Init coverage is in section 10.19.

### 11.12 Literal Nat reductions

Lean v4.36.0 accelerates one unary and fourteen binary natural operations; the catalogue covers
all fifteen (`docs/rules.md` section 7.1, which also states why each result is unique).
`Nat.log2` reduces by its definition, including at zero. The default numeral limit is 128 MiB.
The pinned runtime charges a minimum of one 64-bit machine word and rounds large values up to
whole GMP limbs: in the pinned x86-64 release (commit 611c117b), `lean_nat_size_in_bytes` returns
8 on the scalar branch, and otherwise `lean::mpz::size_in_bytes()` takes the absolute signed GMP
limb count shifted left by three. Literal typing and accelerated results and guards use this size
measure in the places specified in rules sections 6.1 and 7.1.

Three certificate conditions are stricter than kernel evaluation. The general `red-nat-pow` rule
charges the word budget even for base zero or one; the separate `red-nat-pow-base` rule covers
these bases. The general `red-nat-shift-left` rule also charges its shift budget for a zero value;
`red-nat-shift-left-zero` covers zero at every shift count. For forward successor, `red-nat-succ-lit` requires a zero-endpoint carry chain of
exactly `max(len(pred), 1, len(result))` steps and reads the pinned zero constructor’s type, where the kernel computes the successor directly.

**Argued.** Each operand reduces, by lower-rank `Red` premises, to a term that its literal also
reduces to: the literal itself, `Nat.zero` or the successor of the preceding literal. This is
the kernel's `whnf` of the operand followed by its literal-or-`Nat.zero` test. Congruence of
definitional equality permits substitution of each literal in the primitive application, so the
arithmetic relation on those literals gives a definitionally equal result for the original
application. Rule rows for products grow as O(mn+1) for m by n
digits; open question 6 remains open for large products
(`docs/reports/nat-accelerations.json`).

### 11.13 Recorder cost

A diagnostic sample of capped Init and Mathlib units (`docs/reports/recorder-cost.json`) found
that before reuse most rule rows were exact repeats of rows already in the certificate (mostly
reductions, typing and spine rows), and most emission time went to repeated free-variable-bound
and universe-scope traversals. Section 8.2 permits one provider for any number of identical
ranked lookups, provided reuse returns the provider's actual rank. The recorder therefore keeps
an operation cache for one kernel reconstruction hook, keyed by the ordered universe scope, arena
handles and operation mode, whose entries are removed on rollback; the reduction shortcut
requires a positive rank and a completed operation without a pending refusal. Section 10.16
describes the separate certificate-wide index of completed conclusions. No negative cache was
added: the port's equal-head failure cache was almost never hit. On the paired sample these
changes cut rule rows by 68.6% and instrumented emission time by 78.8%.

Two measurements bear on rule design. A transitivity rule would save little: few distinct
equality pairs had an earlier two-edge path through an intermediate expression when first
emitted (1.34% in the final sample, before charging for midpoint typing or symmetry), so
decision 16 stays in effect. About 23% of distinct rows in that sample were closed-subterm
`inst-skip` providers. The compact rules in section 3.4 of `docs/rules.md` allow one
such child per application or binder domain. The substitution array is checked
at leaves. Parent and result constructor openings fix their child ids, with
strict descent enforced by the expression store, so the closedness check is
inherited along a finite path with a common array id. The term admission proof
handles these cases directly in `Inst` (`fv/Spec/Rules/Substitution.lean`).
The opt-in `recorder-metrics` feature reproduces
these profiles (`docs/reports/recorder-profile.md`).

### 11.14 Quotients, strings and intake widths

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
with the same address and empty universe list is accepted. Measurements are in
`docs/reports/quotient-string-preflight.json` and `docs/reports/quotient-string-run.json`.

## 12. Security checklist

Check every AIR and rule against derivability in the reference theory, subject to the
intended divergences in section 5.5.

1. **Field multiplicities.** Lookup counts are boolean and weighted, so keygen's per-bus height
   constraint bounds lookups below p. Provider multiplicities are free but forced to zero on
   invalid rows (section 8.2). For link's private permutation buses both counts are boolean
   with weight one. This bounds provisions as well as demands (section 10.6).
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
    of the structured openings used by each circuit. Section 10.5 specifies the tagged, counted import fold and paths with free sibling digests.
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
    AIRs.
16. **Adversarial coverage.** A new admission check in the port gets a case in section 11.10: a
    declaration that only this check rejects, the lenient switch that skips it, and the reason
    each trusted checker gives for rejecting the resulting or forged certificate.
    For quotients, verify the pinned Eq block, the member template, and both
    axiom sets on admission. Import openings bind the same package and type.
    Each reduction must certify the constructor, the major position, the exact
    three constructor arguments, parameter conversion and the ordered tail.
17. **Link and join for section 7** (section 10.5). Apply items 1–6, 10, 11 and 14; items 7–9,
    12 and 13 concern the kernel rules and descend through the pinned K key. Every
    opening and every fold uses the node tag, and every leaf the leaf tag. A double path
    feeds the same siblings and directions to both folds. Every export has its outer `CORE`
    opening and the export leaves follow K's tree in order. Every import has exactly one
    opening to the before root, for the core that enters the import fold. Every root used
    by a join mode is received from a verified child, and the mode fixes the number of
    children. Every Rearrange item is the empty constant or has exactly one opening to the
    child's after root. Path lengths are range-checked. For each child check both child
    indices, the 66 key and depth limbs, its actual cache, and the initialized and unset pairs.
    **Recursive-key fixed point.** Generate J0 over trusted L, J over J0 and a rebuilt J over J
    using the same recursive circuit and parameters. Compare J0 and J frames and the complete
    rebuilt VK to J, including the pre-hash. Fail key generation on any mismatch or repeated
    layer pre-hash. J's sub-circuit uses the J0 frame even when verifying a J child with the
    committed J DAG. The depth is the saturating value of section 10.5, not a counter: check
    that it is 0 under J0, 1 over J0 children and 2 over J children, include a mixed-depth J
    pair in both orders and the terminal native depth, and check that a long chain of joins is
    accepted. The fill form of a link is not a soundness check (section 7.3). Negative tests:
    an import that is not under the before root; different siblings in the two folds; a
    Rearrange item with no opening; an item flagged empty that is not the empty constant;
    an export leaf that K did not export; a two-child Replace whose middle roots differ; a
    two-child mode with one verified proof; two mutually dependent batches, and a batch
    that imports its own export, that try to close from the empty root.

**Judgment boundaries.** The slot and judgment occurrence buses use the fixed and variable multiplicities
of section 8.14.4. The two public AIRs retain their required positions.
Check the complete opening at both ends,
including variable identity, support, universe offsets and authenticated slots.
Audit all rank-zero providers and positive-rank export lookups. Compare each consuming rule with a local provider and the identical imported conclusion. Verify the junction of equal openings uses the same catalog and preserves both sides’ slot witnesses. Exercise both
branches of the occurrence fold and export tree, sealed block isolation, full
proof-term axiom accounting, and declaration-only publication. Each of the
following must be rejected: a removed judgment occurrence or before-root path,
or an occurrence opened against the after root; two pieces that each assume the
other's result from E; an export of an absent fact, or with its kind, operands
or LvlLeq offsets swapped; a rank-zero provider re-exported as a locally derived
fact; a mutated carried type, including one reached through another local; two
different levels for occurrences of one exported variable; an open term at each
closed digest use (declaration import type and value binding, export binding,
BlockHash and a REC_RULE right-hand side); for a single-constructor Prop family with a
non-Prop field visible as an index, that index changed to a duplicate id for
the field (the exact-id Inst output or the minor's ClosePi obligation must
fail); a judgment opening substituted for a declaration core and conversely,
including in a mixed export tree; a private or provisional block type, also
through a projection owner or carried type; a block admission importing a
judgment about its own type; an unauthenticated constant slot; a missing proof
value; a false empty axiom bound on a theorem whose proof mentions an axiom; a
changed occurrence count, a loose bound index or a nonzero expression-fact
offset; a level or carried type in an EXPR_FVAR header or payload that
disagrees with its store row; a leftover or mislabeled judgment in the
published layout; and an assumed judgment in a recomputed base. These test the
checked preimages and domain separation under the binding assumption; no hash
collision need be found.

For strict publication, verify the checks of section 8.14 ("Publication"): the
entire leaf layout against the consumer's declaration export, both computation
roots against the authenticated proof and file header, and the initial E basis. Audit the
conditional verifier separately with a closed prior proof and an explicitly
interpreted declaration-only assumption tree.

## 13. Open questions and risks

1. **Cost of boundary hashing.** Every batch re-hashes the types of the constants it imports. If
   this dominates, options are larger batches or the serialised-stream hash of 6.2.
2. **Rows per batch and number of batches for Mathlib.** Unknown, as are Mathlib's fraction of
   oversized units and its peak recorder RAM.
3. **Recursion cost.** Measured on the CPU engine (section 10.3, item 7). Open: the cost on the
   GPU engine and with arity above two (join-for-link is at the internal preset's height limit
   with two children).
4. **Equality caching.** The kernel's union-find cache concludes equalities by transitivity. If
   the absence of a transitivity rule makes certificates much larger, a restricted rule needs
   design. Resource-capped cases do not establish whether transitivity would reduce their size.
5. **Identifier order versus a depth attribute** for acyclicity of the expression store. The
   current scheme (section 8.4) orders identifiers. A depth attribute would allow identifiers that
   are plain row indices and compare a smaller value, at the price of a cap on term depth.
6. **Very large Nat literals.** Lean allows numerals up to 128 MB. Schoolbook multiplication is
   quadratic in rows. A size cap or a better certificate may be needed. Relatedly, the reference
   checker's String replay (`vlean-refcheck/src/ranked/string.rs`) finds each scalar with
   `chars().nth(i)`, quadratic in the literal length; the longest literal of the pinned Init
   export has 230 scalars.
7. **Canonicity of derived data.** Section 8.9 requires soundness for any prover but canonicity
    only for an honest one. Whether stricter determinism is worth negative facts is undecided.
8. **Kernel keys and Lean toolchains.** Deferred by the user (decision 82): every entry of a
    tree is assumed to be checked by the same kernel key.
    - The proof system has no notion of toolchain. The kernel key is fixed by the rule
      catalogue, the hashing specification and the primitive addresses pinned in K's
      constraints (section 8.10, decision 22). Two toolchains with the same kernel rules and
      unchanged primitive declarations give the same kernel key. Declarations of `Init` that
      changed have new addresses; the others are the same entries.
    - Entries of several toolchains coexist without any tag, because validity of a core depends
      only on the core (section 7.4). Binding the toolchain into the leaf would make identical
      declarations different entries and prevent sharing.
    - The kernel key can differ because a pinned primitive changed (same AIR list, different
      constants) or because the rules changed (a different AIR list). If every accepted key is a
      sound checker for the reference theory of section 5.5, their entries may share a tree;
      links must then accept kernel proofs under more than one key, and the final proof must
      show which kernel keys were used.
    - Candidates. (A) One kernel key per tree, as now. (B) A set of used kernel keys in the
      public values, combined at each join; the verifier checks every member against the keys
      it trusts. A kernel with a different AIR list also needs its own link key, so
      join-over-links would have to accept several link keys. (C) A set of kernel keys per
      entry, propagated like axiom sets, needed only if a verifier must distrust one kernel
      version for some theorems of a tree and not others. (B) was recommended, to be designed
      when a second kernel key first exists, with no change to the leaf.
10. **Adversarial coverage of inductive admission.** The forgeries that section 11.10 lists as
    not built remain open. K and the reference checker reject certificates whose interface
    commitment claims different counts or a different K flag from the derived recursor.
11. **Binding of structured Poseidon2 openings.** vlean uses feed-forward
    compression and absorbs every header from a common fixed state. This
    removes the dependence of the generic margin on how many metadata fields
    fit in a header. Equal digests for distinct encodings require a compression
    collision or a history that returns to the fixed state. The generic work
    scales in the ideal-permutation model are about 2^123.6 for two free
    openings and 2^247.3/T to hit any of T fixed target states, including
    intermediate states across the authenticated objects. Both exceed the 100
    bits of estimated soundness the proof presets target, for any T below
    2^147. They are ideal-model figures; the round numbers of the permutation
    were chosen for 128-bit security, and binding remains the assumption of
    section 7.4. A recursor import can keep its type opaque when the kernel
    only consumes its metadata and rules.
12. **Open points of the accumulator of section 7.**
    - The drafting choices of row 73 and of the circuit-layout, test, planning and publication
      choices that the user has not accepted; the user wants to revisit them (decision 85).
    - Whether one join may combine Rearrange and Replace.
13. **Knowledge soundness of unbounded recursive composition.** Justify layer 1 of section
    5.3 for the pinned STARK and recursion verifier, including efficient extraction of the
    whole proof tree and witnesses and the accumulated knowledge error. Reusing the same
    proof at both child positions can double the fully expanded tree in one join. The
    bound must cover extraction with shared references as in sections 5.3 and 7.4. A per-proof
    soundness estimate alone does not establish this assumption for decision 74.
15. **Binder and beta witness granularity.** The native kernel can instantiate a
    whole telescope together. The current catalogue checks a substitution and
    a typing or reduction at each binder; for unit 22756, 119,677 of 204,256
    rows are inst-app alone. A proposal for multi-binder instantiation or
    multi-argument beta should quantify the gain on long telescopes, specify
    the simultaneous substitution judgment and justify its relation to the
    existing rules before requesting a key change.
16. **Recorder comparison-order exceptions.** Should the recorder reproduce
    native ordering even when a shorter checked witness or the one-sided
    reduction rule changes its route? Decision 103 lists the current
    exceptions (section 11.3); they preserve the catalogue, acceptance and
    keys. Owner confirmation of the long-term preference remains open.
17. **Product-step maxima.** The first comparison can receive a digit count plus
    one equal to 2^28, and its result feeds the second. The equivalence in §8.4
    also holds at this boundary. Does saving four columns and three interactions per call
    justify a key change on this cold rule?
18. **Further rule fusion.** Fusing `red-app`
    with the first premise of `red-trans` saves under 1%. Folding a fresh
    expression's store row into the creating `inst` row saves up to about 7%
    of interactions and requires a new store-ID discipline to preserve uniqueness.
19. **K memory prediction.** The policy in section 10.15 separates the
    deterministic padded-cell cutoff from runtime admission. Unit 3949 fits in
    10 GiB at 88.1 million cells, above the plan's 80.0 million cutoff. How much
    of the variation in actual peak memory follows the prover's stack shape and
    table mix, and can those explain the jumps between similarly sized batches?

## Appendix A. Decision log

Row numbers are stable; removed rows (superseded, process, or evident from the code) leave
gaps. Rows marked "User" are the owner's decisions: do not reopen them without asking. The
others are drafting choices and can be revisited without that care.

| # | Decision | Chosen, and why | By |
|---|---|---|---|
| 1 | Zero knowledge | Not needed; succinctness only | User |
| 2 | Identity of constants | Address binding the Lean name and the whole definition DAG (names of every mentioned constant included); no uniqueness of names across a tree | User |
| 3 | Composition | Relocatable kernel proofs, linked afterwards; final environment fixed up front for parallel proving | User |
| 4 | Cold path | Pure custom AIRs, including inductive admission; OpenVM only for the proof system and recursion | User |
| 6 | Theorem address | Statement only; theorems opaque. The native survey accepted 739,452 declarations of pinned Mathlib with theorems opaque (section 11.11) | User |
| 7 | Binders | Typed, levelled free variables; no contexts, no shifting | User |
| 8 | Fact buses | Several rule AIRs provide on one judgment bus, with the argument of 8.2 | User |
| 9 | Expression hash | Merkle-DAG digest per node | User |
| 10 | Axioms | Per-declaration axiom sets with canonical sorted lists, shortcut when sets coincide, optional AIRs | User |
| 11 | Rule authoring | Declarative rule DSL | User |
| 12 | Final verifier | Native first | User |
| 15 | In-batch order | Admission ranks, as a sequential kernel | User |
| 16 | Judgment set | Check, Infer, Red, DefEq, LvlLeq; positive facts only; no general transitivity | User |
| 17 | `let` | Substitution of the value | User |
| 18 | Tracer | A Rust port of Lean's official C++ kernel (v4.36.0, [source and port notes](crates/vlean-trace/PORT.md)) that records the successful derivation as a certificate, with a reference checker | User |
| 20 | Inductive blocks | Block address in block-relative mode with self-reference nodes; recursors derived and certified, not hashed into the block | Draft |
| 21 | Import opening | Lazy: an expression is bound to its digest only if the batch uses it | Draft |
| 22 | Primitives | Addresses pinned as constants in K's constraints; no primitives table and no `prims` public value. K's verifying key is therefore tied to one Lean toolchain | User |
| 25 | Soundness reference | lean4lean's theory as the target; the C++ kernel as behavioural reference | Draft |
| 26 | Axiom set semantics | An upper bound; a superset is valid | Draft |
| 28 | Aggregation layers | Four circuits (K, link, join-for-link, recursive join) sharing one aggregation AIR list; leaf preset for link, internal preset for joins; a vlean variant of `VerifierPvsAir` that accepts children of different recursion depths, because the stock one would cost one recursion node per level of depth difference when building on a proven library | User (depth-tolerant variant); rest draft |
| 29 | Tree hashing | vlean's own Merkle path AIR on the recursion circuit's Poseidon2 bus instead of OpenVM's sub-AIRs | Draft |
| 32 | Literals in addresses | Nat as base-2^24 digits; String as Unicode scalar values | User |
| 33 | Block-member infos | Only fields the kernel reads when checking dependents; Lean's informational fields (`isReflexive`, `numNested`, `cidx`, `all`) are not hashed | User |
| 35 | Level order certificates | The kernel's comparison: normal forms (`normalize`) checked by order, membership and domination rows, and `is_geq` one rule per branch; parameters ordered by position (`docs/rules.md` section 5) | Draft |
| 36 | Arrays | Snoc cells in a store (prefix sharing); entry lookup by a memoised walk from the end | User |
| 38 | Nested inductive types | Supported, with the encoding of row 52. They cannot be dropped: `Lean.Syntax` is nested and `autoParam` mentions it, so 10% of `Init` and 46% of `Lean` would lose their addresses | User |
| 48 | Admission intervals | Reserve a disjoint rank interval for each inductive block. Its ordered type array (the constructor array of a direct block) identifies the interval. Provisional type facts require completion by the same block, and other admissions use point intervals (section 8.9) | Draft |
| 49 | Kernel AIR count | Selector groups for cold-path rules: row-local rule AIRs used only for inductive admission become members of a group AIR behind boolean selectors, sharing a column pool, with every member constraint and count scoped by its selector and no shared interaction slots; hot rules stay one AIR per rule (section 8.13). With one AIR per rule K had 313 AIRs, above the recursion verifier's limit of 256 | User |
| 50 | Rust toolchain | Pin the exact stable release 1.100.0 in `rust-toolchain.toml` and the workspace `rust-version`; the dependency pins declare older minimum versions and build unchanged (Appendix D) | User |
| 51 | Universe instantiation | One local rule per `mk_max`/`mk_imax` branch, with evidence that no earlier branch applies, so the result is the kernel's (`docs/rules.md` section 3.10) | Draft |
| 52 | Nested block encoding | The structural root includes the original types and constructors. The public interface root includes each published member, including the auxiliary recursors indexed after the original recursors (`docs/hashing.md` sections 5.2 and 8). Universe spellings in a specialized container are the kernel's (`docs/rules.md` section 3.10). | Implemented |
| 53 | Certificate version | Certificates carry no version; a certificate must be replayed with the catalogue it was emitted for. A research prototype needs no format compatibility | User |
| 54 | Duplicate derivations | A fact on a bus is correct by induction over its providers, whatever derivation provides it and however many rows provide it. Soundness requires only that no rule row can be forged, not that a derivation be unique, so the circuit does not reject duplicate rows or duplicate admission chains. The efficiency requirement is the converse: a judgment is derived once and reused by any number of consumers through the free provider multiplicity (section 8.2) | User |
| 55 | Target of the Init and Mathlib run | `Init`: a real CPU proof of every batch, aggregated to one root. Mathlib: every declaration emits a certificate that the reference checker replays, with the AIR debugger and real proofs on a sample and on the largest declarations | User |
| 57 | Batch granularity | Batches are cut by row and memory budget, not one per module: one `Init` declaration alone reaches 261,853 rule rows and 13.3 GiB | Draft |
| 62 | Accelerated Nat selector groups | Extend decision 49 to the accelerated Nat reductions and their digit helpers, with `nat-add-nil` and `nat-add-snoc` in their own group: these rows were 0.367% of the rows of 29 Init certificates and 0.0089% of eight Mathlib certificates (`docs/reports/recorder-cost.json`) | Draft, pending user confirmation |
| 66 | Accumulator statement | Sequential chain. A batch proof takes the accumulator root from A to B, the next from B to C, and a join composes A → B and B → C into A → C (generalised by row 72) | User |
| 69 | Initial root | A proof exposes an initial and a final root, and arbitrary initial roots are supported | User |
| 71 | One plain tree | One kind of tagged binary tree of free shape holds the proved entries; a library is a subtree. An address-keyed map is not needed for soundness, and with a plain tree a new version of a library contains the old one as a subtree | User |
| 72 | Composition by subtree replacement | From A → B and C → D with A the root of a subtree of D, derive C → F with B in place of A; replacing the whole tree is the special case. A rearrangement rule rebuilds a tree from digests that open to the old one, for deduplication and rebalancing; pruning is allowed because checking for it would cost extra logic. Goal: core Lean infrastructure in which proofs made by others are appended without coordinating placement | User |
| 73 | Details of section 7 and section 10.5 | The leaf keeps the `LEAF` tag with a zero packed field. Openings and replacement paths have 0 to 256 levels. A link hangs a batch's canonical export tree at one anchor, in an append form node(d, X) or a fill form X; the fill form is not gated on an empty anchor, because filling over a subtree is pruning. A library's subtree is the canonical tree over its batch export trees. A join has one mode: Replace with one or two children (left the tree being edited, right the replacement), or Rearrange on the after root of one child, with the empty constant allowed as an item. The two join tables take the reserved positions 42 and 44 | Draft (see row 85) |
| 74 | No recursion depth counter | Composition is unbounded proof-carrying data: no proof is rejected for the number of joins below it. The depth public value inherited from OpenVM saturates at 2 instead of counting (encoding in section 10.5) | User |
| 75 | Accumulator node in sponge form | P(P(H(83), left), right). The earlier compress(H(83), compress(l, r)) does not bind two freely chosen children: since the permutation is invertible, any honest inner digest has other preimages (l′, r′), which Rearrange would accept as children | User |
| 77 | Computational accumulator claim | Interpret P → Q by reduction of exhibited invalid triples and typed openings (sections 5.2 and 7.2). Assume efficient recursive knowledge extraction at arbitrary composition depth and structured binding of declaration encodings as well as accumulator and K-boundary binding. Judge the triples in a common declaration environment: the verifier supplies the theorem statement, K's admission supplies its proof, and the proof's dependencies count against its axiom bound. A conditional verifier authenticates its complete assumption tree (section 7.6) | User |
| 82 | Kernel key sets deferred | One kernel verifying key per proof tree: every entry is assumed to be checked by the same kernel. Sets of kernel keys (question 8) are left to the future | User |
| 83 | Sponge form for every hash | Every object hash of `docs/hashing.md` and K's boundary (the import fold, the export tree and the core) use sponge form: the header is the initial carried half and each payload item is absorbed in turn, as the accumulator node does (row 75) | User |
| 84 | `Init` root in strict mode | The final accumulator of an `Init` run contains only proven declarations: no premises, before root `E` | User |
| 85 | Status of rows 73, 76 and 78 to 81 | The 256-level cap of circuit paths and the absence of a convention for the before root of a library with several dependencies are accepted. The other drafting choices of these rows (rows 76 and 78 to 81, on circuit layouts, test execution, planning and publication, which are removed from this log because the code shows them) are acceptable for now and stay unresolved: the user wants to revisit them | User |
| 87 | Inline recursor metadata | Retain the seven inline INFO_REC fields and their cost, accepting the local-opening estimate of question 11 under the scoped assumption of section 7.4(c) | User |
| 88 | Greedy admission batches | Allocate batches greedily over the dependency DAG: a declaration goes into a batch once everything it depends on is in batches, with no fixed order; several inductive declarations may share a batch | User |
| 90 | Reuse derived conclusions throughout a certificate | Every rule application is deduplicated: a rule row provides its conclusion to any number of consumers | User |
| 92 | Judgment entries | A derivation too large for one batch is split: a batch exports intermediate judgments as accumulator entries that later batches import, and they can be forgotten once the full check is done (section 8.14) | User |
| 93 | Judgment boundary | Retain CORE and the section 7 rules. Use tags 27, 57, 73 and 90, the fixed INFO_FACT info and the empty AXSET axiom set (`docs/hashing.md` sections 3 and 4.1). Authenticate every reached slot at zero on import and below the local positive provider rank on export. Exclude block admissions from judgment batches. Retain full axiom accounting and audit the whole strict after root. Extend §7.4(c) to the four typed headers | Draft, awaiting owner confirmation |
| 94 | Free variables across pieces | Identity is structural: multiple fvar(b, type) mean the same thing | User |
| 95 | Validity of a judgment entry | Derivability in the rule catalog: splitting a derivation across batches must be equivalent to checking the whole term in one batch | User |
| 98 | Structural result support | No explicit support-containment check in K or replay: for valid imports, inclusion follows from catalog derivability | Draft, awaiting owner acknowledgment |
| 101 | Recorder work | The number of rows should be comparable with the number of steps of the Lean kernel | User |
| 102 | Equality emission order | Emission follows the kernel's order of comparison. Recorder only; it does not change what is checked | Draft |
| 103 | Comparison-order exceptions | Retain early literal-universe congruence, the explicit String.ofList endpoint before delta, saturated quotient eliminators carrying surplus arguments through red-app, and closed Bool reflection in either orientation on re-entry (§11.3, question 16) | Draft, pending owner confirmation |
| 104 | Integer ranges | Use a dedicated 12-bit high-limb table with the 16-bit low-limb table (§11.7). Compared with checking the high limb and its scaled value on a single 16-bit table, the split saves one lookup per 28-bit check. | Draft |
| 105 | Expression store slots | With the owner’s approval on request, APP, LAM and PI share child-check interaction slots within the single `expression-2` store AIR (§8.4). Decision 49 applies to selector groups, and these three kinds belong to one store AIR. | Draft |
| 106 | Substitution selector groups | Extend decision 49 to the projection and let rows for instantiation, abstraction and level substitution. Two groups free four AIRs for compact instantiation. The final row census in `docs/reports/recorder-cost.json` counts 9,892 `inst-proj` and 1,346 `inst-let` rows against 831,879 `inst-app` rows. | Draft |

### A.2 Alternatives that were offered and not chosen

| # | Not chosen | Why |
|---|---|---|
| 1 | Hiding proofs behind a final SNARK wrapper; full zero knowledge at every level. | The user does not care about zero knowledge, only succinctness. Theorem leaves still omit the proof term, but for cost, not for hiding. |
| 2 | Leaves keyed by Lean name (needs non-membership proofs, conflicts on merge); a content core plus a separately committed name map. | The user wants the key to bind the whole definition tree, so that two sets can be merged. |
| 4 | A hybrid: custom AIRs for the hot path plus an OpenVM RISC-V guest running a Rust kernel for inductives and unsupported cases. Also a fragment-only prototype. | Rejected by the user: everything is designed from scratch, and OpenVM is used only for the proof system and its recursion circuit. |
| 6 | Theorem address includes the proof term. | Every proof term would be hashed in-circuit, and a verifier would need the proof to recompute an address. |
| 7 | Explicit contexts with pure de Bruijn indices (needs shifting tables and weakening rules); closures with an environment machine (diverges from the reference kernel). | Typed, levelled free variables give context-free, globally memoised judgments. |
| 8 | One wide AIR per judgment; a registry AIR per judgment matched to rule rows over a permutation bus. | Both conform to the documented single-table convention, but cost wide rows or an extra row and two interactions per fact. |
| 9 | A sponge over a canonical serialisation of the term (about five times fewer permutations). | Needs a serialisation spec and a decoder AIR. Kept as a fallback if hashing dominates (open question 1). |
| 10 | An environment-wide axiom digest in the public values; no tracking at all. | The user wants per-declaration axiom sets, with the union logic kept cheap: skip when the two sets are the same, and keep the merge tables in optional AIRs. |
| 11 | Hand-written AIRs for every rule group. | More plumbing and more surface for soundness bugs; the catalog would be documented separately from the code. |
| 12 | Planning the root layer around OpenVM's BN254 config and the Halo2/KZG static verifier from the start. | Deferred. The EVM wrapper stays optional and must not constrain the design now. |
| 14 | An untagged tree node, one permutation per level, as OpenVM's untagged Merkle sub-AIRs compute. | The user preferred explicit domain separation that does not depend on how leaves are encoded (row 75 keeps the NODE tag). |
| 15 | Nat as base-2^16 or base-2^8 digits; String as UTF-8 bytes. | Base 2^24 halves or thirds the permutations for large literals and recombines linearly from byte limbs; code points are what the kernel's string expansion uses (decision 32). |
| 16 | Hashing all of Lean's exported inductive, constructor, and recursor fields. | Every hashed field must be certified; informational fields are not needed (decision 33). |
| 17 | Keeping OpenVM's `VerifierPvsAir` and balancing trees with unary joins. | Building on a proven library would cost one recursion node per level of depth difference (decision 28). |
| 18 | Coverage statements Cov(S, C) over a subject and a context root, with a stratum in every leaf, Join and Weaken, every link proved against the final root. | The order between batches had to be restored by strata; statements with a before and an after root carry it themselves, and weakening is not needed (row 66). |
| 19 | A sparse Merkle tree keyed by address; a tree of such maps, one per library, with a linear merge of library trees. | Uniqueness per address is not needed for soundness, an insertion costs about 2 log n node hashes, a map of a new version does not contain the map of the old one, and the rules never look at layers (row 71, section 7.7). |
| 20 | Forbidding pruning in Rearrange. | It needs openings in both directions and protects nothing a verifier relies on (row 72). |
| 21 | An ordered telescope with an injective correspondence to local identifiers on both sides of each judgment boundary. | Decision 94 makes identity structural. The open-term digest already commits to the full typed support. |

## Appendix B. References

- stark-backend v2.1.0, commit `a6b4761`: https://github.com/openvm-org/stark-backend
  (`docs/interactions.md`, `docs/stark-backend.md`, `crates/stark-sdk/src/config/mod.rs`)
- openvm v2.1.0, commit `df4e8c5`: https://github.com/openvm-org/openvm
  (`crates/recursion`, `crates/continuations`, `docs/vocs/docs/pages/specs/architecture/continuations.mdx`)
- zkPi: https://eprint.iacr.org/2024/267
- lean4lean: https://github.com/digama0/lean4lean
- nanoda_lib: https://github.com/ammkrn/nanoda_lib
- lean4export: https://github.com/leanprover/lean4export
- lean-kernel-arena: https://github.com/leanprover/lean-kernel-arena
- Lean PR #14896 (theorems opaque in the kernel): https://github.com/leanprover/lean4/pull/14896

Pins:

| What | Pin |
|---|---|
| Lean toolchain | `leanprover/lean4:v4.36.0` (githash `611c117`) |
| lean4export | `df81913` (export format 3.1.0), built with its `lean-toolchain` set to `v4.36.0` instead of its own `v4.36.0-rc1` |
| Mathlib | `leanprover-community/mathlib4` master at `7bf7466`, whose toolchain is `v4.36.0`, with the prebuilt cache |
| Rust toolchain | `1.100.0` (`rust-toolchain.toml`, workspace `rust-version`) |

Revisions the facts about other projects in this document were read from (not pins):

| Repository | Revision |
|---|---|
| leanprover/lean4 | `cc15f31` |
| leanprover/lean4export | `df81913` (toolchain v4.36.0-rc1, export format 3.1.0) |
| digama0/lean4lean | `67f63b0` (toolchain v4.33.0-rc2) |
| ammkrn/nanoda_lib | `0da9f98` |
| leanprover/lean-kernel-arena | `ee0dec2` |
| leanprover/lean4checker | `91a7f0e` |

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
| core | the hash of (address, info digest, axiom set digest). Never the Lean library, which is called `Init` here |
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
| structural function | a function on stored terms defined by recursion on the term (section 8.6); its facts need no rank |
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
- From `https://github.com/openvm-org/openvm`, commit `df4e8c5` (pin by commit):
  `openvm-recursion-circuit` (`crates/recursion`),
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

Recursion (`crates/recursion`)

- `VerifierSubCircuit::<MAX_NUM_PROOFS>::new(child_mvk)` and
  `new_with_options(child_mvk, VerifierConfig { continuations_enabled, final_state_bus_enabled,
  has_cached })`. The default config is (false, false, true).
- It supports child keys with at most 256 AIRs, and at construction asserts that every child height
  constraint is implied by its own interaction-count bound (`src/system/mod.rs`).
- The child's public values arrive on `PublicValuesBus` as `(air_idx, pv_idx, value)`, a per-proof
  permutation bus (`src/bus.rs`).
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
- A Halo2/KZG static verifier exists in the openvm repository (`crates/static-verifier`; from the
  research pass, not re-read).

Observed on the pinned stack

- The pinned dependencies declare older minimum Rust versions (openvm `df4e8c5`: `rust-version`
  1.91.1; stark-backend `v2.1.0`: 1.90.0) and build with the workspace's 1.100.0.
  stark-backend must be referenced as `tag = "v2.1.0"`, exactly as the openvm workspace does, or
  Cargo treats it as a second source and the types do not unify. `Cargo.lock` pins the CPU and
  CUDA backends, SDK and verifier to the same upstream commit `a6b4761`.
  `openvm-recursion-circuit` pulls in `openvm-circuit` (the VM crate) as a dependency,
  though nothing of the VM is used.
- `VerifierSubCircuit<2>` has 39 AIRs (measured). It needs `VerifierConfig { continuations_enabled:
  true, .. }` for the cached-commit and pre-hash buses that `VerifierPvsAir` reads. With it,
  `ProofShapeAir` sends each child public value twice on `PublicValuesBus` (once for constraint
  evaluation, once for the aggregation AIRs), so the aggregation AIRs must receive every child
  public value exactly once.
- The child's constraint DAG becomes a cached trace of the parent, which needs a stacked height
  large enough for it (`LayoutHeightExceeded` otherwise).
- The backend's verifier does not pin cached-trace commitments; `VerifierPvsAir` checks a child's
  cached commitment against the commitment the child's public values record, and the final
  verifier checks the top proof's own cached commitment (`trace_vdata[3].cached_commitments[0]`).
- External AIRs use the sub-circuit's Poseidon2 AIR by looking up on `Poseidon2CompressBus` and
  passing the inputs as `VerifierExternalData::poseidon2_compress_inputs`; likewise for range
  checks.
- The recursion circuit's `Poseidon2Air<F, 1>` (one S-box register, degree 3) works as the hash
  table of a degree-3 app circuit. Its output is the first 8 elements of the permutation, the
  same as `poseidon2_compress_with_capacity(..).0`. Application AIRs subtract the left input
  from the vlean output before sending the lookup.
- The prover returns `LogupZerocheck(NonZeroRootSum)` for a trace whose buses do not balance, in
  release builds too; with `assert_zero` the root numerator is not part of the proof.
- `engine.keygen` registers every AIR as optional; required AIRs need
  `MultiStarkKeygenBuilder::add_required_air`. `engine.debug` ignores required-ness.
- The symbolic interactions in `vk.inner.per_air[i].symbolic_constraints` can be evaluated on
  concrete rows, which is how multiplicities can be filled.

## Appendix E. Not yet specified

Each item is open on purpose. Do not fill these in by assumption elsewhere.

| Item | Status |
|---|---|
| Confirmation of the nested block encoding (`docs/hashing.md` section 8, Appendix A rows 38 and 52) | left open by the user, assumed meanwhile (non-nested blocks are fixed by `docs/hashing.md` section 5.2) |
| Bit widths of identifiers, ranks, fv-levels, and universe-parameter indices | fixed at 28 bits for the production key (section 11.7), open for future profiles; circuit paths have 0 to 256 levels (section 7.1) |
| Kernel key sets for libraries checked under different kernel keys | the user (section 13, question 8) |
| Library batch budgets and padded-cell planning beyond `Init` | open (section 13, question 2) |
| Cryptographic assessments | section 13, questions 11 and 13 |
| DSL syntax | open (decision 11) |
| Licence, CI, and repository conventions | the user |
