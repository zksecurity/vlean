# vlean roadmap

Status: 2026-11-17. Steps 1, 2, and 3 are done (results in `DESIGN.md` sections 10.3 and 11.1,
`docs/hashing.md`; code in `crates/vlean-spike`, `crates/vlean-hash`, `crates/vlean-import`).
Step 4 is done (`docs/rules.md`). Step 5 is in progress.

`DESIGN.md` is the source of truth for the design. This file says what to build, in what order, and
how to tell that a step is done. Read `DESIGN.md` first, in particular its "How to read it" notes,
the glossary (Appendix C), the stack notes (Appendix D), and the list of things not yet specified
(Appendix E).

## Rules for working on this plan

- **Record results in `DESIGN.md`.** When a step settles something listed in Appendix E or in the
  open questions (section 14), write the answer into the design document, remove the item from the
  list, and add a row to the decision log if a real choice was made. Tick the box here.
- **Do not reopen user decisions.** Rows 1 to 18 of the decision log were decided or confirmed by
  the user. If a step shows one of them is wrong, stop and report; do not work around it.
- **Pinned stack.** stark-backend tag `v2.1.0` (commit `a6b4761`) and openvm commit `df4e8c5`.
  Dependency lines and the APIs that matter are in Appendix D. Do not upgrade without asking.
- **Trusted and untrusted code.** The rule catalog, the DSL, the circuits, `vlean-hash`, and the
  verifier are trusted and are reviewed against the security checklist (section 12). The importer,
  planner, tracer, and prover are not trusted and need to be correct only for completeness.
- **Words.** "Core" is the hashed triple of section 5.1. Lean's bundled library is called `Init`
  here. "Base calculus" means the type theory without inductive types.

## Order of work

```
step 1  stack spike ───────────────────────────────────────────┐
step 2  hashing spec ──> step 3  importer ──┐                  ├──> step 6  rule DSL ──> M1
step 4  rule catalog v0 ────────────────────┴──> step 5  tracer ┘
```

Steps 1, 2, and 4 have no dependencies and can start in parallel. Step 1 goes first if only one
thing can be done: it is the only step whose failure would change the architecture.

Steps 2 to 5 together are milestone M0. Step 1 is a prerequisite of M1 and M2. Step 6 opens M1.

## Step 1. Stack spike

**Goal.** Exercise, on a toy circuit, every assumption about the OpenVM stack that the design rests
on and that nobody has run yet.

**Build**

- [x] A Cargo workspace with the pinned dependencies (Appendix D) and a throwaway crate
      `vlean-spike`.
- [x] A toy kernel circuit, written by hand against the stark-backend API:
  - an expression store with two AIRs providing on one store bus, using the identifier scheme of
    section 8.4 (`seq * N + tag`, children have smaller identifiers);
  - one structural function, `Inst` for a single variable, with its `lbr` shortcut;
  - one ranked judgment with two rule AIRs providing on the same judgment bus under the four
    conditions of section 8.2;
  - a required AIR with a chained hash that exposes a public value, as the import AIR of section
    8.11 does;
  - one optional AIR that is absent from some proofs.
- [x] Negative tests with `engine.debug` and with real proofs: a circular pair of facts, a lookup
      of a fact nobody provides, a non-zero multiplicity on an invalid row, a duplicated
      identifier, an import row left out of the chain. Each must fail.
- [x] A link-like circuit: `VerifierSubCircuit` for the toy key plus one own AIR that receives the
      toy circuit's public value on `PublicValuesBus` and re-exposes a hash of it.
- [x] A join-like circuit that verifies two children, each either a link-like proof or a join-like
      proof, hashes their public values, and propagates key commitments in the manner of
      `VerifierPvsAir` (section 10.1). Recurse at least three levels.
- [x] A native verification of the top proof against expected key commitments.

**Questions it must answer** (write the answers into `DESIGN.md`)

- [x] Do several provider AIRs on one bus prove and verify, natively and through the recursive
      verifier? (open question 15)
- [x] Does `VerifierSubCircuit::new` accept the toy key, that is, are all its height constraints
      implied by the interaction-count bound? Which constructs break this?
- [x] How many distinct join keys are needed before the key repeats, and what is the public-value
      layout? Can link logic and join logic share one AIR list? (open question 13)
- [x] How many AIRs, columns, and interactions do link and join need, and do they fit the leaf and
      internal presets (at most 50 AIRs)? If not, what parameters does the backend's soundness
      calculator give?
- [x] What does one recursion node cost in time and memory on the CPU engine, as a function of
      the child's number of AIRs? Measure with a child padded to about 56 AIRs. (open question 5)
- [x] Can the Merkle sub-AIRs of `openvm-continuations` be used outside the VM, and which node
      hash do they compute? (input to step 2)

**Done when** a three-level tree of toy proofs verifies natively, all negative tests fail as
expected, and the questions above are answered in `DESIGN.md`.

**Outcome (2026-11-17).** Done. No fallback was needed. Two caveats, both in `DESIGN.md`: the bus
imbalance tests fail at the prover, which refuses to prove an unbalanced trace, so the verifier's
rejection of such proofs is argued from GKR soundness but not exercised (section 10.3, item 1); and
OpenVM's `VerifierPvsAir` requires all children of a join to have the same recursion depth, which
costs extra recursion nodes when building on a proven library unless vlean writes a variant
(open question 16, to be built in M2). Recursion times were measured on a shared machine and are
upper bounds.

**If it fails**

| Finding | Fallback |
|---|---|
| Several providers on one bus are rejected or unsound in practice | the registry design: one table AIR per judgment, matched to rule rows over a permutation bus (alternative 8 in `DESIGN.md` A.2). Ask the user first: this is decision 8. |
| The recursion circuit rejects K's height constraints | find the offending interaction; every `count_weight` must be 0 or 1 |
| Link and join cannot share an AIR list | add an intermediate layer, as OpenVM has internal-for-leaf |
| The 50-AIR preset is too small | derive own parameters with the soundness calculator |

## Step 2. Hashing spec and `vlean-hash`

**Goal.** Fix every encoding left open in Appendix E under "step 2", so that addresses are stable
from here on.

- [x] `docs/hashing.md`: hash mode, tags, padding; expression and level nodes; lists and arrays;
      Nat and String literals; declaration addresses and info preimages for the simple kinds;
      axiom set digests and the order on addresses; core, leaf, tree node, `EMPTY`; the shape of
      a batch's export tree.
- [x] Decide the tree node hash with step 1's finding about the OpenVM Merkle sub-AIRs in hand.
- [x] Crate `vlean-hash`: plain Rust, no proof-system dependency beyond the Poseidon2 permutation.
- [x] Test vectors checked into the repository, including block-relative digests for a small
      mutual inductive.
- [x] Block members: fix the enumeration of roles and indices and the encoding of the derived info
      for non-nested blocks. Nested blocks may be left as a marked gap until milestone M4.

**Done when** two independent computations of the test vectors agree and Appendix E has no "step
2" rows left except the nested-block gap.

**Outcome (2026-11-17).** Spec, crate, and 72 vectors done; the user decided the hash mode, the
tree node, literal encodings, and the scope of block-member infos (decisions 30 to 33). The
independent second implementation (`vectors/check.py`, written by a separate agent from the spec
alone, in Python with its own Poseidon2) reproduces all 72 vectors and found no ambiguity. Done.

## Step 3. Importer and address calculator

**Goal.** Turn a lean4export file into addressed declarations and a dependency graph.

- [x] Pin the Lean toolchain and the lean4export revision; record both in `DESIGN.md` Appendix B.
- [x] Crate `vlean-import`: parse NDJSON format 3.1.0; strip names, binder info, and metadata into
      a side table; drop `unsafe` and `partial` declarations; compute addresses, info digests, and
      axiom sets with `vlean-hash`; build the declaration DAG.
- [x] Run it on `Init`, then `Std` and `Lean`, then Mathlib.
- [x] Report: number of declarations and distinct addresses per kind; declarations that share an
      address; distinct expression nodes after sharing; number of distinct axiom sets; size
      distribution of declarations and of inductive blocks.

**Done when** the report exists for Mathlib and the axiom sets agree with `#print axioms` on a
sample of at least 100 theorems.

**Outcome (2026-11-17).** Done (`DESIGN.md` section 11.1). 200 of 200 sampled Mathlib theorems
agree. One `Lean` theorem shows a caching bug in `#print axioms` itself; the importer is right.

## Step 4. Rule catalog v0

**Goal.** The base calculus, written as inference rules and reviewed. No inductive types, no
literals, no quotients.

- [x] `docs/rules.md` in the notation of section 8.7, covering: stores and attributes; `Inst`,
      `Abs`, `LInst`, `Spine`, `Digest`; all rules for `Check`, `Infer`, `Red`, `DefEq`, and
      `LvlLeq` that do not involve inductives; admission of axioms, definitions, theorems, and
      opaque constants; the import and export rows.
- [x] For each rule, state the ranks, the side conditions, and the argument that it is sound
      against lean4lean's theory, using the criterion of section 8.7 for conditional premises.
- [x] A complete and sound certificate system for the level order, including `imax` with
      parameters. (open question 6)
- [x] An array representation that serves `Spine` and indexed lookup. (open question 14)
- [x] Confirm, rule by rule, that no rule needs a true normal form. (open question 2, for this
      fragment)
- [x] Review the catalog against `lean4lean` and the C++ `type_checker.cpp`. List every kernel
      step that has no rule, with the reason.

**Done when** the catalog is reviewed and the list of uncovered kernel steps contains only
inductives, literals, and quotients.

**Outcome (2026-11-17).** Done. The user chose case-split level certificates and snoc-cell arrays
(decisions 35, 36). An independent review found no soundness counterexample; its points are folded
in: subjects closed by a uniform DSL rule, structural-relation preconditions, a context-extension
lemma, reduction soundness through lean4lean's `WHRed.hasType`, and a tighter level-completeness
argument. Open proof obligations, carried into step 5: prove the context-extension lemma, and check
that the cited lean4lean theorems are free of `sorry`.

## Step 5. Tracing kernel, certificates, reference checker

**Goal.** Real numbers. This step decides batch sizes and tests the two riskiest completeness
assumptions.

- [ ] Define the certificate format (requirements in section 11) and record it in `DESIGN.md`.
- [ ] Crate `vlean-trace`: a Rust port of the official kernel in `third_party/lean4-kernel`
      (decision 18; user, 2026-11-17), with the
      usual heuristics, that records the successful derivation as rule instances. It covers the
      full kernel so that it can check whole libraries, and it counts rule instances for the parts
      of the kernel that have no catalog rules yet.
- [ ] A reference checker, written by hand against `docs/rules.md`, that replays a certificate for
      the base-calculus fragment.
- [ ] Differential tests of the tracing kernel against the official checker on the
      `lean-kernel-arena` suite, including the proofs that must be rejected.
- [ ] Until a planner exists, one batch per Lean module.
- [ ] Measure on `Init`, `Std`, and Mathlib:
  - rule instances per rule and per module, and store rows per store;
  - interactions per row implied by the catalog, hence rows and interactions per batch;
  - how often a theorem body would have to be unfolded (open question 1);
  - how much larger certificates are without a transitivity rule for `DefEq` (open question 7);
  - the share of boundary hashing (open question 3);
  - the largest Nat literals and the cost of operations on them (open question 9).

**Done when** certificates for the base-calculus part of `Init` replay in the reference checker,
and the measurements are written into `DESIGN.md` section 8.12 in place of the rough estimate.

**If it fails**

| Finding | Consequence |
|---|---|
| Mathlib needs theorem unfolding in more than a handful of places | decision 6 (statement-only theorem addresses) is in question. Report to the user with the count and the affected declarations. |
| Certificates blow up without transitivity | design a restricted transitivity rule (open question 7) |
| Boundary hashing dominates | larger batches, or the serialised hash (alternative 9) |

## Step 6. Rule DSL

**Goal.** Rules written once, compiled to AIRs, trace generation, checker, and documentation
(section 9).

- [ ] Hand-write three or four real rule AIRs from the catalog, starting from the spike's code:
      one typing rule with optional premises (`check-app`), one binder rule (`check-lam`), one
      reduction rule, one structural function.
- [ ] Derive the DSL's surface from what these have in common. Write it down in `DESIGN.md`
      section 9.
- [ ] Crate `vlean-dsl`: column and interaction-slot allocation under the degree-3 limit; rule
      groups behind a selector; mechanical enforcement of the conventions of sections 8.1 to 8.3.
- [ ] Generate the reference checker and compare it with the hand-written one on step 5's
      certificates. Retire the hand-written one when they agree.

**Done when** the generated AIRs for the hand-written rules are equivalent to the hand-written
ones on real certificates, and the generated checker replaces the hand-written one.

## Milestones

| Milestone | Content | Exit criterion |
|---|---|---|
| M0 Measure | steps 2 to 5 | certificates for the base-calculus part of `Init` replay in the reference checker; rows per rule measured for `Init`, `Std`, and Mathlib; theorem-unfolding needs counted |
| M1 Base calculus | step 6; stores; structural functions; typing, reduction, equality, and level rules without inductives; axioms, definitions, theorems, opaque constants; digests and the batch boundary (`imports`, `exports`, `prims`) | kernel proofs for inductive-free test files on the CPU prover, natively verified, with inductive types as imports that are never discharged |
| M2 Composition | link and join circuits built on step 1; planner; native verifier | a valid root for a multi-batch toy environment; building on a proven set and merging two sets demonstrated |
| M3 Inductives | admission of non-nested inductive and mutual blocks; recursors; iota, projections, structure eta, K-like reduction; quotients | a valid root for a self-contained fragment of `Init` |
| M4 Full kernel | nested inductives; Nat and String literals and accelerated operations | a valid root for all of `Init` and `Std` |
| M5 Scale | GPU proving, planner tuning, hot-table splitting | a valid root for Mathlib |
| M6 Assurance | Lean extraction of rule AIRs and proofs against the rule catalog; optional EVM wrapper | decided later |

M1 can be tested before M3 because kernel proofs are sequents: an inductive type can stay an
import, and the proof is then an honest conditional statement.

## Findings that would change the design

Report these to the user as soon as they appear, with the evidence.

- Multi-provider buses do not work as argued in section 8.2 (decision 8).
- Theorems must be unfolded often enough that statement-only addresses fail (decision 6).
- Some kernel step needs a negative fact, that is, a proof that a term is stuck (the judgment
  set, decision 16).
- A recursion node costs so much that "building on Mathlib costs one recursion node" is not
  practical.
- A soundness problem in any rule, in the cross-batch argument (section 7.4), or in the binder
  discipline (section 8.5).
