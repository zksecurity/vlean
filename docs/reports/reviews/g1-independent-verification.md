# G1 independent verification (frozen worktree at 6ffce7c)

**Verdict: G1 accepted with required changes.** I found no soundness defect in
the trusted native code. The required changes are about tests and wording:
T1 and T2 (commit the disjoint-store glue and make two import negatives
refuse for the intended reason), and W1 (state the interface-equivalence
lemma that the 8.14.3 induction relies on). None of them needs a change to
replay logic, hashing or circuit code.

Scope: `git log f139d6a..6ffce7c`, worktree
`/root/.t3/worktrees/vlean/e1ed813f-0392484ff5a3b59b`. No tracked file was
left modified (`git status`: only the untracked `target-verify/`). Mutations
were applied one at a time and reverted with `git checkout -- <file>`.

## Findings

### Soundness

None found. For each section 8.14 condition, the place replay enforces it and
the attack I tried:

| Condition | Enforced at | Attempt and result |
|---|---|---|
| Export needs an exact local provider at a positive rank | `ranked.rs:188` `derived_judgment` (rank > 0, exact `(Fact, rank)` lookup) | Wrong rank, kind or operand order, rank 0, re-exporting an imported fact: all refused. Imports go in only at rank 0 (`ranked.rs:184`). Ranked facts come only from replayed conclusions (`ranked.rs` validate tail) or the declaration seeding at rank 0, so a positive-rank Check/Infer/Red/DefEq/Leq always has a replayed provider. Re-deriving from an import (for example infer-check over an imported Check) is a genuine derivation and is allowed, as it should be. |
| Every reached slot authenticated, rank 0 on import, strictly below the provider on export | `digest.rs:85-127` `judgment_operand` | The walk runs over every subterm as `OpenExpr` (closed subtrees included). It enters carried types (`push(OpenExpr(ty))`), consts and projection owners (`Address`), and uses a per-call `seen` set, so a cache hit never skips the check. An admitted slot passes only if `q < rank && admitted`. On import rank = 0, so only imported slots pass. Literals reach no slot. Primitive interfaces used by rules (Nat/Bool/String) need a `ConstType` premise at a strictly smaller rank, so a local admission at or above the provider cannot have been used. |
| Open digest never accepted as closed | `digest.rs` keys `Expr` and `OpenExpr` separately; `Fvar` under `Expr` errors (`cannot digest a free variable`) | Every closed consumer goes through `Node::Expr`: import type/value binding, declaration hash/export, BlockHash/bldigest, REC_RULE rhs, nested `D` (recomputed by `hashes.expr` at `expand.rs:152-153`), TemplateAbsent tail (`hashes.expr` at `structural.rs:483`). The new fvb checks at `expand.rs:79` and `structural.rs:470` are redundant early refusals. `vlean-hash` `Mode::Plain/BlockRelative/Normal` refuse `FVar`. |
| Judgment and declaration triples kept apart | `boundary.rs:96-104`; `check_import` | A judgment import must equal the recomputed core, whose info is `hash(H73)`. A declaration import's info is recomputed from the slot (tags 64–72). For opaque or member kinds the import address is not recomputed, but a judgment address paired with a declaration info gives a core that no valid export ever produces. |
| No judgment boundary in a block admission | `boundary.rs:20-47` | Any `Admitted` slot of kind Inductive/Constructor/Recursor, or any seal row, refuses. Every block route (direct, empty, staged `adm-family-type`/`family-ctor`, nested publish, private copies) produces such slots, and every `Admitted` slot must complete (`finish` start). Quotient point admissions stay allowed, as specified. |
| Loose bvars and offsets | `digest.rs:93`, `boundary.rs:221`, `hash::judgment` header | Refused. The offset rule is enforced twice (refcheck and `hash::judgment`). |
| Encoding uniqueness | `vlean-cert/src/lib.rs:334-405` | `MIXED_MAGIC` puts 0xFF…FF in the legacy `expressions.rows` length (bytes 4..12, since `providers` is a u32), which no legacy encoding within the size limit can have. Legacy lists must be empty when `boundary` is present (read, write and width). Cores are computed from openings and never from the wire, so JSON and bincode, or legacy and extended declaration-only spellings, give identical `CheckedBatch` (test and my run). |

### Completeness

- **C1 (minor, `DESIGN.md:1999`).** The spec says "completed *public* admission"
  for export slots. Replay accepts any completed local admission at q < rank,
  exported or not. This is harmless: the address is content-derived, and a
  consumer still needs an authenticated import of it. Either say "completed
  admission" or note that publicity is the consumer's import obligation.

### Tests

- **T1 (required).** Glue helper (`judgment_boundary.rs:30-108`). `split`
  keeps every row up to the provider rank in the producer. It keeps every
  row except the provider in the consumer, including the provider's own
  premises. Both pieces share the original store ids. `glue` therefore
  rebuilds the original row multiset, so `check(glued) == check(cert)`
  compares the full `CheckedBatch` (address, info, axioms, chain, root) but
  cannot expose an id or slot translation mismatch. Only the synthetic
  single-row check-fvar fixture (`structural_locals_and_carried_types`)
  re-derives a provider in a foreign store. The disjoint-store experiment
  quoted in 8.14.4 exists only as untracked `target/g-run/g1/disjoint.py` plus
  JSON. I replayed its four files with my build: original, consumer and glued
  all give root `262c0ea4…8938`; the producer gives `6c77c487…354c`. Its
  producer ids (exprs 200–206, slots 704/707) really are disjoint from the
  consumer's (0–3, slots 0–2). Fix: port it to a Rust test under
  `judgment_boundary` and add at least one split whose consumer keeps no
  producer-only rows.
- **T2 (required, small).** Two import negatives refuse only because of check
  order. `slot_in_carried_type_needs_strictly_prior_admission` (line 539) and
  `private_shadow_and_block_self_types_cannot_cross_a_boundary` (line 968)
  use `core: [0; 8]`. With the carried-type walk removed (mutation M3), the
  import is still refused, by `judgment import core mismatch`. The test fails
  only on the message. The export half of that test does not isolate the
  carried-type walk either, because the constant is also the right operand.
  M5 (block-member predicate) behaves the same way. Fix: compute the honest
  core (as `structural_support_of_conditional_result` does), so that removing
  the check makes the certificate accepted.
- **T3 (nit).** Two checks are unpinned. `MIXED_MAGIC` followed by
  `boundary: None` (`lib.rs:381`; mutation U4 passes all tests) is
  representation-only and has no hash effect. The `Imported =>
  self.imported.contains_key` branch (U6) is always true because of
  `Boundary::new`, so it is an equivalent mutation like the worker's U9.
- **T4 (nit).** Positive fixtures not covered: a carried type reached
  through a second local (x : P y, y : C); a slot only inside a closed subtree
  of an open operand (for example `app(fvar, const c)`); a Red or DefEq cut
  on open terms taken from a recorded derivation under a binder. The code
  path is uniform, so these are coverage items, not suspected bugs.
- Present and correct: all five kinds; different local ids across pieces
  (synthetic); duplicate carried-type rows; same-level locals with different
  types; repeated occurrences; two ids for one structural variable; an axiom
  in an imported region (useAxiom, nonempty set kept, false empty bound
  refused); a polymorphic definition (polyId, lpb = 1); definitions; a theorem
  statement cut (idProof); export rank q−1 refused, q refused, q+1 accepted.
  Negatives assert specific messages.
- **T5 (nit).** In `check.py:56`, a closed-mode `fvar` falls through and
  returns `None` instead of raising. No vector exercises it.

### Wording

- **W1 (required, `DESIGN.md:2248`).** "The common environment interprets each
  at that address" glosses over something. One environment cannot give one
  constant two types. The induction holds because the only valid interfaces
  that differ at one address (decision 52 nested recursor infos) are
  equal up to level-equivalent respelling (rules §3.10 `LInstS` lemma).
  Every Check/Infer/DefEq fact built on either interface then holds in the
  environment of the genuine declaration, by conversion. Red holds in its
  typed reading, and its operational clause holds only up to respelling.
  Large/K flags are computed exactly (`family.rs:191-192`), so restricted
  recursors do not add further variants. Axiom bounds can differ (theorem
  proofs) but never enter typing. Say this explicitly, and say that pre-G1
  cross-batch composition already relies on the same lemma, so G1 adds no
  new assumption. See section 7 below.
- **W2 (pre-existing nit).** Appendix row 92 (user row) ends with the
  editorial sentence "Supersedes the implementation hold in row 56." This
  range did not change it.

## What I ran (output tails)

```
CARGO_TARGET_DIR=$PWD/target-verify cargo test -j 6 -p vlean-hash -p vlean-cert -p vlean-refcheck
  cert: codec 9, schema 10; hash: vectors 6; refcheck: lib 2, adversarial 3, nested 17,
  primitive_addresses 3, replay 43, simplify 1  -> 94 passed, 0 failed   (real 0m36.6s)
python3 crates/vlean-hash/vectors/check.py crates/vlean-hash/vectors/vectors.json
  86 cases, 164 fields, 0 mismatching cases
  (the first 81 cases are identical to f139d6a, 139 fields; 5 new cases, 25 fields)
cargo test ... judgment_boundary
  cert codec 2 + schema 1 = 3; hash 1; refcheck replay 28 passed, 15 filtered out
vlean-refcheck target/g-run/g1/disjoint-{original,producer,consumer,glued}.json
  original/consumer/glued: export root 262c0ea44cf5218040a747e7478323812be23173321002761967d3b3022d8938
```

All claimed numbers reproduce (94; 86/164; refcheck 28, cert 3, hash 1).

### Mutations (one at a time, reverted)

From the 17-row table (five or more in refcheck):

| # | Mutation | Designated test | Result |
|---|---|---|---|
| M1 | `derived_judgment` exact lookup → `Ok(())` | exact_provider_kind_operands_and_rank | FAILED: the certificate was **accepted** (unwrap_err panic). Strong. |
| M2 | `q < rank` → `q <= rank` | slot_in_carried_type_needs_strictly_prior_admission | FAILED: the rank-q export was accepted. Strong. |
| M3 | skip fvar children in the slot walk | same | FAILED only on the message: "expected …lacks a prior public declaration, got judgment import core mismatch" (T2) |
| M4 | fvar digest ignores the carried type | structural_locals_and_carried_types | FAILED: the altered type was accepted. Strong. |
| M5 | block-member predicate → false | both_boundary_directions_exclude_block_admissions | FAILED only on the message (got core mismatch) (T2) |
| M6 | support containment → true | structural_support_of_conditional_result | FAILED: accepted. Strong. |

Checks in the range that are not in the table:

| # | Mutation | Pinned? |
|---|---|---|
| U1 | `hash::judgment` header check removed | yes: judgment_boundary_hash_domains |
| U2 | `Mode::Judgment` Member refusal removed | enforced at compile time (non-exhaustive match); the hash test pins the value |
| U3 | read-side `check_boundary_format` removed | yes: codec ambiguous-format test |
| U4 | magic with `boundary: None` accepted | **no** (T3) |
| U5 | width `natural(provider_rank)` removed | yes: codec width test |
| U6 | imported-slot branch → `true` | no; equivalent mutation (always true) |
| U7 | operand `lbr == 0` removed | message-only: still refused (core mismatch / missing provider) |
| U8 | refcheck zero-offset check removed | message-only: still refused (`InvalidJudgmentHeader`) |
| U9 | `facts.admitted(slot,q)` removed | no; equivalent (the worker says so too) |
| — | fvb checks in nested expand / TemplateAbsent | message-only: `hashes.expr` refuses anyway |
| — | circuit intake refusal | circuit test exists; not run (excluded crate) |

## Checked and found correct

- Hash: tags 27/57/73/90 do not collide with existing tags; `expr_fvar(d, open(A))`; the judgment header restricts kinds 1–4 to zero offsets and allows offsets for kind 5; INFO is an empty-payload hash; AXSET is empty.
- Legacy vectors are byte-identical (the first 81 cases and the format string are unchanged); Rust and Python agree on the 5 new cases.
- Mixed boundary: order preserved in the import chain and export tree; repeated occurrences kept; each core has an opening at the same index.
- Legacy and extended declaration-only spellings give identical `CheckedBatch` in JSON and bincode (test plus code reading).
- Equivalence in code: premises are looked up uniformly by `(Fact, rank)`. The rank-equality checks (`red-delta`, `iota_k`, projection) compare only constant facts. No rule branches on where a premise came from. Exports add support containment, which section 4 proves for local derivations.
- Admitting piece: axioms are recomputed from its own slots, and the value must be present (tests cover a missing value and a false empty bound).
- Circuit: only `normalize.rs` intake and a test changed, and widths are validated before normalize; no diff in `vlean-link`, `vlean-join` or any pin file.
- `DESIGN.md` §7.3 is identical at 3c49b83, f139d6a and 6ffce7c (sha256 d4954440…).
- Rows 73, 76, 78–81 are still marked as drafting and not reviewed by the user. Rows 94 and 95 contain only owner quotations.

## 7. The open paper point (8.14.3, single-store realization)

**Soundness claim: correct.** Each glued node is justified by its own piece's
slot witnesses. The only valid interfaces that differ at one address (nested
recursor infos, decision 52) are related by level-equivalent respelling of
types and rule right-hand sides. Equivalent levels give defeq sorts and
constant instances, and the zero flag is complete for equivalence to zero.
So every Check/Infer/DefEq/LvlLeq conclusion derived with either interface
holds in the environment of the genuine declaration. Red holds in its typed
reading. The admitted declaration therefore follows by induction on the
abstract glued derivation. The same lemma is already needed before G1,
whenever one tree holds D1 built on I1 and D2 built on I2, so no new
assumption enters. The text should say this explicitly (W1).

**I found no counterexample to soundness.** Mixing the two interfaces cannot
prove anything false, because both are equivalent to the genuine one.

**I could not prove that an ordinary single-store certificate always exists.**
Merging the slots forces one type id (the stated obstruction). The natural
route is a respelling lemma for the catalog: rewrite one side's derivation
with the other interface, closing each new id mismatch with congruence DefEq
(defeq-sort via two-way LvlLeq, defeq-const via LvlEqA). This needs two
things. First, LvlLeq completeness for valid inequalities. Second, a place
for the extra DefEq premise at every site where an exact id match used to
suffice. Check conclusions and Abs/Contains id equalities have no such slot.
Respelling a binder domain also changes the structural key of the opened
local. So the lemma is real metatheory, not a quick observation. Another
route is semantic: Lean's kernel uses `is_equivalent` for levels, so it
should accept D under I1 alone, and the recorder would produce an ordinary
certificate. That is an argument about the kernel's behaviour, not a catalog
theorem.

**Cheap exclusion: not worth putting in K.** The situation needs producer and
consumer batches to import different infos at one address. That is a
cross-batch property, and K could only see it by changing the fact hash. A
K-side exclusion keyed on nested recursor imports would also cut coverage
(Lean.Syntax-style recursion), and it would not touch soundness. A G3 cutter
started from one recorded derivation always uses the same core on both
sides, so its plans are realized by the original certificate. Recommended
instead: a G3 planner assertion that all pieces of one split declaration
import the identical (address, info, axioms) for each shared address, with
the remaining gap stated as being about foreign or unrelated producers only.

## Could not check

- vlean-circuit tests (including `judgment_boundary_kernel_intake`), key and pin tests, and the release workspace run (2,324 s claim) — excluded by the brief.
- The Std and Init corpus byte-identity regressions and the retained v3 certificate replay (inputs are under `target/`; too heavy to repeat here).
- The Lean v4.36.0 experiments (Nonempty at u=0, the PUnit specialization).
- G2–G5 obligations: Link before-root openings, cycles from E, the publication audit.
