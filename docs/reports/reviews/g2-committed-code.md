I found no soundness defects in the committed delta. There are two committed test regressions: one is certain and one is near-certain from the AIR count arithmetic. There is also a test-coverage gap, and a few low-severity documentation and process items.

# Review: kernel judgment-boundary constraints and witness at `ade46c7`

**Scope.** I reviewed the committed delta `6ffce7c..ade46c7`, which is three commits: `1c438fc` (docs), `83c202c` and `ade46c7` (crates/vlean-circuit). I read it against DESIGN §8.14 (including §8.14.1–8.14.4) and §12, and against docs/rules.md §4, §4.1, §10 and §14.3. I also compared it with native replay in `crates/vlean-refcheck/src/boundary.rs` and `digest.rs`. As instructed I ran no builds or tests, made no edits and started no delegates. Every claim below comes from reading the source.

## Verdict

- **Soundness:** no defect found in the new AIR constraints, under the structured binding assumption of DESIGN §7.4(c).
- **Tests:** HEAD carries one certain test regression (F1). A second is near-certain from arithmetic on the AIR count (F2). The new AIRs have no positive or negative circuit tests (F3).
- **Docs and process:** three low-severity items (F4–F6) and two nits (F7, F8).
- **G2:** not closeable at this revision. Its key pins, inventory and gates are still outstanding.

## What I checked and found sound

1. **Occurrence and branch gating on imports** (`boundary.rs` `imports_air`, `judgment.rs` `opening(true, ·)`)
   - A boolean `judgment` flag is gated by `valid`. The declaration branch (`VerifiedImport`/`ImportCore`) runs only on `g − j`.
   - A judgment row looks up `JudgmentImport(remaining, core)`.
   - Each `judgment-import-k` row is `provide_once` (multiplicity = valid). `remaining` is range-checked and strictly decreasing on valid rows, so positions are unique. Every judgment-import row must therefore be absorbed exactly once into the fold at its own position.
   - A row that is never absorbed, or two rows sharing one position, unbalances LogUp. The rank-0 fact a row provides can never escape the import fold. This matches rules §10 ("every such provider is absorbed, even with repeated cores").
   - Judgment-import rows provide only Check, Infer, Red, DefEq or Leq at rank 0. They never provide Slot, Imported, Admitted, ConstType or Address facts.

2. **Occurrence and branch gating on exports** (`export_leaf`, `opening(false, ·)`)
   - `ExportCore` is looked up on `g − j` and `JudgmentExport(index, core)` on `j`. `ExportTree` is unchanged.
   - Export openings require `0 < rank` with `rank` range-checked. They look up the exact local fact `(left, right, rank)`, or `(left, kl, right, kr, rank)` for LvlLeq.
   - Imports provide only at rank 0, so a rank-zero provider cannot be re-exported. This matches native `derived_judgment`.

3. **Encoding**
   - The fact is `tagged(FACT, [k, kl, kr], [L, R])`, with `kl = kr = 0` fixed as constants for kinds 1–4. It is wrapped as `ADDR_FACT(F)`, then the constant `INFO_FACT` and the constant empty AXSET, inside `CORE`. This matches §8.14 Encoding and `hash::judgment`, which native replay also uses.
   - Kind is a per-AIR constant, so only kinds 1–5 exist.
   - Expression operands check `lbr = 0` at the root.

4. **Separation of open and closed digests** (`open_hash`)
   - `EXPR_FVAR` provides only on `OpenExprHash`, and no closed AIR consumes `OpenExprHash`.
   - Closed `ExprHash` is bridged only for BVAR, SORT, NAT and STR with `fvb = 0`. These leaves reach no slot.
   - CONST, PROJ and every compound node recurse through the open relation. A closed compound subtree therefore never escapes the slot checks, which satisfies the §8.14 condition on bridging.

5. **Rank propagation and arbitrary before roots**
   - `OpenExprHash` carries a range-checked `bound`:
     - CONST and PROJ require `owner.rank ≤ bound`.
     - Every child, including an fvar's carried type, requires `child.bound ≤ bound`.
     - Consumers require `provider.bound ≤` their own bound.
   - Import openings use bound 0, so every reached slot has rank 0. That means the slot row looked up `Imported`, which comes from an import opening whose core entered the fold through the declaration branch.
   - Export openings use `rank − 1`, so every reached slot has rank 0 or was admitted strictly below the provider rank. A slot row with rank > 0 must look up `Admitted(id, rank)`.
   - `Address` is read from the authenticated `Address` bus, never from the free `slot.address` column. Every `Address` provider (import opening, point, member and quotient admission) is bound to the slot's address, so the address is unique per id.
   - `le`/`lt` are range checks on differences, and both sides are range-checked. Wrap-around is impossible, and `le(x, 0)` forces x = 0.
   - The K statement stays the conditional fold-to-root implication. Nothing in it assumes a particular before root.
   - Native `judgment_operand` applies the same rule (imported slot, or admitted with `q < rank` and an admission fact).

6. **Transitive structural support** (`ade46c7`)
   - The support set is exact:
     - leaves and CONST use set 0, which `set_air` constrains to the empty set;
     - PROJ uses its child's set;
     - FVAR uses `AxiomUnion(s, supp(ty), {key}, 0)`, where `{key}` comes from `AxiomSingleton` on its own open digest;
     - APP, LAM, PI and LET use `AxiomUnion` of their children.
   - `AxiomUnion` checks subset in both directions, so it is set equality. An unopened set has len 0 and a free digest, but a subset check passes it only through equality with the empty digest or with a destination's digest. By induction every support set is grounded in an opened or singleton set.
   - Check, Infer and Red exports look up `AxiomUnion(ls, ls, rs, 0)`, which means `rs ⊆ ls`, the direction rules §4 requires. A closed left operand with an open right one fails, because set 0 has no members.
   - This matches native `right_support.is_subset(&left_support)` over the same keys, carried types included. No support check on imports or on DefEq exports, as the spec requires.

7. **Reuse of the axiom-set relations for fvar digest sets**
   - Support sets share the AXSET store, singleton, union, subset and prefix relations. Their members are `EXPR_FVAR` digests, which are domain-separated from the `ADDR_*` axiom addresses.
   - Support-set digests never enter a public hash, because judgment cores use the constant empty AXSET.
   - A support set cannot become a declaration's axiom set. Admission's `AxiomUnion(slot.ax, ty.ax, added, 0)` is exact over store attributes, which never contain fvar keys.
   - An imported axiom set with exactly equal content would only be the same set.
   - Soundness of the support check rests on AXSET binding over these new preimages (see F5).

8. **Block exclusion**
   - `exports` is a required AIR with exactly one valid row, which provides a single `BatchMode(mode)`.
   - Every judgment opening looks up `BatchMode(1)`. Seals (`adm-family-block`, `adm-nested-block`) and every slot row for an *admitted* IND, CTOR or REC slot look up `BatchMode(0)`.
   - This covers `adm-empty`, `adm-direct(-prop)`, the staged `adm-family-type` (it requires its IND slot with rank = last) and nested blocks. Quotient point admissions and imported inductives are unaffected.
   - The predicate is the same as native `Boundary::new` (`has_judgment ∧ (admitted IND/CTOR/REC slot ∨ seal row)`), so replay and circuit agree.
   - In `slot_air`, the gated `is_zero` and `and` keep the lookup count boolean and zero on rows that are not admitted.

9. **Witness and replay parity**
   - Import positions are `count − index`, matching `remaining`.
   - The witness recomputes each import core and compares it with the transported core, as native does.
   - Open-node bounds are the exact maximum, mirroring the AIR (imported slot → 0).
   - Support sets are interned by content in topological id order. Store constraints guarantee child id < parent id.
   - `normalize.rs` remaps judgment ids per kind (level map for LvlLeq, expression map otherwise) and re-validates declaration import shapes.
   - Declaration-only mixed transport still yields the legacy fold and root, as the intake test's first half asserts.

## Findings

**F1 — High (test regression, certain).** `crates/vlean-circuit/src/tests.rs:4154` (`judgment_boundary_kernel_intake`), against `normalize.rs` in `83c202c`.
- **Problem:** the test still asserts that adding a judgment import or export fails with `"judgment boundary certificates require the G2 kernel circuit"`. `83c202c` deleted that refusal.
- **Smallest case:** `throughDelta` with one `ImportEntry::Judgment { Check(0,0), core: [0;8] }`.
  - The import half now fails with a different error: `"judgment import core mismatch"` or an earlier hashing error.
  - The export half now fails with `"… lookup messages are missing a provider"`.
  - Either way the `assert_eq!` on the string fails, so HEAD has a red test.
- **Disposition:** fix before G2 review. Keep the declaration-only parity half. Replace the refusal half with:
  - a genuine accepted judgment-import and judgment-export trace on a recorded cut;
  - negative cases asserting the specific failure (core mismatch, missing provider).

**F2 — High (test regression / budget, near-certain; not built).** `crates/vlean-circuit/src/lib.rs` (new `specs`) against `crates/vlean-circuit/src/tests/groups.rs:40` (`AIR_TARGET = 203`).
- **Problem:** the delta adds 21 standalone AIRs (11 `open-expression-*` and 10 `judgment-{import,export}-*`), and `groups::GROUPS` is unchanged, so none are grouped. Before the delta K was 198–203 AIRs (DESIGN §11 text near line 8344; greedy-init-s2 report: 203). That gives at least 219, above 203, so `inventory_fits_the_recursion_verifier` should fail. It is still within the hard 256 limit.
- **Smallest case:** `KernelCircuit::new().airs().len()`.
- **Also:** every key pin and four-key report that depends on K is now stale. This is expected G2 work but unrecorded.
- **Disposition:** fix in G2. Either compile the row-local open-hash and opening AIRs into selector groups (they look row-local; check silent padding per §12 item 15), or raise the target through a recorded decision. Then rebuild the four key pins and re-measure recursion fit.

**F3 — Medium (test coverage).** No test changes in `ade46c7` or `83c202c`.
- **Problem:** none of the §8.14 negative tests or the §12 "Judgment boundaries" items are exercised on the new AIRs.
- **Missing cases:**
  - an unabsorbed or removed import occurrence;
  - a changed occurrence count;
  - an absent exported fact;
  - a swapped kind, swapped operands, or changed LvlLeq offsets;
  - a nonzero expression-fact offset;
  - re-export of a rank-0 provider;
  - a carried type mutated, including through another local;
  - two levels for one exported variable;
  - an export operand reaching a slot admitted at rank ≥ provider rank;
  - an import operand reaching a locally admitted slot, also through a projection owner or carried type;
  - a support violation (closed left, open right);
  - a block admission (staged, direct and empty) together with a judgment occurrence;
  - a judgment core substituted for a declaration core and the reverse, in both trees.
- **Positive cases missing:** duplicate ids, duplicate type rows, and distinct same-level locals with different types.
- **Disposition:** required for G2 acceptance. Use mutations that rebuild the outer hashes so the inner checks are what fire (§8.14).

**F4 — Low (documentation drift).** DESIGN §8.14.4 ("Circuit intake accepts extended declaration-only transport and refuses judgment occurrences explicitly; G2 owns the AIRs").
- **Problem:** this statement became false at `83c202c`. The circuit now accepts judgment occurrences.
- **Disposition:** update §8.14.4, or add a G2 subsection describing the implemented AIRs, the `BatchMode` mechanism and the inventory delta when G2 is recorded.

**F5 — Low (unrecorded binding use).** `judgment.rs` `open_hash` and the export support check; DESIGN §8.14 Encoding and §12 item 10.
- **Problem:** K implements structural support as AXSET-hashed canonical sets of `EXPR_FVAR` digests, reusing the singleton, union, subset and prefix relations. Its soundness needs AXSET binding over these new preimages: the digest-equality shortcuts in `subset()` and unopened set handles.
- **Why it matters:** neither DESIGN nor rules §10 records this. Rules §10 says no separate support table is needed, which covers imports only.
- **Smallest case:** two distinct fvar-key sets with colliding AXSET digests would pass `rs ⊆ ls`. No collision has to be found; this is an assumption to state, not an attack.
- **Disposition:** state in §8.14 that support sets are internal, never enter public hashes, and rely on the §7.4(c) binding of AXSET openings whose members are `EXPR_FVAR` digests. Add it to §12 item 10.

**F6 — Low (process).** DESIGN Appendix A row 96 and ROADMAP G1 `[x]` (`1c438fc`).
- **Problem:** G1 was closed by a coordinator decision that scopes the owner's decision-95 criterion ("equivalent of checking the whole term in one batch"). Mixed-interface single-store realization is left as open question 24. Row 93 also still reads "awaiting owner confirmation".
- **Disposition:** get owner confirmation of rows 93 and 96, or mark row 96 "awaiting owner confirmation" like row 93. Changing the rules is the owner's call.

**F7 — Nit (separating replay failures from AIR failures).** `witness.rs` `judgment()`.
- **Problem:** native rejects some inputs at intake, but the witness does not pre-check them. They fail only later, inside the circuit:
  - nonzero `kl`/`kr` on an expression kind;
  - `lbr ≠ 0` on an operand;
  - a reached slot whose rank is out of bound;
  - a support violation.
- **Example:** with a cert core hashed using `kl = 1` for Check, `ensure!(computed == core)` passes, but the AIR hashes 0, so the proof fails on a constraint.
- **Why it matters:** this is sound, but §8.14 asks to distinguish replay failures from AIR failures.
- **Disposition:** add the native preconditions as `ensure!`s in the witness, or document that the circuit relies on prior native replay.

**F8 — Nit (dead column).** `judgment.rs` `opening(false, ·)`.
- **Problem:** the export `position` input is free and unconstrained. `JudgmentExport` has free multiplicity, so one opening row may serve several leaves with any index.
- **Disposition:** this is harmless. Drop the column, or document that the export position is witness-only.

## Not verified, or outside scope

- Completeness of the trace-building path, including `axiom-union` and `axiom-subset` generation for support sets, since nothing was built or run.
- Group/padding properties (§12 item 15) for the new AIRs if they are grouped later.
- Link, join and publication behaviour (unchanged by this delta).
- The R1 catalog induction itself (§8.14.3), which is a paper argument.
