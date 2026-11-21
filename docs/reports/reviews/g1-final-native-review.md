# Independent review of committed trusted code at `f958955` (judgment boundaries, G1)

**Bottom line:**
- I found no soundness defect in the committed code. No derivation, replay path or hash domain I examined lets an invalid fact cross a boundary.
- The equivalence the owner asked for in decision 95 is shown only for an abstract derivation, not for one real batch. Read as "one ordinary certificate under the actual single-store rules", it is neither proved nor refuted.
- Literal splicing of pieces fails in one concrete situation, argued on paper below. Whether some other single batch always exists has no written argument. I found no counterexample to it.

## Scope and method

- **Read-only.** I built nothing, ran no certificates or tests, and edited, committed or created no files. Every claim about tests below comes from reading the source.
- **Snapshot.** My worktree is clean at `f958955`. Partway through, `/root/vlean` moved on (`ec6098f`, `1539bd4`, `f861be7` plus uncommitted edits). I re-checked every file I read there against `f958955`:
  - All refcheck sources I quote are byte-identical.
  - In DESIGN §§5.1, 7.2, 7.4, 8.11 and 8.14.1–3, the only change is one sentence ("drafting") at 8.14.
  - The test file differs only in `pub(super)` visibility and in tests added after line 857.
  - In rules.md, only one line differs (line 1012, see N4).
  - I did not review anything after `f958955`.
- **Inspected:**
  - `vlean-hash`: tags 27/57/73/90, `expr_fvar`, `judgment`, `Mode::Judgment`, vectors and `check.py`.
  - `vlean-cert`: `MixedBoundary`, codec, `width.rs`, `schema.rs`, and the judgments section of `rule-fields.json`.
  - `vlean-refcheck`: `boundary.rs`, `digest.rs`, `ranked.rs`, `stores.rs`, `lib.rs` and the nested/structural closed-operand guards.
  - K intake (`normalize.rs`) and `tests::judgment_boundary_kernel_intake`.
  - `tests/replay/judgment_boundary.rs`.
  - DESIGN §§5.1, 7.2, 7.4, 8.9, 8.11, 8.14 and 8.14.1–3; rules §§2.5, 4, 4.1, 6.2, 8 (`defeq-const`), 9 (flag equations) and 10; the G0, G1-derivability, committed-code and dispositions reviews.

## 1. The junction: abstract derivation versus one real batch

### 1.1 What the specification actually establishes (argued)

The soundness direction (§5.1, §7.2, §8.14 "Equivalence and its limits", §8.14.3) substitutes producer derivations at consumer leaves. The result is a finite, well-founded derivation with these properties:
- local witnesses for each rule;
- structural locals (decision 94);
- one positional universe interpretation;
- possibly several valid slot witnesses for one address ("Two valid interfaces or axiom upper bounds for the same address can differ", DESIGN.md:2247).

Soundness of that object follows because the per-rule catalog argument is local. Each rule instance's premises are true in the common interpretation, and each slot fact is sound because the interface it comes from is valid for its address. I tried to break this and could not:
- locals at one level with structurally equal types;
- carried types;
- positional universe parameters without instantiation;
- rank shifting;
- point admissions against imported slots;
- axiom attribution;
- the Nonempty premise, which is not derivable, so it is excluded under R1.

This object is not a single-store certificate. §8.14 says so explicitly (DESIGN.md:2014–2022: "Literal reassembly … requires compatible interfaces or a further representation argument").

### 1.2 Realizing it as one unbounded ordinary batch

Three moves are needed: renaming slots, merging structurally equal rows, and shifting ranks.

- **Same-info cores at one address (always true for axioms, definitions, theorems, opaques and quotients, whose info is fixed by the address).** Rename every piece's slot to the slot used by the admitting piece (or the last consumer).
  - Exact facts do not change, because only admission and block rules read `ax`. I checked every `.ax` read in refcheck: point admissions (`ranked.rs:432–443`), `ctor-field` (`ranked.rs:1265`), the family, direct, nested-publish and quotient code, and `stores.rs`. None of these are judgment, reduction or defeq rules.
  - The declaration core does not change, because the admitting piece keeps its slots and attribute walks.
  - Argued, not written down as a lemma.
- **Locals and duplicate rows.** Merge structurally equal rows and renumber.
  - This is safe because no rule allowed in a judgment batch compares ids negatively. `Contains`, `[x=y]`, `A≠B`, and `Member` inside `Occurs`/`ScopeClear` appear only in block admissions, which are excluded.
  - `Abs` with the `fvb` check cannot leave an unmatched duplicate in an accepted derivation.
  - This agrees with G0 §X.3 and the derivability review §3.1. The quotient lemma itself is still not written in DESIGN.
- **Ranks.** Shift consumers above producers. Unbounded ranks make this free.

### 1.3 Two valid infos at one address: literal splicing fails (argued)

In the current catalog, cores reachable from E can carry *different info* at one address only for nested-block recursors with an equivalent but different universe spelling (DESIGN §8.9, §11.13, decision 52). The K and large-elimination flags are computed, not optional (`has_k = […]` at rules.md:1962, `large = […]` at rules.md:2049), so they do not add a second source.

Fixture described in test terms:
- **Inputs.**
  - Two boundary-free nested admissions of one block, with spellings 1 and 2, give recursor cores R1 and R2 at address r.
  - The producer imports R1 and exports `Red(e, e₁)` via `red-iota`, or `Infer(const r us, LInst(t₁,us))`.
  - The admitting piece imports R2 (it must authenticate r at rank zero) and the judgment, and admits D whose type or value contains e.
- **Expected.** Both pieces replay, and D's core is valid.
- **Splicing outcome.**
  - With both slots kept, the junction cannot connect. Facts are keyed by slot id: `ConstType`, and `RecItem` via `rec_items.contains(&(rec, j, item))` at `ranked.rs:1054`. `defeq-const` requires the same slot (rules.md:1427, 1436). Recursors have no delta rule, and no rule relates two slots that share an address. As far as I found, refcheck has no address-uniqueness check, so two such slots can coexist. I did not inspect K for this.
  - Choosing R2 changes the producer's exact facts (the reduct or type is spelled differently).
  - Choosing R1 changes the consumer's facts. If the two block admissions also carry different valid axiom bounds and the node lies in D's type or value, D's axiom field changes too. That can happen when a dependency theorem was admitted twice with proofs that use different axioms, which is allowed because a theorem's address omits its proof (decision 54).
- **So:** compatible interfaces cannot always be chosen without changing exact facts, rule outcomes or the core. This is a counterexample to literal row splicing.
- **It is not a counterexample to the existence theorem.** Some *other* single batch may exist. It would rebuild one side under the other's spelling and insert DefEq bridges. That needs an unstated lemma covering:
  - `LvlLeq` completeness for the `mk_max`/`mk_imax` identities;
  - congruence DefEq between equivalent spellings;
  - replacing directed `Red` premises by `defeq-red` chains, with no transitivity rule available;
  - stability of zero/positive flags (those flags are complete, so this part holds).
- **Measured incidence:** none. The honest recorder reproduces the kernel's spelling, and the DESIGN text says the Init and Std scans found no such case (DESIGN.md:6995). I did not check that.

**Options for the owner** (the choice is theirs):
- (a) Accept that the equivalence holds for the abstract derivation, and say so where the text currently says "ordinary" (see F1).
- (b) Make typed openings also bind the info digest of each reached slot, so that equal openings imply equal interfaces and splicing becomes possible. This costs extra hashing.
- (c) Canonicalize nested spellings, the open part of decision 52.

### 1.4 The converse for genuine cuts of one recorded proof (argued)

In one recorded batch each address has one slot and one interface. A cut at any of the five kinds reproduces the same core once the planning moves already in §8.14 are applied:
- copy prerequisites and duplicate shared ones;
- separate and pre-publish block admissions, since they cannot be split and cannot share a batch with a boundary;
- publish and import any point declaration whose slot appears in a cut operand. A rank-zero import cannot name an admitted slot, and an export needs the admission strictly below the provider rank, including for syntax-only providers such as `defeq-const`;
- raise ranks consistently.

Exported Check, Infer and Red facts in a genuine derivation satisfy structural support inclusion by the rank induction. No new obstruction found.

**Measured, from test source only (pass status not observed by me):** nine round trips, across `check_and_level_round_trip`, `infer_round_trip`, `reduction_and_equality_round_trip`, `cuts_in_polymorphic_and_theorem_statements` and `imported_proof_check_preserves_axioms_and_needs_value`. They compare the producer's export with the consumer's import, the final declaration cores, and the export root. The cuts are:
- LvlLeq on `leq-imax-l0`;
- Check on `check-sort`;
- Infer on `infer-fvar`;
- Red on `red-zeta`;
- DefEq on `defeq-symm`;
- Check on `check-pi` in `polyId` (lpb 1) and in `idProof`;
- Check on `check-const` in `useAxiom`, which also asserts the axioms are non-empty.

A `red-delta` split is also exercised, by `mixed_order_and_repeated_occurrences`.

## 2. Findings, most important first

**F1 (specification wording, medium). "Ordinary" overstates what substitution gives.**
- DESIGN.md:1461 (§8.11) says substitution "gives the ordinary unsplit derivation". rules.md:2796 (§10) says "the ordinary boundary-free judgment derivation to which the catalog argument applies".
- Both contradict §8.14 (DESIGN.md:2014–2022). What substitution yields is the abstract, address-keyed derivation of §1.1, which may hold two slot witnesses per address.
- Also, the catalog soundness induction is written for single-store derivations. Applying it to the multi-witness object is asserted in one sentence (§8.14.3) rather than stated as a lemma, which the derivability review §3.2 asked for.
- No soundness impact. It does decide what decision 95's "one batch" means.

**F2 (equivalence gap, medium). Section 1.3.** Literal splicing fails for two valid nested-recursor infos at one address. The existence of some other single batch has no written argument. The rename, quotient and rank-shift lemma for the same-info case (§1.2) is also unwritten.

**F3 (test design, medium). The glue tests are literal splicing in one shared id space.**
- `split` (`judgment_boundary.rs:30`) clones the whole certificate. The consumer is the original minus one row (line 64).
- `glue` (line 79) adds back every producer row not already present (line 104), which amounts to the removed row.
- `assert_eq!(check(&glued), check(cert))` therefore shows that replay ignores row order and that legacy and extended spellings agree. It cannot detect:
  - disjoint or renumbered stores;
  - merging of structurally equal rows across pieces;
  - rank shifting;
  - different slots for one address.
- Only `structural_locals_and_carried_types` replays a derivation (a single `check-fvar` row) under different consumer ids.
- The G3 gate "Glue the cutter's pieces back into a certificate" inherits this gap unless the cutter renumbers.
- Suggested fixtures:
  - a positive case with disjoint, renumbered stores and different slot ids for one imported core, glued by a structural map;
  - a documented expected-refusal or out-of-scope case for the R1/R2 situation in §1.3.

**F4 (process, medium). Decision row 95 is in the wrong place.** At `f958955` it sits inside the §8.13 selector-group table (DESIGN.md:1720), and Appendix A (DESIGN.md:8415 onward) has no row 95. Row 94 still mixes the drafter's interpretation into the cell for the owner's words. The live checkout appears to fix both; I did not review that fix.

**F5 (coverage, low). Producer pieces never mention a same-batch admitted slot.** `split`'s producer keeps every row up to the provider rank and drops admitted slots; the fixtures were chosen so that their operands never mention the admitted slot. Rank ordering for admitted slots is covered only by the synthetic `slot_in_carried_type_needs_strictly_prior_admission` test, which checks ranks q−1, q and q+1 with a closed `const` inside a carried type. That test is correct, but real "move the cut or raise ranks" behaviour is unmeasured until G3.

**F6 (coverage, low). At three sites the closed-hash guard itself is not exercised.**
- The open operands at the declaration import and export bindings, and at `red-iota`'s `rhs`, are rejected earlier by `Stores::declaration_expr` (`stores.rs:123–128`; `ranked.rs:1051`).
- So a mutation that removed the closed-mode hash guard at those three sites would go undetected. The `digest`/`bldigest` rows reach the guard directly, and `nested-expand-new`/`template-absent-step` reach the new `fvb==0` guards.
- This is acceptable as defence in depth, but G2's AIR tests should not assume the hash guard was measured at those sites.

**F7 (coverage, low). The two block-exclusion predicates are never tested separately.** Every fixture in `both_boundary_directions_exclude_block_admissions` and `empty_family_and_nested_seals_exclude_judgment_occurrences` triggers the admitted-member-slot predicate, and the family and nested ones also trigger the rule-name predicate. Removing either predicate alone would go undetected. A later test in the live checkout, `seal_without_admitted_slot_data`, appears to address this; I did not review it.

**N1 (nit, carried over).** JSON `"boundary": null` and an explicit empty boundary both decode to the same result. This was dispositioned earlier and is unchanged.

**N2 (behaviour change, correct). K intake now accepts declaration-only extended certificates.**
- `normalize.rs` maps them, in order, onto the legacy lists.
- `validate_widths` runs first (`circuit/lib.rs:176`) and enforces that legacy and extended lists are not both used.
- The test compares imports and exports public values for one certificate and checks that both kinds of judgment occurrence are refused.
- The dispositions sentence "The circuit intake refuses extended boundary certificates" (g1-dispositions.md:24) is now stale.

**N3 (catalog drift guard, correct).** The `judgments` schema is checked against the enum codes, offsets and operand types by `judgment_boundary_catalog_matches_typed_endpoints`. Refcheck does not read the catalog's judgment section and uses `kind as u64` instead.

**N4 (wording, low).** rules.md:1011–1012 at `f958955` says "No `Check` rule has an `Infer` premise". That is true only of direct premises: `check-proj` consumes an Infer through `ProjResult`, which is the very route the Nonempty example uses. The live checkout rewords this line.

## 3. Checked and found correct (by inspection)

- **Support inclusion** (`boundary.rs:207–247`).
  - The keys are open digests `H(27,d; open(A))`, so they are structural, collect variables inside carried types transitively, and agree with decision 94.
  - The check runs only on Check, Infer and Red exports with rank above zero. Imports rely on derivability, as specified.
  - `structural_support_of_conditional_result` tests the rejection.
- **Operand walk** (`digest.rs:85–128`).
  - It runs fresh for each occurrence.
  - It stops at `Address` and checks projection owners and carried types.
  - An `Imported` slot needs an opening. An `Admitted` slot needs `q < rank` and a completed admission. At rank zero it rejects every admitted slot.
- **Exact provider** (`ranked.rs`, `derived_judgment`): rank above zero and the exact (kind, ids, offsets) tuple. A rank-zero import cannot be re-exported.
- **Codec.** Magic prefix; a payload with the prefix but `None` is refused; legacy and extended lists are exclusive at read, write and width validation; no unknown fields are accepted.
- **Hash.**
  - `judgment` accepts only kinds 1–4 with zero offsets, or kind 5.
  - `FVar` is refused outside judgment mode, and `Member` is refused inside it.
  - The Python and Rust vector paths agree in structure.

## 4. Measured versus argued

- **Measured by me:** nothing.
- **Claimed in the repository, not verified:** eleven `judgment_boundary` tests passing at `0390ac4`. The newer measurement claims in §8.14.4 of the live checkout, and its mutation results, are after `f958955` and outside my scope.
- **Argued:** everything in §1, including the counterexample to literal splicing and the reconcilability of same-info cores.
- **Present but not observed running:** every test I cite.

## 5. Limits

- I did not inspect K's AIRs for slot-address uniqueness, or anything owned by G2.
- I did not re-derive the nested-translation rules to confirm which spellings K accepts. §1.3 relies on DESIGN §§8.9 and 11.13 and on decision 52.
- The catalog's completeness for equivalent level spellings is neither proved nor refuted here.
- The lean4lean metatheory (the lemmas that depend on `sorryAx`) is assumed throughout, as in the earlier reviews.
- The conditional Nonempty replay fixture and the regression runs are still with the implementer at `f958955`, so I make no claim about them.
