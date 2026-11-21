# G3 independent verification

**Verdict: G3 accepted with required changes.** The required changes are about tests and wording. I found no soundness defect in the trusted verifier, the kernel circuit (K) or the reference checker.

Reviewed: frozen worktree at `c377fb6`, range `aef7c59..c377fb6` (36 commits). Builds used a private `CARGO_TARGET_DIR` with `-j 6` and the default test profile; there were no release builds and no proofs. Every temporary source edit was reverted (`git status` clean apart from the deleted target directory).

## Summary

- **Strict verifier.** `crates/vlean-verify/src/publication.rs` decides what counts as a declaration from authenticated data. Every leaf of the policy root must be the leaf of an `(address, info)` that the verifier recomputes from a declaration in the consumer's own export. The plan's labels play no part. The display name is only a lookup hint and every candidate is tried. A judgment leaf has its own domain-separated address and info (`ADDR_FACT`/`INFO_FACT`) and cannot pass this check short of a hash collision. The before root must be E, so no assumed judgment can enter. In a recomputed before policy (`AcceptedNode`) there is no way to write a judgment at all.
- **Support-check removal.** It is complete and self-consistent across K, replay, witness, tests and documents. The three new probe tests are real: each fails for the stated reason once its constraint is removed. I removed four more constraints myself. Three are caught by a behavioural test for the right reason. The fourth (M5) is caught only by the inventory fingerprint, because the expression store already implies it (nit N1).
- **Cutter tests.** The glue is independent of the cutter's bookkeeping. However, the committed property test is close to trivial. Of 72 cases (24 certificates × 3 budgets), 71 produce two pieces and 1 produces three. Every boundary is a single `Check`. All 24 inputs are definitions or opaques, with no theorem. Real DefEq and Red cuts exist only in the uncommitted 3400 recording.
- **Claims.** All numbers I spot-checked against the records match. Nothing is called proved that was only replayed. The one apparent failure in my run was environmental (pre-existing fixture path).

## Findings

### Soundness (trusted verifier, circuit, reference checker)

None.

### Required changes: tests

**T1. The 24-certificate property test exercises almost only trivial splits.** `crates/vlean-plan/src/cut.rs:396` (`saved_init_piece_reassembly`).
- I measured it with a temporary test that runs the same `split_measured` calls.
  - Pieces: 71 cases split into 2, one (`55600.bin` at 22 rows) into 3.
  - Boundaries: every one is a single `Check` export with one judgment import. There is no Infer, Red, DefEq or LvlLeq boundary.
  - Open operands (fvb > 0) appear in 11 of 72 cases, all at the tighter budgets. Operands mentioning universe parameters appear in 12.
  - Provider rank is above 1 in 69 cases. One imported address has different slot ids across pieces in all 72; this is automatic after the per-piece repack.
  - Admissions: 23 `adm-def` and 1 `adm-opaque`. There is no `adm-thm`.
- The ROADMAP gate shapes that are covered:
  - a definition and a polymorphic statement cut: PhaseA `polyId` "t", `cut.rs:491`;
  - a theorem statement cut: `idProof` "t";
  - a value cut whose imported Check region uses an axiom, with the final axiom set checked and different slot ids asserted: `useAxiom` "v";
  - an open `Red` from a recorded derivation: EtaDomain `red-app`;
  - a quotient admission;
  - same-core-per-address agreement firing: `cut.rs:551`;
  - mutually assuming pieces refused from E: `cut.rs:572`, planner level only;
  - mismatched and missing Link openings, an interrupted and resumed job with a stale certificate, a leftover or relabelled judgment leaf, and a conditional policy with judgment labels: `tests/workflow.rs` `judgment_split_e2e`, ignored, record in `target/g-run/g3/e2e-final.log`.
- Missing from committed tests:
  - a DefEq cut from a real recorded derivation;
  - any Infer cut;
  - any LvlLeq cut from a recording (LvlLeq is synthetic only);
  - a cut inside a theorem value from Init;
  - any multi-piece chain with more than two judgment imports.
- When I re-cut the two uncommitted mid-sized recordings (`target/g-run/g1/init-544/{3100,3400}.bin`) they did contain DefEq and Red boundaries. For example, 3400 at 726 rows has a `Red@13` export and a consumer importing `[Red, DefEq×4]`, and at the memory budget it cuts at a `DefEq@72`. That evidence exists only in an example run.
- **Smallest fix:**
  1. Commit `3400.bin` (624 KB), or a smaller recording with a DefEq/Red cut, under `tests/data/judgment-cuts/`. Run it at its 726-row budget with glue-back and the core comparison.
  2. Add a forced-kind variant that selects the first provider of each kind (Infer, Red, DefEq, LvlLeq) present in the corpus, and assert each kind occurs at least once.
  3. Make the test assert the counts above (at least one case with three or more pieces, open operands, and a theorem) so it cannot silently become trivial.

**T2. No production K or Link proof covers a piece that imports both a declaration and a judgment.** `crates/vlean-plan/tests/workflow.rs:364`.
- `idProof` has no declaration imports: every piece in `phase-a-workflow-852201-0/plan.json` has an empty declaration-import list. The adjacent run's `baseP` and `propAlias` are not dependencies of `idProof`.
- So the binding "every declaration a judgment import's operands reach is imported at rank 0 and opened by Link" is covered only by replay and the AIR debugger (`useAxiom` "v"), never through a real K proof and Link.
- **Smallest fix:** add `useAxiom` to the ignored e2e with `--name baseProof --name useAxiom` at a row budget that forces a value cut, strictly verify it, and check its axiom bound. Alternatively, make this the first item of the G4 demo.

### Nits

**N1. One open-hash constraint is implied by the store and so cannot be pinned by a behavioural test.** `crates/vlean-circuit/src/judgment.rs:24`.
- The constraint is `s.eq(node.fvb, 0)` for BVAR, SORT, NAT and STR rows.
- The expression store already forces fvb = 0 for these kinds (`store.rs` `attributes(..., [x+1, 0, 0, 0])`, `[0, 0, lpb, 0]`, all zeros).
- Removing it (M5) fails only `judgment_boundary_inventory_fingerprint`.
- Not a soundness issue. Either mark it as implied in §8.14.5, or note that the behaviour table's "named rejected trace" for this equation is trace evidence, not removal evidence. The table's own caveat already says so in general.

**N2. A pre-existing `vlean-verify` test fails outside the main checkout.** `crates/vlean-verify/src/export.rs:659` (`pinned_init_address_and_info`).
- It opens `../../target/c3-native-init.ndjson`, so it fails in any fresh worktree with "No such file or directory".
- It passed with `VLEAN_INIT_EXPORT=/root/vlean/target/c3-native-init.ndjson`.
- The claimed "30 passed" therefore depends on the main checkout's `target/`.
- Fix: skip with a printed note when the file is absent, or mark it ignored.

**N3. Assume mode never splits.** `crates/vlean-plan/src/select.rs:847`.
- A unit that could be split is cut only when all its imports are already available. In Assume mode an over-budget unit with a missing dependency becomes a "dependency" assumption instead of being split around assumed imports.
- This is a completeness limitation only. Document it in §10.22, or allow it in Assume mode.

**N4. The ordinary planner now does more work for every candidate batch.**
- `checked_boundary` measures actual padded cells for every candidate (one keygen per Source plus traces per probe). Before G3 it did so only above half the memory budget.
- This is intended (commit a932852). Byte identity was shown only for the 65-row PhaseA plan, and 10.22 words it that narrowly.
- Planning-time cost at Init scale is unmeasured; worth recording as a G4 input.

### Wording

**W1. Appendix A row 98's attribution column lacks the "awaiting owner" marker.** It reads "Coordinator, 2026-11-21". Rows 96 and 97 say "…, awaiting owner acknowledgment/confirmation". Row 98's text says "Report this decision to the owner for acknowledgment", which is correct in substance. Use "Coordinator, awaiting owner acknowledgment, 2026-11-21" for consistency. Row 97 is attributed correctly ("Implementation choice by the G2 worker, awaiting owner confirmation").

**W2. The dispositions compare §7.3 with the wrong commit.** `g3-dispositions.md` compares §7.3 with `aef7c59`, but the gate names `3c49b83`. I checked `3c49b83` as well: the section is byte-identical (34 lines).

## Mutation results

Each mutation was applied to `crates/vlean-circuit/src/judgment.rs`, followed by `cargo test -p vlean-circuit judgment_boundary`, and then reverted. The inventory fingerprint test fails for every mutation by design. The table lists the behavioural test that also fails and why.

| # | Removed or changed | Behavioural test that fails | Reason |
|---|---|---|---|
| M1 (probe) | `s.lt(0, rank)` on judgment export | `judgment_boundary_lvlleq_export_rank_must_be_positive` | `expect_err`: debugger accepted the rank-0 LvlLeq re-export trace |
| M2 (probe) | `s.le(owner.rank, bound)` at CONST/PROJ | `judgment_boundary_local_slot_rejected_with_zero_bounds` | debugger accepted the all-zero-bounds trace |
| M3 (probe) | `s.eq(e.lbr, 0)` on opening operands | `judgment_boundary_loose_check_import`; `loose_export_and_out_of_scope_carried_type` | import: debugger accepted; export: `judgment-export-1` no longer the failing AIR |
| M4 | `s.le(rank, bound)` in `operand` | `slot_in_carried_type_needs_strictly_prior_admission` | "expected an unbalanced Range": rank imbalance gone |
| M5 | `s.eq(node.fvb, 0)` at closed-leaf open-hash rows | none (fingerprint only) | implied by the expression store (N1) |
| M6 | `lookup(BatchMode, [1])` on openings | `judgment_boundary_rebuilt_openings` | "mode: missing BatchMode lookup" |
| M7 | fvar level `x` dropped from the `EXPR_FVAR` digest | `infer_round_trip`, `structural_locals_and_carried_types`, `carried_type_through_a_second_local`, `plain_and_block_relative_digest_uses_exclude_free_variables`, `open_hash_cost` | honest witness and native digests disagree ("lookup messages are missing a provider") |

## What I ran (output tails)

- `cargo test -p vlean-hash -p vlean-cert -p vlean-refcheck` — 98 passed (10+10+6+2+3+17+3+46+1), 0 failed, 37 s.
- `cargo test -p vlean-circuit judgment_boundary` — `test result: ok. 42 passed; 0 failed; 1 ignored; 0 measured; 133 filtered out; finished in 46.12s`.
- `cargo test -p vlean-verify -p vlean-plan`:
  - plan lib `ok. 22 passed … finished in 142.89s`;
  - workflow `ok. 1 passed; 0 failed; 1 ignored … finished in 443.28s`;
  - verify `FAILED. 6 passed; 1 failed` (`pinned_init_address_and_info`, missing fixture, N2).
  - Rerun with `VLEAN_INIT_EXPORT=/root/vlean/target/c3-native-init.ndjson`: `ok. 7 passed; 0 failed … 50.09s`.
  - Total 30 passed and 1 ignored, matching the claim.
- The seven circuit mutations above, about 3.5 minutes each.
- Temporary statistics test over the 24 saved certificates at the three test budgets: T1 numbers; `TOTALS {"cases": 72, "cases_diff_slots": 72, "cases_open": 11, "cases_poly": 12, "cases_rank_gt1": 69, "cases_with_Check": 72, "pieces=2": 71, "pieces=3": 1}`.
- Temporary re-cut of 3100 and 3400 at both budgets with production-key traces (no proofs):
  - every piece's rule rows and padded cells equal the 10.22 tables;
  - per-piece kinds, declaration imports and store sizes are used under Cost below.

## Checked and found correct

- **Strict publication path.** `verify_publication` requires an empty policy before list and `Before::Empty`. It recomputes the whole layout (before, subtrees, batches, after and library_base) and requires every `Entry` to match the interpreted address and info of an export declaration. References are restricted by position (subtrees only in before and base, batches only in after). It requires exactly one expansion per referenced digest, and the root must equal the policy root, which `verify_root` authenticates from E.
- **Non-strict and conditional statements.** The assumption tree contains only export-interpreted declaration triples, because `AcceptedNode` has no judgment variant and `deny_unknown_fields` is set. So a conditional result rests only on named declarations. Judgment leaves in a non-strict root are facts K exported and Link authenticated, never premises.
- **No route to a judgment-free root that skips a Link opening.** A Link opens every K import occurrence, judgments included, against its before root; the import fold covers judgment imports (G2 buses `JudgmentImport`, `provide_once`). Rearrange only rebuilds from opened subtrees of its input. A before root of E admits no judgment that some K did not export.
- **Domain separation.** A judgment's address and info use `ADDR_FACT`/`INFO_FACT`, distinct from every declaration tag, and `leaf`/`node`/`empty` are tagged.
- **Display-name resolution.** Spelling collisions only enlarge the candidate list, and a malformed prefix index errors before the display lookup.
- **Support removal is complete in every place it lived:**
  - circuit: `operand` record width 10→9, singleton and union lookups gone, the `support`/`singleton` inputs gone;
  - witness: `support_sets`/`intern_support` gone, and AXSET rows for axioms are unaffected;
  - replay: `judgment_operand` support argument and the subset check gone, and slot authentication in the traversal is retained;
  - tests: the probe offsets moved from `[2..]` to `[1..]`;
  - documents: §12 item 10 and `rules.md` §4/§10 updated.
- **Support removal is sound.** Under the catalog, `Check` is the inferred type (conversion happens at use sites), so `support(T) ⊆ support(e)` holds for derivable facts. K and replay were changed together; the conditional fixture now accepts in both, and the parity tests pass.
- **Glue independence.** The glue reads only piece certificates. It re-replays them, finds providers by refcheck-computed core digests and consumer uses through `observe_piece`. It merges by structure, rewires ranks, replays the assembled certificate, and the planner compares all three fields with the recording and the importer (`select.rs:851-864`). A wrong cutter can only make glue fail, never hide a mismatch.
- **Observer.** The replay hooks are passive, and the guard resets the thread-local state on unwind.
- **Planner invariants:**
  - a split unit is only a `Declaration::Simple`, sits alone in its logical batch (`pieces.rs` "piece admission shares logical batch"), and K excludes blocks;
  - declaration imports follow the store closure of operands and carried types (`stores.rs`);
  - `check_import_agreement` runs at the end of the cutter and in glue, and fires in a test;
  - the prune's final root must equal the logical A (`jobs.last == batch.after`), so every temporary leaf is dropped;
  - `validate_plan` rechecks Link paths and prune witnesses;
  - resume keys are `compress(import_chain, export_tree)` from the planned payloads, and the stale-certificate swap was exercised.
- **Claims against records:**
  - 10.22 per-piece rows and cells match `target/g-run/g3/{3100,3400}-{memory,bridges}.json` and my re-cut;
  - `phase-a-workflow-852201-0/jobs.log` shows 4 K, 4 Link, 4 Join (3 Replace, 1 Rearrange) and one prune fit with 1 item, 3 path rows and 231 cells;
  - `cli-strict.log` and `cli-default.log` both show `conditional:false, before_basis:empty, axiom_bound:[]` at the stated root;
  - the mid-sized Init cuts are stated as replayed and debugged with their largest piece proved, not linked.
- **Appendix A and §7.3.** §7.3 is byte-identical to `3c49b83`. Rows 73, 76 and 78–81 are not marked resolved. No user row changed in G3 (only rows 97 and 98 were edited).

## Could not check

- Release-only and production-proof claims: the e2e runs, the 525-test workspace run, the K proofs of the largest pieces, key pins and the 15 M-cell Rearrange contexts. I checked them only against their logs.
- Native corpus byte identity (1,022 Std / 544 Init results). I did not rerun it.
- The 18 GiB `scratch-build-artifacts` and the snapshot directories were not inspected.

## Cost (advice for G4, not a finding)

Where the overhead goes, from the per-piece records and my re-cut:

- **Openings and open hashing are negligible.** At most 0.1 % and about 2–3 % of piece cells respectively.
- **Poseidon2 padding is the largest single term.**
  - 3100 at the memory budget: 1,232,896 Poseidon cells across pieces against 308,224 unsplit, which is 0.92 M of the 1.64 M extra cells.
  - 3400 at 726 rows: 3.24 M against 0.62 M.
  - The table pads to a power of two, and the last piece alone often matches or exceeds the unsplit table. 3100 piece 2 needs 616,448 cells against 308,224 unsplit: its closed digest work equals the unsplit (32,052) plus open hashing of imported operands, which crosses a power-of-two boundary.
- **Fixed per-K tables are the second term.** About 133 k cells per K regardless of size (each idProof piece is about 140–155 k). Nine or ten pieces add about 1.2–1.3 M.
- **Re-interned stores and repeated declaration interfaces drive the rest.**
  - The expression rows summed over pieces are 2,367 for 3100 at the memory budget (1.48×), 3,582 for 3100 at quarter rows (2.24×) and 4,461 for 3400 at quarter rows (2.46×), against 1,602 and 1,810 unsplit.
  - Every piece re-hashes the interfaces of the declarations it reaches. 3400's last pieces import 68 declarations each, and piece 9 has 133 rule rows but 1.10 M cells.
  - The admitting piece always keeps the complete type and value, so its cost is close to the unsplit hashing floor.

The two cut-selection changes that would help most:

1. **Score candidates by the total padded cost they cause, including the consumer.** The current score is rows saved per cell of the candidate alone. Use instead the change in total cells: cost(candidate) plus the new cost of the remaining admission piece, minus its old cost. Include the power-of-two step of Poseidon2 and the other tables. This would avoid cuts that push the admitting piece over a padding boundary (3100 piece 2) and cheap but tiny producers (90–134 rows at about 263 k cells each).
2. **Fill each piece towards the budget and prefer cones with small store closures and few declaration imports.** Choose fewer, larger producers, and penalise each candidate by the store rows and imported interfaces it shares with the rest of the derivation. That amortises the roughly 133 k fixed cells per K and avoids re-interning large subterms and re-hashing interfaces in every piece. The memory-bound runs, at 2–3 pieces, already show the effect: 1.43× and 2.28×, against about 4.2× at 9–10 pieces.
