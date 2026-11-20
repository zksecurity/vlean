# Independent review of S2 (greedy admission batches), checkout `fe2e412`

**Scope:** the 21 commits `10b23e0..fe2e412`, on top of `345b4ed`.
**Reviewer:** independent of the S2 worker and of the worker's pair reviewers. Same model family (Claude Opus 5.5).
**Method:** read-only. I read DESIGN §7.8, §10.14 (planner parts) and §10.19, the S2 report, the S1 review, the full diff of `crates` and `docs/rules.md`, and the code paths around it. I ran no cargo command and no prover. I used small Python computations, including the repository's standalone Poseidon2 implementation `crates/vlean-hash/vectors/check.py`, to recompute the published tree roots and openings.

## Summary

- **I found no way for an invalid statement to be accepted.** I found no way for a proof containing several inductive blocks to export an entry that would not be valid.
  - Inductive and nested facts are keyed by the block array, or by contexts containing it, so two blocks in one proof cannot exchange facts.
  - Every container premise I traced is ranked.
  - No inductive or nested AIR has per-proof state. Only `boundary.rs` and `air.rs` use first-row, last-row or public-value constraints.
- **The circuit change does not touch the constraint system.** It only changes which rows the CPU witness gives provider counts to.
- **The reference-checker change only removes a false rejection.** The seeded claims come from rows that ranked replay still validates.
- **The published S2 theorem root recomputes exactly**, and so does the empty before root. The three openings fold to the published after root with the stated paths. I did this with an implementation separate from the Rust code.
- **The arithmetic I rechecked is correct:** the timing model, the full-`Init` table, the memory reserve figures and the F1 recursor figures.
- **All findings are low severity or informational.** They concern test coverage and records.

## Findings, ranked by severity

### F1 (low, test coverage): the RoseBox regression is shown accepted by the reference checker, but not by K

**Where:** `crates/vlean-refcheck/tests/nested.rs:483-490` and `crates/vlean-refcheck/src/lib.rs:198-202`.

**What I saw:**
- The new test shows that `vlean-refcheck` now accepts a certificate in which the ordinary family `RoseBox` hashes the type of the earlier nested `Rose`.
- No test in the diff proves or constraint-checks that certificate in K. The three mixed K fixtures in `crates/vlean-plan/src/select/mixed_tests.rs` are `NestedVector+RankedRose`, `Repeated+Rose` and `LeftContainer+LeftNested+Rose+Rose.isLeaf`. None of them is a plain family whose constructor mentions an earlier nested type.
- There is also no must-reject partner for the new seeding order. That partner would be the RoseBox certificate with the nested seal or publication rows removed, checking that the early-seeded address claim is still required to be published.

**Why it matters:** the reference checker must accept exactly what K accepts. This test shows only the reference-checker side, so the claim "as K does" rests on reading the code.

**My reading of the code:** the change does not widen acceptance.
- `seed_publication` takes its inputs (root, arrays, segments) from the `nested-spec-root`, `nested-map-seal` and `nested-spec-member` rows. All of these are validated later in ranked replay.
- The only thing that moved is that the family-hash pre-pass now sees these addresses. Previously `combine(Address)` fell back to `declaration_hash` for an unseeded inductive slot and rejected.
- A forward use by the family is still stopped by the ranked `ConstType` premise of its typing rows.

**Suggested fix:** add a K fixture (or at least a local AIR check) for RoseBox, plus the "seal removed" must-reject variant.

**Confidence:** high that the test gap exists; moderate to high that no divergence exists.

### F2 (low, records): the key-pin and test-suite claims have no committed artifact

**Where:** DESIGN §10.19, last paragraph; the report's "Final acceptance" section.

**What I saw:**
- "Regenerated K, L, J0 and J cache/pre-hash pairs equal the four pairs in section 10.18" and "423 tests … one ignored" are stated only.
- `docs/reports/s1-keys.json` is unchanged, and S2 commits no key record or test log.

**Why it matters:** a reader cannot check either claim from the record.

**From the code:** the constraint system is unchanged (see item 2 below), which supports the equal-pins claim.

**Confidence:** confirmed that no artifact exists.

### F3 (low, records): DESIGN §10.19 presents the prefix predictions without saying they are in-sample

**Where:** DESIGN §10.19, the "Full `Init` projection" paragraph: "predicted … 50.49 pipeline minutes against 50.77 measured … 2.09 minutes against 2.08".

**What I saw:**
- The timing coefficients were fitted on these same two runs. For example, K = 34.5 + 0.0030V reproduces the calibration K jobs to within about 0.6 s, and the planning and certificate terms reproduce the 35-unit and 3,450-unit stages.
- The report says "These are in-sample comparisons". §10.19 does not.
- The full-`Init` estimate uses static imports, which undercount: 5,263 against 7,250 in the 3,450 prefix, or 27 % fewer. The L term depends on import path rows, so the 12.26 h figure probably underestimates L. §10.19 does say that implicit edges are omitted.

**Suggested fix:** add "in-sample" to §10.19.

**Confidence:** confirmed.

### F4 (low, records): the account of the theorem-run certificates does not add up to 20

**Where:** report, "Theorem-bearing strict run": "The original 224,918-rule certificate proved and verified … on retry. The remaining 18 certificates passed local AIR constraint checks before the fresh timing run."

**What I saw:**
- 1 + 18 accounts for 19 of the 20 batches.
- Presumably batch 0 had already proved in the pilot before batch 1 failed, but the text does not say so.
- This does not affect the publication: the cold run regenerated all 80 artifacts, and I recomputed the published roots (item 6 below).

**Confidence:** confirmed that the wording is ambiguous.

### F5 (informational): the CPU witness filler relies on two implicit invariants

**Where:** `crates/vlean-circuit/src/air.rs:235-240` and `:701-708`.

**Invariant 1:** `enabled_on` panics on a provider gate that reads a next-row or public cell.
- I found no such gate among the 45 non-test `provide(` call sites. Next-row values are copied into local `NextRow` columns.
- A future gate of that kind would make an honest witness panic. It would not cause unsoundness.

**Invariant 2:** `Spec::provider_enabled` assumes `row[0]` is the valid column.
- This holds because `Spec::new` pushes `valid` first.

Both invariants are worth one assertion each at spec construction.

### F6 (informational): the link zero-import must-reject case matches only the AIR name

**Where:** `crates/vlean-link/src/tests/negative/local.rs:34-45`.

**What I saw:**
- The case does test what its name says. It perturbs the first import row's accumulator of a zero-import batch to H(87, 0) and to the all-zero digest, and requires `ImportAir` to reject. The unperturbed row is the positive control.
- `rejected(..., "ImportAir")` does not identify which constraint failed. Another `ImportAir` constraint touching `acc` could also be what rejects.

**Confidence:** high that the case is adequate as a resolution of the earlier S1 finding F4.

### F7 (informational): `--failed-unit` is matched by display name

**Where:** `crates/vlean-plan/src/pipeline.rs:243-250` and `select.rs:145-151`.

**What I saw:**
- The new recovery message tells the operator to use `--failed-unit <display name>`.
- `Coverage::fail` marks every record with that display name. Scan records otherwise distinguish units with the same display spelling by index.
- In strict mode this can exclude extra units and their dependents. That is over-exclusion, not unsoundness, and the behaviour existed before S2.

## Item-by-item results

### 1. Several inductive blocks in one kernel proof

**Facts are keyed by block.**
- The staged family facts all carry `block`, the ordered type array: `AdmissionSpan(block,first,q)`, `FamilyType(block,…)`, `FamilyChain(block,r,j)`, `BlockDone(block,first,q,…)` and `FamilySeal(block,…)`.
- The nested facts carry `N` or `C`, which contain `block`, `shadows`, `templates` and others. `C` also contains `first` and `q`.
- The fixed-multiplicity publication chains (`provide_once` in `rule/nested/publish.rs`) are keyed by `C`.
- Two distinct blocks have distinct type arrays and disjoint spans, so their keys cannot coincide. A second admission of the same block would need a second admitted role for the same slot, which slot uniqueness rejects.

**Ranks.**
- `nested-site-replace` requires `IndData(c) @<r` and `Member(c, block) = 0`.
- `nested-copy-type` and `nested-copy-ctor` require `ConstType(c|k) @<r` alongside the unranked hash-opening fact `BlockType(root,…)`. A shared block-type opening therefore cannot carry a later-admitted container into an earlier site.
- Spans are strictly disjoint and nothing else is admitted inside a staged interval. A container block's facts are therefore usable only by rows ranked above its seal, or above its `first` for provisional type facts, which still require the same completion.
- A block's own types are excluded as containers by `Member(c, block) = 0`.
- I did not trace every recursor and iota rule (`RecItem`) individually. I relied on the catalogue's general rule that judgment premises are strictly ranked.

**Private shadows.**
- Each expansion gets fresh names. The emitter truncates `env.names` only after the whole batch, so two expansions in one batch receive disjoint names.
- The reference checker's `nested_names` is keyed by `(block, name)`. `seed_nested_member` rejects a slot seeded twice.
- One expansion naming another expansion's private block as its `shadows` would need the translation and restoration checks to match that block. If they did match, the restored recursor would still be the recursor of a valid translation. I did not trace this case fully.

**Per-proof state:** I found none in the inductive or nested AIRs. A grep for `Row::First`, `Row::Last` and `.public(` finds them only in `boundary.rs` and `air.rs`, and `boundary.rs` has no block-specific state.

**Conclusion:** I found no way for a proof with several blocks to export an invalid entry. The forward-rank must-reject case (`tests/nested.rs:346-369`) lowers the site's conclusion rank below its container premise's rank, which is equivalent to a forward container. It checks the reference checker's message and the specific unbalanced 16-bit range bus in K.

### 2. Circuit source changes

**The constraint system is unchanged.**
- `witness_gate` is set only in `Spec::provide`, from the same `active` expression that still feeds `self.eq(c(1) - active, mult, c(0))`.
- It is read only by `provider_enabled`, which `witness.rs:1242-1248` calls from `assign_multiplicities`.
- It does not appear in `eval`, the symbolic constraints, the interaction messages or the counts.
- `GroupInteraction` carries the gate the same way, mapped by `on_member`. Group interaction order and count are unchanged.
- **Confirmed.**

**Effect on honest proofs.** The new filler is strictly more selective: valid flag or member selector, and the provider's own gate equal to 1. Any row it skips could not legally carry a nonzero count, because of `(1 − active)·mult = 0`. An honest proof fails only if a requested message's sole provider row has gate 1 but `valid = 0`. That row would be a mis-encoded live row, not padding. The first two AIRs (`checked_sub(2)` gives `None`) remain always eligible.

**Masking.** The filler cannot mask a missing lookup, because verification is unchanged and a missing provider still unbalances the LogUp sum. It unmasked the opposite case instead:
- Three must-reject tests had passed through a constraint violation that the old filler created.
- `proving.rs` now keeps `bind_value` enabled for the incorrect-address case and expects `LookupSum` for the missing value binding.
- `quotient.rs` now expects the `ConstType` bus.

All three now reject for the reason their names state.

### 3. Reference checker

This item is covered under F1. The change is a pure reordering that lets the family pre-pass see the nested addresses. I see no path by which it accepts something K rejects. The opposite divergence, a false rejection, is what it fixed. A K-side test of the fixture is missing.

### 4. Emitter

**Batch construction.** `emit_batch` takes the boundary into a `Batch`, admits each unit in the given order and materializes once.

**Restoration on success and error.** In both cases it restores `*boundary`, removes the constants and boundary entries of every name created during the batch (the private shadows), truncates `names` and rolls the store back to the checkpoint. `Source::emit` withholds every selected unit's members from `env` beforehand and reinstates them afterwards, whether emission succeeded or failed.

**Exports equal the plan's public members**, checked at three points:
- **Planning:** `checked_boundary` checks the replayed exports against `members(d)` (types, constructors, recursors) in unit order, using `check_exports`.
- **Certificate worker:** it checks the manifest against whole units, even when reusing a cached certificate.
- **Certificate check:** `check_cert` requires the certificate's export root and import sequence to equal the planned ones.

These three checks together force the exports to be exactly the listed public members.

### 5. Planner and pipeline

**Readiness and preference.**
- `pack` counts distinct in-selection providers and keeps `ready` and `preferred` as `BTreeSet` positions.
- Units released by the current batch are tried first. Then the earliest ready unit that fits is taken, which also implements the smaller-unit rule.
- The batch closes when nothing fits. A cycle is reported.

**Determinism:** HashMap and HashSet are used only for lookups, and every output order comes from a Vec or a BTreeSet.

**Strict propagation:**
- In export order, a unit is marked "dependency" if a syntactic dependency or a singleton-replay import is not yet available.
- Excluded units are never added to `available`.
- In replay, every group's imports must be in `before`, which contains only base cores, assumptions and accepted outputs.

**Assume mode:** it retains only the assumptions that are actually imported, in unit order.

**Replay and bisection:**
- On any error a group is split in admission order and the first half is visited first. Singletons reuse their precomputed result, which already passed `check_shape`.
- A singleton failure aborts the plan. It cannot silently drop the unit.

**Budget:**
- I recomputed the cell cap: 79,953,920 = 8,540 × 2²⁰ / 112.
- The oversized fit projects to 16,679 MiB.
- Calibration batches 0 and 1 project to 9,339 and 8,193 MiB. The largest theorem-run batch projects to 9,393 MiB.
- The K worker checks actual cells before every fresh proof.

**Resume:** reuse is keyed by statement and revalidated on reuse.

**Plan versus verifier:**
- A plan that claims an entry no batch exports changes the manifest's after root. The final proof's after root is computed by L from K's export root, so verification fails.
- A batch whose import is not an earlier export cannot be linked, because L opens each import to the before root.
- These guarantees rest on L and the verifier, which S2 did not change and I did not re-review.

### 6. Tests and records

**Must-reject cases.** All of them test what their names say. The partial-public-block case tests the planner's own boundary check, consistent with "enforced at the plan boundary only". See F6 for the link case.

**Arithmetic I checked:**
- **Default full-`Init` estimate (from `estimates.json`):** 35,141.8 s = 9.76 h proof-only. 44,152.8 s = 12.26 h in total, of which planning is 1.008 h and the pipeline 11.26 h. The stage hours are correct, and the join total is consistent with 131 binary J0, one unary J0 and 131 binary J.
- **135k with the S2 reserve:** 16.23 h and 19.74 h.
- **Import differences:** 204, 156, 70 and 1,221.
- **35-unit prefix:** 125.33 s, or 2.09 min, against a measured 124.86 s, or 2.08 min.
- **3,450-unit prefix:** 50.49 min predicted against 50.77 min measured. The K, L and J workers took 2,623.49 s = 43.72 min.
- **Baseline comparison:** 1,913.6 / 124.86 = 15.3×.
- **Jobs:** 5 and 80.

**Thread counts and estimates.**
- Thread counts are stated consistently: eight threads for S2 and 16 for the baseline.
- Estimates are labelled as estimates.

**Theorem checks.** I recomputed the following with `check.py`'s Poseidon2:
- **Roots:** all 3,911 leaves and the canonical batch and library trees reproduce the after root `[1495995775,…]`, and `obj(84)` reproduces the empty before root.
- **Openings:** each opening's address and axiom set match its manifest entry. Each path folds to the after root.
- **Paths:** the directions `RLRRLLRLLRLLL`, `LRLLLLLLLLR` and `LLLLLRRR` follow from the canonical split, with batch sizes 185, 189 and 24 out of 20 batches.
- **Results:** each result has `conditional: false`, `before_basis: "empty"`, an empty allowlist and no assumptions.
- **Outside request:** `Int.mul_add` is absent from the manifest and is rejected at "theorem address".
- **35-unit publication:** its manifest has one batch of 70 entries, and its root check uses the empty before root.
- **Not recomputed:** the `info` digests from the export, and the STARK proofs themselves.

**Resolutions of the S1 review findings:**
- **F1:** log₂(N/h) = 106.26. With √M for M = 2¹⁶ and M = 2²⁸ it gives 98.26 and 92.26. All three figures now appear in `docs/hashing.md` §2, DESIGN §7.4 and question 20. Appendix A row 87 records the owner's confirmation with those values. The source column still quotes only the original words.
- **F2:** the `adm-nested-block` revision row is now a hash-premise comparison.
- **F3:** §7.1 now uses `compress` and defines it as the truncated permutation P.
- **F4:** see F6 above.
- **F5:** §10.18 states the status of proofs pinned to the v2 keys.
- **F6:** the earlier exchanges are relabelled as pair reviews, and the independent review is linked.
- All six resolutions are accurate.

## Confirmed findings and suspicions

- **Confirmed:** F2, F3, F4 and F7, plus the test gap described in F1.
- **Suspicion:** in F1, the absence of a K-side divergence rests on my reading of the code, not on a run.
- **Rejected suspicions:** I checked and found no reuse of private shadows across expansions, no forward container use through a block-type opening, and no global AIR state.

## What I did not review

- The L, J0 and J circuits and the native verifier, beyond their role in item 5. S2 changes only a link test there.
- Every nested-publication and recursor AIR, rule by rule.
- `measurements.json`, beyond the figures cited.
- Recomputation of entry `info` digests from the export.
- Whether the 423-test run, the key regeneration and the STARK proofs succeed. I ran nothing.
- The coverage tool and `emit_unit` callers other than the planner.
