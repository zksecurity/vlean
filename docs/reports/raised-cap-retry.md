# Raised-cap retry of the capped `Init` units

Commit `5ebea3f`, export SHA-256 `93b61a43…0ba` (58,547 units, 59,979 declarations). All 4,257 units that were capped in the combined S1 records were retried under the current (v3) recorder. Run on 2026-11-20 from 16:22 to 17:19 UTC. The machine-readable record is [raised-cap-retry.json](raised-cap-retry.json). Scripts and the compressed unit records (`units.tar.gz`, 0.4 MB) are in [raised-cap-retry/](raised-cap-retry/).

## Summary

- **Retried units.** All 4,257 capped units were retried at provable caps (300,000 live rows).
  - 2,827 now pass within the 250,000-row batch budget.
  - 22 pass but are larger than the budget, at 250,111 to 831,820 rows.
  - 1,408 are still capped. Of these, 1,229 hit the 20 s wall cap of pass 1c, so their size is unknown.
  - **None were rejected and none failed for another reason.** No `recorder-defect`, `replay-reject`, `kernel-reject`, `uncovered` or `not-attempted` record exists in any pass.
- **New strict plan** at the default budget (250,000 rows, 10,240 MiB), from `vlean-plan estimate --strict`:

  | Plan | Batches | Declarations covered | Estimated hours |
  |---|---:|---:|---:|
  | Before | 263 | 37,397 | 12.26 |
  | After | 1,369 | 49,058 (+11,661) | 63.45 |

  The plan grows about fivefold because most of the newly admitted units are large (median 79,187 rows). Exclusions fall from 22,582 to 10,921.
- **Remaining blockers.** Of the 1,430 remaining blocking units, the worst one alone frees 487 declarations, and unblocking the top 30 would bring coverage to 50,431. The remaining 9,491 dependency exclusions are spread across many blockers. 1,289 blockers are wall-capped. If every wall-capped unit fit the budget, coverage would reach 53,631 (an inferred upper bound).
- **Redundancy.** Within one declaration it is small: 0.9 to 1.5% of rows for nine of the ten largest successful units, but 32.4% for `Lean.Grind.Ring.OfSemiring.mul_helper`. Across the units of a packed batch it is large: 36.7% and 54.5% of all rows in the two simulated batches measured. Details are in section 5.

## Change of priorities and what was not retried

The campaign was reordered at about 16:30 UTC after the owner decided to add certificate-wide reuse of derived conclusions to the recorder. That change will shrink every unit and supersede the true sizes. From then on, the first pass was finished at provable caps, and the redundancy measurement was done in full. The second pass was cut to the 24 blockers with the most strict dependents. All scans had ended by 17:19:08. `target/s4/WAIT` was removed at 17:19:12, before this report was written.

**Not retried:**
- No second (high-cap) pass for 1,384 of the 1,408 still-capped units. Their recorded state is the pass-1 cap they hit.
- The 1,229 units that hit the 20 s wall cap in pass 1c were not given more time. Pass 2 evidence below suggests many would pass.
- The 7 units capped by private memory (1,200 MiB) in pass 1c.
- Five pass-2 units remain wall-capped at 300 s, and five exceed 3,000,000 live rows.

## 1. Passes

The build check `cargo build --release -p vlean-coverage -p vlean-plan` with `CARGO_TARGET_DIR=/root/vlean/target` recompiled both crates in 8.3 s. No source change was involved, and the working tree stayed clean.

Every scan ran as `systemd-run --user --scope -q -p Delegate=memory -p MemoryMax=… -p MemorySwapMax=0 target/release/vlean-coverage target/c3-native-init.ndjson OUT --indices … --delegated-memory`, plus the caps below. The exact commands are the `pass*.sh` and `keep*.sh` scripts and the `passes[].command` entries in the JSON. Job counts were set from the per-worker private cap and the 20 GiB scope. In pass 1a, no worker exceeded 0.73 GiB of anonymous memory at 300,000 rows, and the whole scope peaked at 4.3 GiB, so the row cap or the wall cap bound, not memory.

| Pass | Selection | Live rows | Wall | Private MiB | Jobs | Units | Wall time |
|---|---|---:|---:|---:|---:|---:|---:|
| 1a | all 4,257 capped units, export order | 300,000 | 60 s | 1,536 | ≤16 | 180 | 371.5 s (stopped) |
| 1b | units not reached by 1a | 300,000 | 30 s | 1,200 | 15 | 87 | 108.6 s (stopped) |
| 1c | remaining 3,990 | 300,000 | 20 s | 1,200 | 15 | 3,990 | 2,502.7 s |
| 2 | 16 still-capped units with the most transitive dependents | 3,000,000 | 300 s | 5,500 | 2 | 16 | 1,569.5 s |
| 2b | 8 still-capped units freeing the most declarations alone | 3,000,000 | 240 s | 5,500 | 2 | 8 | 345.6 s |
| keep1 | simulated batches 130 and 152, plus 6 typical units, certificates kept | 300,000 | 60 s | 1,200 | 1 | 209 | 28.3 s |
| keep2 | ten largest successful units, certificates kept | 1,000,000 | 400 s | 2,600 | 10 | 10 | 275.6 s |

**Why pass 1 has three parts.** Pass 1a was on course for more than two hours: units stopped at 60 s took 73% of worker time. I stopped it with SIGINT after 180 units. Pass 1b lowered the wall cap to 30 s, but wall-capped units still took 77% of worker time. In 1b no success took longer than 18 s, so I stopped it after 87 units and ran the rest at 20 s.

That last choice was too aggressive. In 1c, 130 successes took more than 15 s and the slowest took 19.985 s, so the 20 s cap certainly left some provable units capped. Results that 1a and 1b completed beyond their ordered prefix stayed in `rows.sqlite` and were not used. Those units were retried in the next pass. Pass 2 and 2b ran alongside pass 1c, which loaded the machine; wall-limit outcomes depend on load.

## 2. Classification of the 4,257 previously capped units

The latest pass that retried a unit decides its class. Every unit was retried at least once.

| Outcome | Units |
|---|---:|
| ok within the 250,000-row budget | 2,827 |
| ok but over budget | 22 |
| still capped: wall 20 s (1c) | 1,229 |
| still capped: wall 30 s (1b) | 25 |
| still capped: wall 60 s (1a) | 30 |
| still capped: live rows 300,000 | 107 |
| still capped: private memory 1,200 MiB | 7 |
| still capped: wall 300 s (pass 2) | 5 |
| still capped: live rows 3,000,000 (pass 2) | 5 |
| rejected or failed otherwise | **0** |

**Size of the successful retries** (2,849 units): median 79,187 rule rows, p90 151,761, p99 236,018, maximum 831,820. 42 units are at or below 32,768 rows; presumably the S1 wall cap had stopped them. 1,099 are at or below 65,536 rows and 2,550 at or below 150,000.

**How far a still-capped unit got.** The records do not say. A live-row cap means the live rows reached the cap. A wall cap records only the time, not the row count reached. The sampled peak private memory of wall-capped units is in the unit records.

**Pass 2 and 2b (top blockers at high caps).** Of the 20 units that were wall-capped in pass 1, 13 passed with 240 to 300 s, and 12 of those fit the budget. Five `utf8DecodeChar?.assemble*` proofs exceed 3,000,000 live rows (4.2 to 4.4 GiB). Four more in that family remain wall-capped at 300 s.

| Pass | Unit | Declaration | Before | Result |
|---|---:|---|---|---|
| 2 | 3387 | `_private.Init.Data.Array.Extract.0.Array.extract_eq_empty_iff._proof_1_1` | wall-seconds at 60 | ok, 111,342 rows, 111 s, 298 MiB |
| 2 | 3393 | `_private.Init.Data.ByteArray.Lemmas.0.ByteArray.data_extract._proof_1_3` | wall-seconds at 60 | ok, 158,502 rows, 182 s, 383 MiB |
| 2 | 3564 | `_private.Init.Data.Nat.Bitwise.Lemmas.0.Nat.testBit_two_pow_sub_succ._proof_1_3` | wall-seconds at 60 | wall-seconds at 300 (300 s, 307 MiB) |
| 2 | 3566 | `_private.Init.Data.Nat.Bitwise.Lemmas.0.Nat.two_pow_succ_sub_succ_div_two._proof_1_1` | wall-seconds at 60 | ok, 831,820 rows, 281 s, 2027 MiB |
| 2 | 3657 | `_private.Init.Data.String.Decode.0.ByteArray.utf8DecodeChar?.assemble₂._proof_1` | live-rows at 300000 | live-rows at 3,000,000 (29 s, 4264 MiB) |
| 2 | 3660 | `_private.Init.Data.String.Decode.0.ByteArray.utf8DecodeChar?.assemble₂._proof_2` | wall-seconds at 60 | live-rows at 3,000,000 (80 s, 4326 MiB) |
| 2 | 3675 | `_private.Init.Data.String.Decode.0.ByteArray.utf8DecodeChar?.assemble₃._proof_3` | live-rows at 300000 | live-rows at 3,000,000 (29 s, 4302 MiB) |
| 2 | 3676 | `_private.Init.Data.String.Decode.0.ByteArray.utf8DecodeChar?.assemble₃._proof_4` | live-rows at 300000 | live-rows at 3,000,000 (47 s, 4357 MiB) |
| 2 | 3679 | `_private.Init.Data.String.Decode.0.ByteArray.utf8DecodeChar?.assemble₃._proof_5` | wall-seconds at 60 | wall-seconds at 300 (300 s, 3114 MiB) |
| 2 | 3680 | `_private.Init.Data.String.Decode.0.ByteArray.utf8DecodeChar?.assemble₃._proof_6` | wall-seconds at 60 | live-rows at 3,000,000 (279 s, 4385 MiB) |
| 2 | 3681 | `ByteArray.utf8DecodeChar?.assemble₃._proof_7` | wall-seconds at 60 | wall-seconds at 300 (300 s, 3296 MiB) |
| 2 | 3686 | `_private.Init.Data.String.Decode.0.ByteArray.utf8DecodeChar?.assemble₄._proof_3` | wall-seconds at 60 | wall-seconds at 300 (300 s, 57 MiB) |
| 2 | 3695 | `_private.Init.Data.String.Decode.0.ByteArray.utf8DecodeChar?.assemble₄._proof_4` | wall-seconds at 60 | wall-seconds at 300 (300 s, 57 MiB) |
| 2 | 4320 | `_private.Init.Data.Array.Extract.0.Array.extract_eq_self_iff._proof_1_1` | wall-seconds at 20 | ok, 273,631 rows, 173 s, 704 MiB |
| 2 | 4321 | `_private.Init.Data.Array.Extract.0.Array.extract_eq_self_iff._proof_1_2` | wall-seconds at 20 | ok, 269,120 rows, 259 s, 677 MiB |
| 2 | 4322 | `_private.Init.Data.Array.Extract.0.Array.extract_eq_self_iff._proof_1_3` | wall-seconds at 20 | ok, 232,449 rows, 46 s, 571 MiB |
| 2b | 5093 | `_private.Init.Data.Array.MapIdx.0.Array.mapFinIdx_induction._proof_1_1` | wall-seconds at 20 | ok, 120,160 rows, 39 s, 316 MiB |
| 2b | 5296 | `_private.Init.Data.BitVec.Lemmas.0.BitVec.sub_sub_toNat_cancel._proof_1_1` | wall-seconds at 20 | ok, 81,935 rows, 114 s, 206 MiB |
| 2b | 6344 | `_private.Init.Data.String.Termination.0.String.Slice.Pos.lt_iff_remainingBytes_lt._proof_1_3` | wall-seconds at 20 | ok, 236,895 rows, 25 s, 602 MiB |
| 2b | 7402 | `_private.Init.Data.List.ToArray.0.List.findFinIdx?_loop_toArray._proof_1_3` | wall-seconds at 20 | ok, 206,637 rows, 26 s, 531 MiB |
| 2b | 9169 | `_private.Init.Data.List.ToArray.0.List.forIn'_loop_toArray._proof_1_8` | wall-seconds at 20 | ok, 185,672 rows, 21 s, 539 MiB |
| 2b | 14393 | `List.zipWithMAux_toArray_succ._unary` | wall-seconds at 20 | ok, 179,600 rows, 22 s, 539 MiB |
| 2b | 17002 | `_private.Init.Data.Range.Polymorphic.IntLemmas.0.Int.size_rco._proof_1_1` | wall-seconds at 20 | ok, 204,024 rows, 213 s, 542 MiB |
| 2b | 18394 | `Lean.Grind.Ring.OfSemiring.mul_helper` | live-rows at 300000 | ok, 796,723 rows, 22 s, 1996 MiB |

**The 22 units that pass but exceed the budget:**

| Unit | Declaration | Rule rows |
|---:|---|---:|
| 3566 | `_private.Init.Data.Nat.Bitwise.Lemmas.0.Nat.two_pow_succ_sub_succ_div_two._proof_1_1` | 831,820 |
| 18394 | `Lean.Grind.Ring.OfSemiring.mul_helper` | 796,723 |
| 44212 | `_private.Init.Data.List.Nat.Range.0.List.sum_range'._proof_1_6` | 298,006 |
| 41518 | `_private.Init.Data.BitVec.Lemmas.0.BitVec.getMsbD_extractLsb'._proof_1_4` | 294,789 |
| 50762 | `_private.Init.Data.BitVec.Lemmas.0.BitVec.ofNat_sub_ofNat_of_le._proof_1_1` | 293,109 |
| 17656 | `Int.two_pow_trailingZeros_dvd._unary` | 292,614 |
| 57763 | `_private.Init.Data.Vector.Lemmas.0.Vector.pop_append._proof_3` | 291,493 |
| 30894 | `_private.Init.Data.Vector.Lemmas.0.Vector.pop_append_of_size_ne_zero._proof_1` | 291,468 |
| 5172 | `_private.Init.Data.BitVec.Lemmas.0.BitVec.toNat_sub_of_le._proof_1_2` | 290,528 |
| 13577 | `Int.shiftRight_trailingZeros_mod_two._unary` | 288,566 |
| 37313 | `_private.Init.Data.Range.Polymorphic.IntLemmas.0.Int.toList_rco_append_toList_rco._proof_1_1` | 285,863 |
| 42528 | `Int.trailingZeros_neg` | 283,732 |
| 3804 | `_private.Init.Data.BitVec.Lemmas.0.BitVec.shiftLeft_add._proof_1_3` | 283,704 |
| 16512 | `Lean.Grind.Linarith.Poly.combine._unary._proof_1` | 279,784 |
| 8457 | `Lean.Grind.CommRing.Poly.combineC._unary._proof_1` | 279,155 |
| 38093 | `_private.Init.Data.Int.DivMod.Lemmas.0.Int.bmod_neg_iff._proof_1_4` | 275,198 |
| 4320 | `_private.Init.Data.Array.Extract.0.Array.extract_eq_self_iff._proof_1_1` | 273,631 |
| 48985 | `_private.Init.Grind.Homo.Fin.0.Lean.Grind.Fin.val_intCast._proof_1_5` | 270,193 |
| 4321 | `_private.Init.Data.Array.Extract.0.Array.extract_eq_self_iff._proof_1_2` | 269,120 |
| 24562 | `_private.Init.Data.List.Nat.Range.0.List.find?_range'_eq_some._proof_1_7` | 266,853 |
| 1529 | `_private.Init.Data.Range.Polymorphic.Nat.0.Std.PRange.instLawfulHasSizeNat._proof_2` | 261,903 |
| 17438 | `BitVec.extractAndExtendAux._unary._proof_1` | 250,111 |

At 250,000 rows they cannot be proved on this machine today: the 504,000-row batch ran out of memory at 10 GiB.

## 3. Re-plan

The command is `target/release/vlean-plan estimate target/c3-native-init.ndjson target/s3/estimate-after --strict` with nine `--coverage` files in this order: the four S1 files from `s1-init-estimates.json`, then passes 1a, 1b, 1c, 2 and 2b. The runnable `raised-cap-retry/estimate.sh` adds `--chunk-rows 0` for today’s planner. As in S1, a successful retry takes precedence over a resource limit. The baseline was rerun with the current binary on the four S1 files: it reproduced 263 batches and 37,397 declarations. Its imports were 86,968, against 85,747 in `greedy-init-s2/estimates.json`, which came from an earlier binary.

| | Before | After |
|---|---:|---:|
| Batches (links) | 263 | 1,369 |
| Joins / lifts | 262 / 1 | 1,368 / 2 |
| Declarations covered | 37,397 | 49,058 |
| Excluded: resource limit | 4,257 | 1,408 |
| Excluded: over budget | 0 | 22 |
| Excluded: dependency | 18,325 | 9,491 |
| Imports | 86,968 | 290,145 |
| Max import path / tree depth | 19 / 19 | 21 / 21 |
| Estimated proving hours | 9.76 | 50.45 |
| Estimated wall hours (`total_wall_seconds`) | 12.26 | 63.45 |

## 4. Remaining blockers

I built a syntactic unit graph with `depgraph.py`, taking constant references from types, values, constructor and recursor types, recursor rules and projection type names. On the S1 records its strict closure reproduces the planner exactly: 18,325 dependency-excluded and 37,397 covered. On the new records it reproduces 49,058 covered.

A blocker is a unit that is not ok, or that is ok with more than 250,000 rows. There are 1,430 blocking units, one declaration each:

| Kind | Units |
|---|---:|
| wall-capped | 1,289 |
| live-row-capped | 112 |
| over budget | 22 |
| memory-capped | 7 |

For each blocker the table gives:
- **Freed alone:** the declarations whose only blocking ancestor is this unit, including the unit itself. Strict mode loses these only because of it.
- **Transitive dependents:** all of its dependents, most of which are also blocked by other units.

Most blockers in the top 30 are wall-capped at 20 s. Pass 2 suggests that such units often pass with a few minutes and fit the budget.

| # | Unit | Declaration | State | Freed alone | Transitive dependents |
|---:|---:|---|---|---:|---:|
| 1 | 1529 | `_private.Init.Data.Range.Polymorphic.Nat.0.Std.PRange.instLawfulHasSizeNat._proof_2` | ok, 261,903 rows | 487 | 534 |
| 2 | 5052 | `_private.Init.Data.List.MapIdx.0.List.getElem_mapFinIdx_go._proof_1_5` | capped: wall-seconds at 20 s | 67 | 100 |
| 3 | 5140 | `_private.Init.Data.List.MapIdx.0.List.getElem?_mapIdx_go._proof_1_9` | capped: wall-seconds at 20 s | 67 | 81 |
| 4 | 8457 | `Lean.Grind.CommRing.Poly.combineC._unary._proof_1` | ok, 279,155 rows | 61 | 85 |
| 5 | 18394 | `Lean.Grind.Ring.OfSemiring.mul_helper` | ok, 796,723 rows | 56 | 56 |
| 6 | 7993 | `_private.Init.Data.Array.Lemmas.0.Array.toList_extract._proof_1_1` | capped: wall-seconds at 20 s | 41 | 432 |
| 7 | 14937 | `_private.Init.Data.Iterators.Lemmas.Combinators.Monadic.FilterMap.0.Std.IterM.toList_filterMapWithPostcondition_filterMapWithPostcondition'` | capped: live-rows at 300,000 | 38 | 41 |
| 8 | 7675 | `Nat.dvdProdDvdOfDvdProd` | capped: wall-seconds at 20 s | 36 | 47 |
| 9 | 16512 | `Lean.Grind.Linarith.Poly.combine._unary._proof_1` | ok, 279,784 rows | 34 | 42 |
| 10 | 15626 | `_private.Init.Data.BitVec.Lemmas.0.BitVec.sle_eq_not_slt._proof_1_5` | capped: wall-seconds at 20 s | 27 | 54 |
| 11 | 24665 | `_private.Init.Data.Range.Polymorphic.IntLemmas.0.Int.map_add_toList_rco._proof_1_1` | capped: wall-seconds at 20 s | 27 | 26 |
| 12 | 4559 | `_private.Init.Data.Nat.Lemmas.0.Nat.min_eq_zero_iff._proof_1_1` | capped: wall-seconds at 20 s | 26 | 3,347 |
| 13 | 15535 | `_private.Init.Data.List.ToArray.0.List.idxAuxOf_toArray._proof_1_3` | capped: wall-seconds at 20 s | 25 | 82 |
| 14 | 16980 | `_private.Init.Data.Int.Bitwise.Lemmas.0.Int.shiftLeft_succ._proof_1_3` | capped: wall-seconds at 20 s | 25 | 109 |
| 15 | 23858 | `_private.Init.Data.Range.Polymorphic.IntLemmas.0.Int.size_roc._proof_1_1` | capped: wall-seconds at 20 s | 22 | 21 |
| 16 | 5607 | `_private.Init.Data.Range.Polymorphic.Internal.SignedBitVec.0.BitVec.Signed.sle_iff_rotate_le_rotate._proof_1_28` | capped: wall-seconds at 20 s | 19 | 74 |
| 17 | 5172 | `_private.Init.Data.BitVec.Lemmas.0.BitVec.toNat_sub_of_le._proof_1_2` | ok, 290,528 rows | 18 | 48 |
| 18 | 12819 | `_private.Init.Data.Dyadic.Basic.0.Int.trailingZeros._proof_5` | capped: wall-seconds at 20 s | 18 | 148 |
| 19 | 24423 | `_private.Init.Data.Vector.Basic.0.Vector.mapFinIdxM._proof_5` | capped: wall-seconds at 20 s | 14 | 13 |
| 20 | 7696 | `_private.Init.Data.Array.Lemmas.0.Array.size_reverse.go._unary` | capped: wall-seconds at 20 s | 13 | 96 |
| 21 | 6833 | `_private.Init.Data.String.Lemmas.Order.0.String.Slice.Pos.sliceFrom_lt_sliceFrom_iff._proof_1_5` | capped: wall-seconds at 20 s | 12 | 262 |
| 22 | 12279 | `_private.Init.Data.List.Nat.Range.0.List.pairwise_lt_range'._proof_1_4` | capped: wall-seconds at 20 s | 12 | 22 |
| 23 | 7302 | `_private.Init.Data.String.Basic.0.String.Slice.utf8ByteSize_slice._proof_1_2` | capped: wall-seconds at 20 s | 11 | 141 |
| 24 | 15785 | `_private.Init.Data.String.Lemmas.Order.0.String.Slice.Pos.slice_lt_slice_iff._proof_1_5` | capped: wall-seconds at 20 s | 10 | 35 |
| 25 | 29423 | `_private.Init.Data.BitVec.Lemmas.0.BitVec.cpopNatRec_eq._proof_1_1` | capped: wall-seconds at 20 s | 10 | 24 |
| 26 | 34655 | `_private.Init.Data.Nat.PowMod.0.Nat.powMod_def._proof_1_4` | capped: wall-seconds at 20 s | 10 | 12 |
| 27 | 48835 | `_private.Init.Data.Array.BinSearch.0.Array.binInsertAux._proof_3` | capped: wall-seconds at 20 s | 10 | 19 |
| 28 | 4552 | `_private.Init.Data.List.Nat.TakeDrop.0.List.take_append._proof_1_1` | capped: wall-seconds at 20 s | 9 | 3,122 |
| 29 | 7657 | `Nat.lcm_zero_right` | capped: wall-seconds at 20 s | 9 | 19 |
| 30 | 8160 | `_private.Init.Data.List.Nat.Basic.0.List.length_intersperse._proof_1_2` | capped: wall-seconds at 20 s | 9 | 11 |

**Cumulative coverage from unblocking the top k.** This is greedy, so each step picks the blocker that frees the most given the earlier picks. It starts from 49,058.

| k | Covered | Gain at step k | Unit chosen |
|---:|---:|---:|---|
| 1 | 49,545 | 487 | `_private.Init.Data.Range.Polymorphic.Nat.0.Std.PRange.instLawfulHasSizeNat._proof_2` |
| 2 | 49,612 | 67 | `_private.Init.Data.List.MapIdx.0.List.getElem_mapFinIdx_go._proof_1_5` |
| 3 | 49,689 | 77 | `_private.Init.Data.List.MapIdx.0.List.getElem?_mapIdx_go._proof_1_9` |
| 4 | 49,750 | 61 | `Lean.Grind.CommRing.Poly.combineC._unary._proof_1` |
| 5 | 49,806 | 56 | `Lean.Grind.Ring.OfSemiring.mul_helper` |
| 6 | 49,851 | 45 | `_private.Init.Data.Range.Polymorphic.NatLemmas.0.Nat.size_rco._proof_1_1` |
| 7 | 49,892 | 41 | `_private.Init.Data.Array.Lemmas.0.Array.toList_extract._proof_1_1` |
| 8 | 49,930 | 38 | `_private.Init.Data.Iterators.Lemmas.Combinators.Monadic.FilterMap.0.Std.IterM.toList_filterMapWithPostcondition_filterMapWithPostcondition'` |
| 9 | 49,967 | 37 | `_private.Init.Data.Nat.Lemmas.0.Nat.min_eq_zero_iff._proof_1_1` |
| 10 | 50,003 | 36 | `Nat.dvdProdDvdOfDvdProd` |
| 11 | 50,037 | 34 | `Lean.Grind.Linarith.Poly.combine._unary._proof_1` |
| 12 | 50,067 | 30 | `_private.Init.Data.Slice.Array.Lemmas.0.Subarray.length_toList._proof_1_1` |
| 13 | 50,094 | 27 | `_private.Init.Data.BitVec.Lemmas.0.BitVec.sle_eq_not_slt._proof_1_5` |
| 14 | 50,121 | 27 | `_private.Init.Data.Range.Polymorphic.IntLemmas.0.Int.map_add_toList_rco._proof_1_1` |
| 15 | 50,146 | 25 | `Lean.Grind.CommRing.Poly.denote_combineC` |
| 16 | 50,171 | 25 | `_private.Init.Data.List.ToArray.0.List.idxAuxOf_toArray._proof_1_3` |
| 17 | 50,196 | 25 | `_private.Init.Data.Int.Bitwise.Lemmas.0.Int.shiftLeft_succ._proof_1_3` |
| 18 | 50,218 | 22 | `_private.Init.Data.Range.Polymorphic.IntLemmas.0.Int.size_roc._proof_1_1` |
| 19 | 50,237 | 19 | `_private.Init.Data.Range.Polymorphic.Internal.SignedBitVec.0.BitVec.Signed.sle_iff_rotate_le_rotate._proof_1_28` |
| 20 | 50,256 | 19 | `_private.Init.Data.Dyadic.Basic.0.Int.trailingZeros._proof_5` |
| 21 | 50,308 | 52 | `Int.shiftRight_trailingZeros_mod_two._unary` |
| 22 | 50,326 | 18 | `_private.Init.Data.BitVec.Lemmas.0.BitVec.toNat_sub_of_le._proof_1_2` |
| 23 | 50,344 | 18 | `_private.Init.Data.Slice.Array.Lemmas.0.Subarray.toList_mkSlice_rco._proof_1_1` |
| 24 | 50,359 | 15 | `Nat.lcm_zero_right` |
| 25 | 50,373 | 14 | `_private.Init.Data.Vector.Basic.0.Vector.mapFinIdxM._proof_5` |
| 26 | 50,386 | 13 | `_private.Init.Data.Array.Lemmas.0.Array.size_reverse.go._unary` |
| 27 | 50,398 | 12 | `_private.Init.Data.String.Lemmas.Order.0.String.Slice.Pos.sliceFrom_lt_sliceFrom_iff._proof_1_5` |
| 28 | 50,410 | 12 | `_private.Init.Data.List.Nat.Range.0.List.pairwise_lt_range'._proof_1_4` |
| 29 | 50,421 | 11 | `_private.Init.Data.String.Basic.0.String.Slice.utf8ByteSize_slice._proof_1_2` |
| 30 | 50,431 | 10 | `_private.Init.Data.String.Lemmas.Order.0.String.Slice.Pos.slice_lt_slice_iff._proof_1_5` |

## 5. Redundancy in the recorder output (side measurement)

**How I counted.** I wrote a standalone reader, `raised-cap-retry/certstat`, that depends on `vlean-cert` and is not part of the workspace. It reads each kept certificate and gives every rule row a conclusion key:
- The key is the catalogue conclusion notation from `docs/rule-fields.json`, with each field replaced by a structural hash of its value.
- Expressions, levels and arrays are hashed by structure, with ids and derived metadata ignored.
- Slots are hashed by kind and name digest, axiom sets by digest, and naturals by value.
- Free variables carry their de Bruijn level and type. Universe parameters are hashed by index.

A row **re-derives** if an earlier row of the same certificate, in certificate order, has the same key. Across units, a row re-derives from an earlier unit if a unit earlier in the batch order has the same key.

**Checking the key.** I resolved each `premise_i_rank` reference to the ranked row carrying that rank and compared that row's key with the instantiated premise notation:
- 1,703,504 of 1,759,900 references matched.
- 6 resolved to a row with a different key.
- 55,881 pointed outside the ranked rows: admissions and imports, such as `ConstType` premises.
- 509 were ambiguous because the rank was shared.

**Measured** are the row counts, distinct conclusions and re-derivations under this key.

**Inferred** is that a memo would save those rows. In particular:
- The recorder's memo key also includes the ordered universe scope and the operation mode. Cross-unit reuse of facts that mention universe parameters only works if the memo matches scopes by position.
- Removing a re-derived row would also remove any premises that only it uses. I did not measure that; the counts below are the re-derived rows themselves.
- Structural (unranked) rows are counted the same way, although they are not memoised judgments. The large `inst-*` and `linst-*` repeats are substitution facts.

**Per certificate (within one declaration).** Six typical units were taken from the S1 ok distribution: two each near p50 (1,050 rows), p90 (6,212) and p99 (20,567). They were selected by rank, not at random. The other ten are the ten largest successful units. All certificates came from the keep-scans of this campaign under the current recorder.

| Unit | Rule rows | Ranked rows | Distinct ranked conclusions | Structural rows | Distinct structural | Re-derived rows (all) |
|---|---:|---:|---:|---:|---:|---:|
| `Std.Rxi.Iterator.Monadic.isPlausibleStep_iff` (15127) | 1,050 | 146 | 127 | 904 | 634 | 289 (27.5%) |
| `Fin.mk_uInt64ToNat` (44050) | 1,050 | 315 | 307 | 735 | 653 | 90 (8.6%) |
| `UInt8.shiftLeft_xor` (25684) | 6,212 | 1,768 | 1,652 | 4,444 | 4,238 | 322 (5.2%) |
| `UInt16.shiftLeft_or` (35797) | 6,214 | 1,768 | 1,652 | 4,446 | 4,240 | 322 (5.2%) |
| `Array.mapM_eq_mapM_toList` (20222) | 20,567 | 2,325 | 2,203 | 18,242 | 17,199 | 1,165 (5.7%) |
| `Int.ediv_neg_of_neg_of_pos` (30477) | 20,692 | 6,102 | 6,002 | 14,590 | 14,283 | 407 (2.0%) |
| `_private.Init.Data.Nat.Bitwise.Lemmas.0.Nat.two_pow_succ_sub_succ_div_two._proof_1_1` (3566) | 831,820 | 326,056 | 319,122 | 505,764 | 503,962 | 8,736 (1.1%) |
| `Lean.Grind.Ring.OfSemiring.mul_helper` (18394) | 796,723 | 264,529 | 176,309 | 532,194 | 362,568 | 257,846 (32.4%) |
| `_private.Init.Data.List.Nat.Range.0.List.sum_range'._proof_1_6` (44212) | 298,006 | 108,768 | 106,624 | 189,238 | 188,625 | 2,757 (0.9%) |
| `_private.Init.Data.BitVec.Lemmas.0.BitVec.getMsbD_extractLsb'._proof_1_4` (41518) | 294,789 | 106,708 | 104,664 | 188,081 | 187,361 | 2,764 (0.9%) |
| `_private.Init.Data.BitVec.Lemmas.0.BitVec.ofNat_sub_ofNat_of_le._proof_1_1` (50762) | 293,109 | 108,322 | 106,128 | 184,787 | 184,258 | 2,723 (0.9%) |
| `Int.two_pow_trailingZeros_dvd._unary` (17656) | 292,614 | 106,312 | 104,435 | 186,302 | 184,041 | 4,138 (1.4%) |
| `_private.Init.Data.Vector.Lemmas.0.Vector.pop_append._proof_3` (57763) | 291,493 | 109,228 | 107,099 | 182,265 | 181,717 | 2,677 (0.9%) |
| `_private.Init.Data.Vector.Lemmas.0.Vector.pop_append_of_size_ne_zero._proof_1` (30894) | 291,468 | 109,217 | 107,089 | 182,251 | 181,704 | 2,675 (0.9%) |
| `_private.Init.Data.BitVec.Lemmas.0.BitVec.toNat_sub_of_le._proof_1_2` (5172) | 290,528 | 107,364 | 105,188 | 183,164 | 182,612 | 2,728 (0.9%) |
| `Int.shiftRight_trailingZeros_mod_two._unary` (13577) | 288,566 | 104,514 | 102,563 | 184,052 | 181,702 | 4,301 (1.5%) |

- **Ten largest successful units** (3,969,116 rows): 291,345 rows re-derive (7.3%).
  - Ranked: 111,797 of 1,451,018 (7.7%). Structural: 179,548 of 2,518,098 (7.1%).
  - `mul_helper` alone accounts for 257,846. Without it, the other nine re-derive 33,499 of 3,172,393 rows (1.1%).
  - One rule kind repeats in every large unit: 65.1% of `red-proj` rows re-derive (15,664 of 24,061 across the ten largest; 1,006 to 4,116 per unit). In the other kinds, 4 to 9% of rows re-derive.
- **Typical units** (55,785 rows): 2,595 rows re-derive (4.7%). Ranked: 481 of 12,424 (3.9%). Structural: 2,114 of 43,361 (4.9%).

**Across the units of one batch.** The two batches are simulated: `pack.py` reproduces the planner's 263 batches from the S1 records, and these are its batches 130 and 152. Units are taken in packing order.

| Batch | Units | Rows | Re-derived from an earlier unit | of which with no universe parameter | Re-derived within own unit | Total re-derived |
|---|---:|---:|---:|---:|---:|---:|
| 130 | 170 | 250,000 | 62,922 (25.2%) | 17,094 | 28,819 | 91,741 (36.7%) |
| 152 | 33 | 249,998 | 124,542 (49.8%) | 2,964 | 11,754 | 136,296 (54.5%) |

The by-kind split in batch 152 is as follows (full tables per rule in the JSON):

| Rows | Re-derived from an earlier unit |
|---|---:|
| ranked | 8,448 of 20,873 |
| structural | 116,094 of 229,125 |
| `inst-app` | 38,216 of 86,628 |
| `inst-skip` | 33,280 of 60,792 |
| `linst-app` | 10,244 of 14,093 |

These pairs of large units would never share a batch at today's budget, but they show the same effect:
- **`Vector.pop_append` with `…pop_append_of_size_ne_zero`:** the second certificate re-derives 291,374 of its 291,468 rows from the first.
- **Three large BitVec units:** 220,713 of 878,426 rows (25.1%) re-derive across units.

**Reading.** A memo across one whole declaration would save little on most units. That is about 1% for nine of the ten largest units, 2 to 6% for typical ones, and a third of `mul_helper`.

A memo across the batch would save far more: 37 to 55% of the rows in the two simulated batches. Most of the cross-unit repeats involve universe parameters (only 17,094 of 62,922 and 2,964 of 124,542 have none), so how universe scopes match in the memo key decides most of the gain. These are measurements on two batches and sixteen certificates, not on all of `Init`.

## Files

- `raised-cap-retry.json`: passes, commands, caps and timings, the classification, both estimates, the blocker ranking, and per-rule redundancy tables.
- `raised-cap-retry/`:
  - Scan scripts: `pass1.sh`, `pass1b.sh`, `pass1c.sh`, `pass2.sh`, `pass2b.sh`, `keep1.sh`, `keep2.sh`.
  - Analysis: `select_capped.py`, `depgraph.py`, `strict_closure.py`, `blockers.py`, `pack.py`, `summarize.py`, `census.py`, `redundancy_tables.py`, `build_json.py`, `estimate.sh`.
  - The `certstat` reader.
  - `units.tar.gz`: the new unit records, summaries and index lists.
- Kept certificates (720 MB) were deleted after the census. Scan outputs remain under `target/s3/`.
