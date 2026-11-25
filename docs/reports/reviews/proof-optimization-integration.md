# Review: merge of trimmed main into proof-optimization-sources (79c9f3f → dc86b47 + 2710d85 → 4672de4 → bfef778 → c7aaed8)

I found no correctness or soundness problems. There are two documentation fixes and three nits.

## Findings

1. **Row 105 no longer states that the owner's approval was limited to the standalone AIR.** `DESIGN.md:3551`
   - Branch row 108 (dc86b47) said: "The owner approved sharing the APP, LAM and PI interaction slots inside the standalone expression store."
   - Row 105 now says: "APP, LAM and PI share child checks inside one store AIR (§8.4). The owner approves this sharing when asked."
   - "When asked" reads as a standing or conditional approval rather than a recorded one. "One store AIR" drops the limit to the standalone `expression-2` AIR. That limit is what keeps the row consistent with decision 49, which allows no shared slots inside selector groups.
   - Suggested wording: "The owner approved this sharing only inside the standalone `expression-2` AIR."
   - §8.4 (`DESIGN.md:950-958`) already says "standalone `expression-2`" and cites decision 105, so only the row needs the change.

2. **§11.7 has two wraparound sentences in a row, and the paragraph was not rewrapped.** `DESIGN.md:3025-3029`
   - The new sentence "The trace-height bound precludes field wraparound." sits right before the kept "The resulting bounds also keep differences away from BabyBear wraparound." on one long line.
   - The first sentence is about the Range12 counter (first value 0, +1 per row, last value 4095, height < p), but it does not say so.
   - Suggested wording: "The trace-height bound keeps the Range12 counter from wrapping." Then rewrap the paragraph.

3. **Some operational guidance left the root README and was not moved anywhere.** `README.md:25-28` at c7aaed8
   - The README now says the prover report "describes parallel workers". Two facts that were in the old README are not in the report's "Four-batch scheduling" section (`docs/reports/proof-optimization/README.md:352-378`) or in DESIGN §10.15:
     - `VLEAN_WORKER_SLICE` must name a slice with a finite `MemoryMax`, which the scheduler reads as the aggregate budget in MiB.
     - `RAYON_NUM_THREADS` is the total thread budget, split between paired workers.
   - The `GLIBC_TUNABLES` default and opt-out did move: they are at report lines 285-290.
   - Fix: add one sentence on how to opt in to the report or to §10.15.

4. **Nit: comment line breaks left over from the trim.** `crates/vlean-circuit/src/tests/mutation_sweep.rs:1-2` and `:36-37`
   - The first line was cut down to `//! For a valid trace,` but the comment was not rewrapped. The same happened to `// On these inactive paths`.

5. **Nit: stray blank line in the open-questions list.** `DESIGN.md:3468`
   - A blank line separates question 16 from question 17, so items 17-19 are spaced differently from 1-16.

6. **Nit (optional): one deleted doc comment stated a contract.** `crates/vlean-spike/src/interactions.rs:182`
   - bfef778 removed "Add this table's lookup requests to an existing multiset." from `count_table`.
   - That comment said the function adds to the counts it is given instead of resetting them, and incremental counting in `crates/vlean-circuit/src/witness.rs:1364` depends on that. The function name alone doesn't make it clear.
   - The other three deletions in bfef778 restate the signature (`traces_owned`, `child_vk`) or an internal scratch path (`mutation_sweep`). For `child_vk`, the fact that keys are derived locally is now stated in DESIGN §10.15.

## Checked areas (no findings)

- **Conflicts:** `git merge-tree` of dc86b47 and 2710d85 conflicts on exactly DESIGN.md, ROADMAP.md, `crates/vlean-import/src/lib.rs` and `crates/vlean-spike/src/interactions.rs`. Every other path in 4672de4 matches the automatic merge.
  - `vlean-import`: main's banner deletion and the branch's `Clone` derives are both kept.
  - `interactions.rs`: the branch's `FxHashMap` and main's comment deletion are both kept, and no unused `HashMap` import is left.
  - ROADMAP.md stays deleted. Its branch content moved:
    - Fusion estimates → report "Rule fusion estimates" and question 18.
    - Key and AIR counts → §10.17.
- **Overlapping files:** All 22 files changed on both sides auto-merged. The branch's behaviour is kept (`traces_owned`, `parsed_line`, `count_table`, sorted `messages_on_bus`, pruned DAG evaluation). Main's comment deletions stay deleted, and only doc comments on branch-added code remain.
- **DESIGN.md numbers against `docs/reports/proof-optimization/kernel-keys.json`:**
  - K: 225 AIRs, 22,495 / 9,206 / 10,268, maxima 646 / 643 / 644, 126,993 cached rows, 100.089831 bits.
  - L: 2,668 constraints, 25,168 cached rows.
  - J0 / J: 100.107973 bits.
  - 31 below 256 is correct.
  - The 643-slot group still caps at 2^21. Quotient (255 slots) and String (213) give 2^22 and 2^23 as stated (cross-checked in `3679-air-costs.tsv`).
  - 151 buses matches branch DESIGN at dc86b47.
  - The `keys` example writes this record's schema, and `vlean-join` tests `include_str!` it.
  - The 131,072 padded rows in §10.8 equal 2^17, inside 2^21.
- **Gadget text:** The single-check maximum algebra in §8.4 is right for q ∈ {0, 1}. The arity-selector exclusivity argument matches the branch text. Product-step sites are left to question 17.
- **Appendix A:**
  - No User row changed; the only additions are 104 and 105.
  - Row 104 revises the single-table choice. The old row 45 is gone on main, so the row correctly doesn't cite it.
  - Row 105 cites decision 49, which forbids shared slots inside groups.
  - Report README:253 now refers to rows 104 and 105.
- **Stale references:** The branch-changed docs and code contain no remaining ROADMAP, §10.21/§10.27, `g3-keys.json`, row 107/108 or 224-AIR references.
  - `scripts/judgment-split-demo.py:44` still reads `g3-keys.json` on purpose, as a historical input pin.
  - The open-question anchors (`#reviews-and-equivalence-checks`, `#rule-fusion-estimates`, `#phase-d-kernel-circuit`) exist in the report.
  - §10.15's memory estimate that question 19 refers to exists.
- **New §10.15 paragraphs:** The shared-worker retry is in `crates/vlean-plan/src/pipeline.rs:578`. Canonical limb ordering is in `messages_on_bus`. Pair admission by hard limits is in the report.
- **§10.8 trim:** Dropping the old Init link measurement and the `b1-link.json` citation is acceptable, because that measurement used the superseded key.
- **Archived reviews:** `docs/reports/reviews/` has no changes between dc86b47 and c7aaed8. Since the fork it has only additions (17 files, 1,596 insertions).
