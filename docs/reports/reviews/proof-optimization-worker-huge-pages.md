# Review: worker huge-page policy (444ef44..43b6a49)

**Verdict.** The code works as designed, and the committed kernel and worker tables match the raw logs. I found no correctness problem. One number in the README is wrong: the "ordinary batch estimate" of 17,908 MiB for 3949 does not match what the planner actually computes. Several existing reproduction notes are now stale because the harness scripts stopped setting the hint, and `unit.sh` still sets it.

## Policy and code (159c27e)

- **Code.** `request_huge_pages` (`crates/vlean-plan/src/pipeline.rs:656-667`) matches DESIGN.md:2464.
  - Kernel workers get the hint when their batch estimate is between 1 and 8,704 MiB.
  - Link, join and final workers always get it.
  - Certificate, certificates and piece-certificates workers never get it.
  - Any caller value of `GLIBC_TUNABLES`, including `''`, turns the default off. `var_os` returns `Some("")` for an empty value, so the empty case is handled correctly.
- **Index use.** For kernel jobs, `i` is the batch index, so `plan.batches.get(i)` is the right lookup. Link, join and final jobs ignore the estimate, so passing a node index there is harmless.
- **Where the kernel estimate comes from:**
  - Ordinary batches use `Work::mib()`, which is 1,000,000 + 160R + 256X cells (`select.rs:104-109`).
  - Materialized pieces use `padded_mib(cost.padded_cells)` (`pieces.rs:299`).
  - The recorded publication starts with `estimate_mib: 0` (`recorded.rs:85`), but `refine_checked` always replaces it because its `groups` set is never empty there. I found no path where a real kernel keeps an estimate of 0.
- **Unit test.** `huge_page_hint_follows_worker_size_and_respects_the_caller` covers all seven job kinds, the limit and the values either side of it, 0, `None`, and both override values (`""` and `hugetlb=0`). It does not cover the `launch` wiring. The PATH shim's `launch.log` supplies that evidence:
  - 3679 (estimate 4,180): kernel got the hint.
  - 3949 (estimate 10,196): kernel ran with `None`.
  - In both runs the certificate worker had `None`, and link, join and final had the hint.
- **Test logs.**
  - `plan-tests.log`: 28/0/0 lib tests including the new test, plus `verify_and_resume_phase_a` passing. The log is timestamped 12:15, after the 12:11 commit of 159c27e.
  - `key-test.log`: `judgment_boundary_production_key_pins` passed.
  - Neither log records the command that produced it.
- **Correctness.** The hint is only an environment variable on the `systemd-run` child. It changes neither admission (`check_padded`) nor scope sizing nor verification. The 30 kernel and 18 worker proofs are consistent with that.

## Is 8,704 MiB supported?

These are the planner's estimates recomputed from its own formulas:

| Unit | Ordinary `Work::mib` | `padded_mib(measured cells)` | Measured effect of the hint |
|---|---:|---:|---|
| 3679 | 4,180 (also in `plans.log`) | 4,006 | −18.2% |
| 39199 | 6,580 | 5,672 | −17.4% |
| 22756 | 9,199 | 7,874 | −16.4% |
| 57896 | **10,474** | 8,924 | −12.8% |
| 3949 | **10,196** (in `plans2.log` and `planned-3949/plan.json`) | 11,113 (a materialized piece gives 11,085) | +22.0% |

- The limit is safe on the data: every measured case at or below it gained. The limit is equivalent to `padded_mib(c) ≤ 8704`, which means c ≤ 65,573,449 cells; that figure is correct.
- The data does not pin it down, though. Any value from 7,874 to 8,923 separates the cases equally well, and gains were also measured at 8,924 (materialized 57896) and at 9,199 and 10,474 (ordinary 22756 and 57896). The README calls the choice "conservative", which is accurate. It does not explain why 8,704 in particular (8.5 GiB).
- **Finding (important, documentation).** The README's ordinary estimate of **17,908** for 3949 is hard-coded in `report.py:29`. No log supports it.
  - The planner's actual ordinary estimate for that admission, with R = 280,308 and X = 131,596, is **10,196**.
  - 17,908 would need about 151.7M model cells. No R and X in the logs or the census produce that.
  - The policy outcome is the same either way (no hint), but the table should say 10,196. If 17,908 was meant for the retained certificate's statistics, the README needs to name and record that source.
  - Nit: for materialized 3949, the planner's estimate is 11,085 (the piece reports 87,857,388 cells). The table's 11,113 comes from `census_prove`'s 88,126,700. "Materialized pieces use the latter estimate" is only approximately true.
- **The retained 3949 certificate is stale for this purpose.** `plans2.log` shows a fresh 3949 certificate differs from the retained one ("same bytes False"). In the contaminated scheduler trial `3949-policy-worker-1`, the certificate was regenerated (`created:true`). The fresh kernel there ran plain in 14.23 s with a 4.40 GB scope peak and a 2.18 s trace. That looks like the 22756/57896 range, not 88M cells.
  - So the only measured regression comes from a certificate the current recorder no longer produces.
  - Today's 3949 admission (estimate 10,196) is withheld from the hint even though it is probably in the gain region. This is unmeasured.
  - The footnote mentions the retained certificate but not this consequence. It is worth one sentence.
- **Untested dimension.** Every measurement used a 10,240 MiB scope. The kernel scope is `plan.budget.memory_mib`, and the cutoff is an absolute MiB value. System time for 3949 rose from about 8.8 s to about 14.4 s with the hint while peak RSS was about 7.95 GB in the 10 GiB scope. That is consistent with a headroom effect as well as a cell-count effect, and the README says the cause is not isolated. With `--memory-mib` above 10,240 the crossover may move. This is untested but does not block the change.
- **Gap.** Between 67.6M cells and the 79,953,920-cell admission limit at the default budget, nothing was measured. Those batches get no hint under either estimate, so there is no exposure.

## Measurement arithmetic

- I recomputed all ten kernel rows (wall, RSS, the four phases, padded cells) and all six worker rows (wall, RSS, scope peak, `created`, index) from the raw files. Every value and every mean change in the README matches.
- The 3949 means also match: trace 4.058 → 3.672 s, proving call 13.955 → 19.294 s.
- "55% more cells" checks out: 57,795,430 / 37,184,632 = 1.554.
- **Run order.** File timestamps show off ran before on in every pair, cycling through the units. That is consistent with "alternated off and on three times".
  - The 2nd and 3rd 39199 and 22756 runs, and all of 57896, follow the same pattern.
  - The off-1 runs for 39199 and 22756 came from the selection run (`trials.py` skips them).
  - Run order does not explain the 3949 regression: the earlier pass ran hint-first and the sign was the same.
- **Unmeasured change.** Certificate workers used to get the hint and now do not. No measurement supports this. It is minor, but the README states it as policy without data.

## Reproducibility (important, documentation)

`prove.sh` and `phase.sh` no longer set the hint when `GLIBC_TUNABLES` is unset. `phase.sh` now goes through the planner's per-stage policy. That makes several existing passages wrong when rerun:

1. **README:500** says "Both used the default allocation hint", and the final table includes "native / 3949 K 26.43" with the hint. Rerunning `prove.sh` for 3949 now runs plain. The runs that used the hint, including the PhaseA rows, need `GLIBC_TUNABLES=glibc.malloc.hugetlb=1` stated explicitly. README:18 covers only 3679.
2. **README:279-281** says each pair ran "first with the variable unset". At 6f0a761 that meant plain for both scripts. Today `phase.sh` with the variable unset gives the policy (hint on PhaseA's kernel, link, join and final), so reproducing the plain column needs `GLIBC_TUNABLES=''`.
3. **`unit.sh:8` still has `${GLIBC_TUNABLES-glibc.malloc.hugetlb=1}`.**
   - The quick-start loop (README:13) therefore records and proves 3679 with the hint, while a direct `prove.sh` call runs plain.
   - The "0. Fresh generic, 79c9f3f" row predates the hint and is no longer reproduced by `unit.sh` without the variable set. That part dates from 4205cb5, but this diff made the scripts disagree with each other.
   - Either drop the line or say so in the README.
4. **The isolated-worker recipe** refers to "the seed run" without defining it. It was a `phase.sh` output directory (`target/worker-thp/seed`). It also does not name the binary or commit the worker trials used; only the kernel section says 444ef44.

## Nits

- The new DESIGN.md:2464-2465 lines are unwrapped, unlike the wrapped text around them.
- "leaves near-budget batches on plain malloc even when their common worker scope is 10 GiB" is unclear. A clearer version: at the default budget, estimates from 8,705 to 10,240 MiB run plain.
- The reason `Some(0)` is excluded is not given in a comment.
- A caller who sets any other tunable (for example `arena_max`) silently loses the hint on every worker. This predates the diff and is documented.

## Summary

| Item | Status |
|---|---|
| Policy code and DESIGN.md wording | Correct |
| Caller override, including `''` | Correct and tested |
| Coverage of all job kinds | Unit test plus launch shim, good |
| Proof correctness independent of the hint | Holds |
| Committed kernel and worker tables | Match the raw logs |
| 3949 ordinary estimate (17,908) | **Wrong**: the planner gives 10,196 |
| Choice of 8,704 | Safe but not derived from the data; measured only in a 10 GiB scope; current 3949 is likely smaller than the retained certificate |
| Harness and older README sections | Stale reproduction instructions (README:18/279/500, `unit.sh:8`, undefined seed) |
