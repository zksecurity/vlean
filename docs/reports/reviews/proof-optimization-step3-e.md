I found nothing that blocks accepting item E. Every number in the final tables matches the raw logs, and the remaining findings are wording, provenance and placement points. Nothing was built, run or changed.

## Measurements checked against `target/step3/e-*`
All of these match exactly:

| Claim | Raw source | Result |
|---|---|---|
| 3679 K wall times, native 7.77/7.69/8.07 and generic 20.63/20.72/21.06 | `e-*-unit-*/proof/unit.time` | ✓ |
| 3679 K trace times 0.624/0.593/0.624 and 0.625/0.644/0.642 | `trace_seconds` in `unit.json` | ✓ (rounded correctly) |
| 3679 record wall times and RSS | `record.time` | ✓ |
| PhaseA wall times 37.63/37.51/36.82 and 96.25/95.34/93.63 | sum of `plan.time` + `run.time` + `verify.time` | ✓ every run |
| PhaseA trace times 0.016/0.015/0.017 and 0.016/0.017/0.017 | sum of the two `kernel_trace` lines in each `run.log` | ✓ |
| PhaseA peak RSS by run, and the overall maxima 4,185,520 and 4,200,716 | `run.time` (the run step has the highest RSS) | ✓ |
| 3949: 26.43 s, 3.606 s, 7,958,896 KiB (native) and 40.37 s, 3.725 s, 7,970,304 KiB (generic) | `e-*-3949/` | ✓ |
| Earlier rows: original 79c9f3f, Step 1 398f744 and Step 2 ecd4b02 | README lines 211–212 and the step 1 verification review | ✓ (each "maximum" is the larger of the two runs) |
| Tables in `final-summary.log`, the README and DESIGN §10.27 | — | ✓ identical |

Both "trace generation" columns time the same `traces_owned` call (`census_prove.rs:30` and the `pipeline.rs` hook added in 1ba1153), so the units are comparable.

## Correctness and provenance claims
- **Recordings:** all six `3679.bin` files have the retained SHA-256, and `unit.sh` checks it under `set -e`. ✓
- **PhaseA against the plain run:** `final-runs.sh` runs `diff -qr` on the certificates and `cmp` on `verify.log` against `a-1-plain-phase` for all six runs, and the log shows no difference. ✓
- **Replayed commitments:** `census_prove` compares both public commitments with replay, and the harness stops on any failure. ✓
- **Cross-build check:** `cross.log` is empty, which means both `cmp` calls in `cross-verify.sh` passed. ✓
- **Workspace suite:** `workspace-final.log` has 54 `test result` lines totalling 511 passed, 0 failed, 7 ignored. `workspace.log` shows the 3 E0308 errors that babdb7e fixed, and babdb7e changes test files only. ✓
- **Pins:** no key, pin or public-value file changed between e4aa96f and 2b5f9b2. ✓
- **Source measured:** the native build compiled `vlean-plan` at the start of the final runs (10:58, just after the 1ba1153 commit), and the generic build was fresh at 11:02. No production code changed after 1ba1153. ✓
- **D outcomes:** 5b60699 and 5ba5a92 apply the D review's correction (the live `memory.max` values, no aggregate peak reported) and add its suggested sentence that overlapping runs in one slice end in a memory kill. ✓

## Discrepancies (none block acceptance)
1. **The trace-equivalence sentence says more than the log holds.** README line 405 says "Full-trace hashes **and commitments** … matched the canonical baseline at 1, 8 and 16 threads." `final-traces.log` has only one trace SHA per file per thread count, and those match `B-digests.json`; it records no commitments. That log was also written at 10:52, before the 1ba1153 and 9bcf70d commits (both 10:57:43). The source was probably already in the tree, and the timing hook cannot change traces, but the sentence implies a check at 1ba1153 that the log does not show. Suggest: "Full-trace hashes on both units and both PhaseA batches matched the canonical baseline at 1, 8 and 16 threads."
2. **ROADMAP calls the baseline "pre-optimization witnesses".** The digests in `B-digests.json` were taken after canonical ordering (613886c), which changed trace bytes. The README's term "canonical baseline" is the accurate one.
3. **The "+ THP" labels name the wrong setting.** The configuration actually measured is the glibc allocation hint (`GLIBC_TUNABLES=glibc.malloc.hugetlb=1`); the harness text says "default allocation hint". "+ hugetlb hint" would be accurate.
4. **The top README table is inconsistent within itself.** Its Peak RSS column lists both per-run values for the 79c9f3f row but only the maximum for the two final rows. The PhaseA column now includes independent verification, which matches the stated pipeline-total definition.
5. **DESIGN §10.27 repeats both README tables in full**, including per-run samples. Your memory rule keeps DESIGN.md lean, without logs, and this reads like a measurement log. Consider keeping one summary row per configuration in DESIGN and linking to the README for the rest. This is your call.
6. **ROADMAP.md was edited in b2e628c, but your memory says ROADMAP.md was deleted on 2026-11-25.** It still exists on this branch and on `main`, so if the deletion is pending somewhere else, this Phase D edit will conflict or be lost.

No changes were made. Items 1 and 2 are wording fixes; items 3–6 are optional.
