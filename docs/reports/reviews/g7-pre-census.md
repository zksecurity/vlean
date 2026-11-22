# G7 pre-census review: f543221..01ac141, plus `scripts/judgment-split-demo.py` at 0ddeb7b

I only read code. Nothing was built, run, edited or proved.

## Summary

The recorder changes match the vendored port closely, and I found no soundness or kernel-order bug in `equality.rs`, `typing.rs`, `iota.rs`, `projection.rs` or `string.rs`. The items to fix before recording all of Init are in the measurement scripts. There is also one ordering problem in the evidence: the pins and samples were recorded before two later recorder commits.

## Fix before the census

### 1. `analyze-g7.py`: `log_fits` in `summary.json` holds the wrong data (certain)
- `fits = {}` holds the log-log regression (`analyze-g7.py:98`, `:108`).
- Inside `for gib in LIMITS`, the same name is reassigned to a list of units (`:125`).
- `summary = dict(log_fits=fits, …)` (`:158`) therefore stores every unit that fits at 512 GiB, not the regression. The intercept, slope, n and residual are lost, and `summary.json` becomes very large.
- The per-unit `modeled_cells` values are not affected, because they are computed at `:113`, before the reassignment.
- **Fix:** rename the variable in the loop.

### 2. The pins and samples predate the last two recorder commits
In history order, the report and pin commits (a2ea7a3, a35b1db, e14d70c, 05c1222) come before 6f6a991 and 01ac141. `report.md` says "the final recursor-spine change reproduced all seven certificate files byte for byte", which refers to 9a1a53d.
- **6f6a991** changes the witness shape for every over-applied quotient eliminator (`typing.rs`, the `constant_spine` exclusion for `ConstKind::Quot`). Those prefixes now get one more `red-app` row and an iota attempt per prefix.
- **01ac141** changes the failure guard after iota from `tc.whnf_core(e, false, true)` to `tc.whnf_core(e, cheap_rec, cheap_proj)`. In `FULL_PROJ` mode, cases that used to return "stuck" can now return `Err`. That is more correct, but it can change classes and rows.
- I can't tell from the history whether any of these were re-run after those two commits.
- **Action:** at the exact census commit, re-run:
  - `test-row-counts.py` (3657, 3679, 4055);
  - the seven-unit AIR and replay sample;
  - the 22756 row count (204,256 is stated in the report but not pinned).

### 3. `analyze-g7.py`: units missing from the scans are never counted as blocked (certain)
- `r = rows.get(i, {})` followed by `if r and not success: missing.add(i)` (`:62`, `:72`) only marks a unit missing when it has a row.
- A unit with no row (pass 1 died, or the deadline hit) adds nothing to `blocked`, so its dependants are not listed in `blocked.ndjson.gz`.
- The RAM closure columns are still correct, because `local` becomes `inf` for such units.
- **Fix:** use `if not success` and set `sub_class="not-attempted"`.

### 4. `rerun.py`: a failed pass 1 cancels pass 2, with no way to resume
- `if retries and code == 0:` (`rerun.py:67`) skips pass 2 whenever the pass 1 scope exits nonzero, even if hours remain.
- Units after the crash have no row, so they are not retried either (`retries` comes from `first` only).
- A nonzero exit is plausible: there is one 18,432 MiB scope for the server plus 5 workers at 3,072 MiB each, and that per-worker cap is only checked by sampling. I did not check what systemd's OOM policy does to the whole scope after a single OOM kill.
- **Suggested fixes:**
  - Retry `UNITS - first.keys()` as well.
  - Resume or continue on a nonzero exit while time remains.
  - Consider `-p OOMPolicy=continue` and a per-worker `memory.max`.

## Should fix (they bias the published numbers)

### 5. Failed trace-cost runs are modeled as fitting
- In `rerun.py` `size()`, a certificate where `census_cost` fails (out of memory or a trace error) is dropped and goes into `remaining.trace_cost`. Certificates the deadline never reached go into the same list.
- `analyze-g7.py` then fits cells for both kinds. Because `ceilings_ok` is `None`, the test `ceilings_ok is not False` counts them in `modeled_units`, `modeled_names` and `modeled_closed_names`.
- Those units are the large ones that most likely break the 2^24 row ceiling or the RAM limit, so the modeled columns are optimistic, especially at 192–512 GiB.
- **Fix:** record failures separately from not-reached certificates in `size()`, and exclude failures from the modeled fits or mark their ceilings unknown.

### 6. The two scripts use different models for unmeasured cells
- `count_census` uses `r["padded_cells"] or ceil(estimated_cells(n, terms) * single_scale / 100)`, the G6 linear formula.
- It ignores `modeled_cells`, the fresh G7 fit that 7d8d7ee introduced.
- The RAM table and the strict forecast therefore model the same unmeasured units differently. Pick one, or report both explicitly.

### 7. Two emission choices were made to keep test fixtures passing
- **String before delta (675f176).** `defeq-string` is tried before delta "so the six-member string fixture still exercises defeq-string". DESIGN §11.3 (`DESIGN.md:7458`) says the opposite: "Structure eta, string expansion and unit equality follow application comparison."
  - In the port, `String.ofList` is delta-able, so in `lazy_delta_reduction_step` the kernel would unfold it before reaching `try_string_lit_expansion`.
  - The recorder's shortcut is valid and probably cheaper, but DESIGN.md is the source of truth and currently describes different code.
- **Quotient exception (6f6a991).** Quotient eliminators keep prefix-by-prefix reduction "so the existing constructor-element mutation test isolates the Get premise".
  - This makes recursors and quotients behave differently in production.
  - It also means the quotient rule's nonempty-tail path is never exercised by real certificates or by that mutation test.
- **Action:** either document both as deliberate deviations in §11.3 and the decision log, or change the fixtures and keep kernel order. This is the owner's call.

## Low

8. **`application_congruence` bypasses lenient mode.** It calls `self.defeq(tc, f, g)?` for the heads directly, not `optional_eq`, so the `lenient::Check::ForgeDefEq` path is skipped for the head premise. This only affects mutation and forgery testing, not production certificates.
9. **The closure threshold counts only units that can be closed.** `closure_threshold_mib` takes quantiles over names whose closure is finite, not over all of Init. Label it as such, or include `inf`.
10. **No check that the build has `census-metrics`.** Compression (`VLEAN_CENSUS_COMPRESS`), `port_counts`, `replayed_dependencies` and `rule_counts` all exist only with that feature. A build without it writes `{i}.bin`, while `rerun.py` expects `.bin.zst`. Every cost run would then fail one certificate at a time, and `rows_per_step` would silently become `None`. Fail fast on the first row instead.
11. **Port counts are only measured with `unfold_theorems=false`.** `native(&mut env, d, false)` collects `port_counts`, so units recorded with theorem unfolding have a denominator that doesn't match their recording.

## Checked and consistent with the port

- **Reduction modes.**
  - `From<bool>` maps `false` to `whnf_core(false, true)` and `true` to `whnf`.
  - Projection subjects use `whnf_core(cheap_rec, cheap_proj)` when `cheap_proj` is set and `whnf` otherwise (`tc.rs` `reduce_proj`).
  - Iota majors use the mode when `cheap_rec` is set and `Whnf` otherwise, including the string major (`inductive_reduce_rec`).
  - The `Whnf` branch does `FULL_PROJ`, then the natural-number reduction, then delta, the same order as `tc.rs` `whnf`.
  - The `whnf_core` hook passes both flags, and nothing in the port calls it with `cheap_rec=true`.
  - Memo and stuck-cache keys include the mode.
- **Constant-headed spine.** `whnf_core` of a `Const` head is the identity, so skipping prefix reduction and trying iota on the full spine matches `reduce_recursor(e)`. The tail-carrying `red-iota` path exists in the AIR (`tail` field).
- **F2.** The one-sided projection-application check uses `FULL_PROJ`, which matches `try_unfold_proj_app`'s `whnf_core(e, false, false)`, including a bare `Proj` (its `app_fn` is the `Proj` itself).
- **F3.** `compare_projection_subjects` mirrors `lazy_delta_proj_reduction`. Removing the old unconditional `defeq-proj` is safe: the remaining kernel success path for a stuck projection pair is unit-like equality, and the recorder still tries that.
- **F4.** `application_congruence` matches `is_def_eq_app`. Because expressions are hash-consed, `fx == gy` implies `f == g`, so leaving out premise 0 is only ever reflexive.
- **F7 and F8.** `may_evaluate_closed(a) && may_evaluate_closed(b)` is equivalent to the kernel's `(!fvar t && !fvar s) || eager`. The oracle inherits `eager_reduce` (`tc.rs:279`). Removing natural arithmetic from `delta_step_uncached` is covered by the new call sites.
- **Coverage `core_units` indexing.** It can't panic: the import check in the match guard runs first, and every expected core appears in `decls`.
- **`census_cost` failure handling.** It runs sequentially and flushes after each line, so "drop the first unfinished certificate" correctly targets the one that failed.
- **RAM formula.** `1700 MiB + 112 B per cell` is conservative on both measured points: 3679 predicts 4,927 MiB against 3,601 MiB measured, and 3949 predicts 15,635 MiB against 14,206 MiB.
- **0ddeb7b time charge.** The new planning-time charge doesn't double count. `estimate_cost` already includes `16.8 + 0.000055·rows`, and the extra term adds `max(record_seconds, per_unit + 0.000055·n)` minus that row term. The `glue_seconds_including_cut` key exists in 16 of the 82 G6 cut outcomes; the others use `.get(...,0)` and contribute nothing.
