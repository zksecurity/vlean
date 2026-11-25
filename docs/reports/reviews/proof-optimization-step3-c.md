## Item C review: 613886c..eeacfe8

**Disposition: accept.** I found nothing that blocks it. Every kept technique leaves the traces byte-identical to the B baseline, and the dropped trials were reverted cleanly. Every row in the README table matches the raw logs. As asked, I made no modifications and ran no builds, proofs or timings.

### Correctness, by technique
- **0798fc1, counting only the newly generated tables.** `refresh` (`witness.rs:1355`) adds only the lookups of tables that were absent before. That is exact because none of the other traces change. Field addition commutes, so the map ends up with the same keys and the same totals. If the test edit hook has already filled in one of these tables, `replaced` triggers a full recount. This also covers a mixed case, such as abstraction-scope absent but axiom-union already filled in. `scopes`, `unions` and `subsets` extend the existing rows, so a full recount is the correct response there. The order of dependencies is kept: first scope and union, then subset, then range and Poseidon.
- **51c0ffb, evaluating only symbolic dependencies.**
  - `dependencies` walks the DAG in reverse and relies on operands having lower indices, which the verifying key's order guarantees. That assumption is stated in a comment but not asserted. A `debug_assert!(left_idx < i)` is an optional nit.
  - Nodes that are not needed stay at zero and are never read.
  - Every needed node is overwritten on each row before anything uses it, so no stale values leak between rows.
  - `IsFirstRow`, `IsLastRow`, `IsTransition`, public values and next-row reads all keep their meaning, including the wrap-around to row 0.
  - Pruning can only remove panics on unsupported entries; it cannot add any.
- **Providers in `assign_multiplicities_where`.** The roots are the provider messages only. The count never needs evaluating because it is `-column`, and the multiplicity columns are zeroed and snapshotted before evaluation, as before. `eligible` now receives `local`, which is the same as the old `&row[..w]`. The first eligible provider in AIR order, then row order, still receives the count, so that behaviour is unchanged.
- **ee588af, row padding.** Padding rows depend only on `(empty, empty, last)`, never on the row index, so copying one interior padding row is exact.
  - With `rows.len() == h`, nothing is padded and the last row is flagged correctly.
  - The `regular` calculation cannot underflow, because it only runs when `rows.len() < h`.
  - `height` returns at least 2, so an empty table still gets one interior padding row and one last row, as before.
- **57fd48f, FxHash.** Only the hasher changed. Every consumer that iterates the map sorts first (`messages_on_bus`, `poseidon_trace`) or looks up by key. The new test in `lookup_order.rs` guards the sort order.
- **eeacfe8, Rayon.**
  - `collect` fills each table's slot by index, so the result is deterministic.
  - The `reduce` merge is commutative and exact, so the totals don't depend on how Rayon splits the work. Only the FxHashMap's iteration order depends on that, and every consumer sorts first.
  - Evidence: the `final` run produced identical digests at 1, 8 and 16 threads.
- **Dropped trials.** 2a1ccfc (writes) and 0cef75c (message buffers) change only the README. The net diff contains no traces of either.

### Performance reporting
- I recomputed every README mean from `*-traces.log` and all of them match (two runs at 16 threads per input). The keep/drop decisions are consistent with `decision.py`: keep when the mean gain is at least 1% and neither input is more than 3% slower.
- **Minor:**
  1. The decision rule and the number of runs (two) are not written in the README.
  2. The "Prior" column is the previous trial's measurement, not a re-run in the same session.
  3. Padding's 3679 runs ranged from 0.833 to 0.942 s, which is about the size of the claimed gain, so keeping it rests mainly on 3949 (+2.7%).
  4. The buffers trial was 2.1% faster on 3949 but was dropped because the mean gain was only 0.55%. The comment in `decision.py` says borderline results need more runs, but nothing implements that.
- **Nit, naming:** in the logs, tag `hash` is the message-buffer trial and `hasher` is FxHash. The subject of 0cef75c, "Record the hash trace-generation trial", doesn't name the technique, which makes the logs hard to map to README rows.
- **Optional:** add the 1/8/16-thread `final` run to the README as evidence of determinism.

### Exact trace and commitment checks
- For each of the four inputs in every repetition, `check.py` asserts that the SHA-256 digest equals `B-digests.json` and that the import/export commitments equal `kernel-public-values.tsv`. All logs pass, so the README's claim holds.
- `post-c.log` shows that proving 3679 and 3949 succeeded and that the phase `verify.log` is identical to a-1. As in the B review, the commitments themselves are asserted but not printed to the log.

### Gap worth closing before merge
- **The test suite was not run after item C.** `test-f*.log` predates these commits, and `workspace.log` doesn't exist yet: `final-runs.sh` has a `cargo test` step, but it hasn't run. That leaves several paths with no recorded test run:
  - the edit-hook recount branch (exercised by the judgment-boundary tests),
  - the `LookupCounts::default()` changes in `coverage.rs`,
  - the new `lookup_order.rs` test,
  - the stricter tie guard in `mutation_sweep.rs` from f10619a.

  I recommend recording a `cargo test --release --workspace` run before closing item C.
