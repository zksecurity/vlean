# Review of 613886c: canonical K traces (compared with 685ffaf)

I read the code, the dependency sources and the logs. I did not build, prove or edit anything, and I left the uncommitted working-tree changes in `witness.rs` and `interactions.rs` out of scope.

**Verdict:** the commit is sound and I found no blocking issues. The ordering fix addresses the root cause, the framing is unambiguous, the four hashes match the log, and the join diagnosis cites the right dependency lines. There are three minor follow-ups below.

## Ordering change (`crates/vlean-spike/src/interactions.rs:144`)
- **It fixes the right thing.** `LookupCounts` is a std `HashMap` with a different random seed in every process (line 32). Three consumers take their row order straight from `messages_on_bus`: `scopes`, `unions` and `subsets` (`witness.rs:1110`, `:1137`, `:1147`). After this commit the order is fixed: each message is compared limb by limb on `as_canonical_u32()`, which is a total order. Using `sort_unstable` is fine because the keys are distinct.
- **The set of rows is unchanged; only their order moves.** `scopes` and `subsets` walk chains through a `seen` set. The union of chain walks is the same whatever the start order. `unions` writes one row per request. So only the position of cells inside these three tables changes, which matches the claim in the design review.
- **The other trace inputs were already deterministic.**
  - `poseidon_trace` sorts and dedups its inputs (`witness.rs:1286`).
  - `assign_multiplicities` walks rows in AIR order and never iterates the map.
  - `counts.retain` affects only the returned counts, not the traces.
  - The spike kernel path (`kernel/witness.rs:328`) sorts again by its own key. That is redundant now, but harmless.
- **Minor: the safeguard was skipped.** The design review's suggestion B2 (`design-review.md:35`) was to debug-assert sorted input in `scopes`, `unions` and `subsets`. This commit only updates the doc comment. If someone later moves back to unordered iteration, nondeterminism would return without any test failing.

## Framing (`docs/reports/proof-optimization/trace_bytes.rs`)
- **The stream is unambiguous.** For each AIR it writes a presence byte. For each present trace it then writes three `u64` little-endian lengths (width, number of values, number of public values), followed by every cell and public value as a canonical `u32` little-endian. The AIR count is fixed by the circuit, so the stream decodes only one way. `Trace` has only `matrix` and `public_values`, so the stream covers the whole trace.
- **Commitments use the same format as the pipeline.** They are written to stderr as `{:08x}` per limb, the same format the pipeline uses at `pipeline.rs:59`.
- **The timing measures the trace build only.** The timer starts after keygen and reads the certificate by value through `traces_owned`. That method and `traces` share the same `traces_from`, so production behaves the same.
- **The baseline recipe change is required, not cosmetic.** The README now takes `trace_bytes.rs` from 398f744, whose version calls `traces(&cert, …)`. 79c9f3f has `traces` but no `traces_owned`, so copying the new file would not build.
- **The new `[[example]]` entry builds.** Its path points into `docs/`, and `B-build.log` shows a successful build.

## Measured hashes (`target/step3/B-traces.log`)
- **The README table matches.** All four SHA-256 values in the README table match the log and `B-digests.json` exactly.
- **Each input gave the same hash in both runs.** The log has two trials, each at 16 threads.
- **The commitment check was real but is not logged.** `check.py` asserts that both commitments equal the rows of `kernel-public-values.tsv` (for 3679 and 3949 that file has two identical `Init` rows, which is harmless). It also asserts that each hash equals the baseline. A pass therefore implies the README claim, but the log records only the hash and the time, not the commitments.
- **Caveat: the evidence is thin.**
  - There is no run of the pre-fix code showing the hashes actually varied, so the log shows stability after the fix, not a before/after difference.
  - The two phase-A inputs take about 0.02 s and may produce few or no rows in the three affected tables, so their stability says little.
  - The real evidence is 3679 and 3949 across two processes with different random seeds. That is reasonable, but it is only two samples.
- **Nit: the README command differs from the measured run.** `check.py` ran the binary under `systemd-run` with a 10 GiB memory cap. The README command does not; this does not affect the bytes.

## Join nondeterminism diagnosis
- **EqBits row order:** at `df4e8c5:crates/recursion/src/stacking/eq_bits/trace.rs`, line 41 creates `HashMap::<(usize,usize),…>::new()`. Lines 121–124 choose sorted iteration only under `cfg(all(test, feature="cuda"))`, so the production CPU path iterates the unsorted map. Line 127 zips that order into the trace rows. The README's "121–126" is accurate, though "121–127" would include the zip itself.
- **Proof-of-work grinding:** at `a6b4761:crates/stark-backend/src/transcript/traits.rs`, `grind` runs lines 74–89 and calls `find_any` at line 85. The README's "74–88" is correct. The claim that the winning nonce enters the proof and affects later challenges is also correct.
- **Both commit hashes match the pinned dependencies.** `Cargo.lock` pins openvm at `df4e8c5` and stark-backend at `a6b4761` (tag v2.1.0).

## Suggested follow-ups (optional)
1. Add the B2 debug-asserts so the sorted order is enforced by tests.
2. Have `check.py` print the two commitments into the log, so the log itself records the match with `kernel-public-values.tsv`.
3. Record one run of the old code at 685ffaf on 3949 with differing hashes, if you want evidence that the fix actually changed something.
