# Independent review record: B4: follow-ups and demonstrations

Reviewer: Claude Opus 5.5, started by the coordinator as a separate read-only agent with no access to the worker's conclusions. Commit reviewed: `368d125`. Date: 2026-11-19 to 2026-11-20. The text below is the reviewer's report, unedited. File and line references are to the reviewed commit.

---

I found no soundness defect in the trusted changes. The evidence for D1 to D6 is real: every recorded proof and manifest hash matches the files under `/root/vlean/target/b4`, and I recomputed what the 25 checks claim. The problems are weaker evidence in a few places and some documentation. I did not build or run anything, so I could not confirm that `target/b4/final-bin/vlean-verify` (sha `e04509…`) was really built from `dbf5bde`. The code in `crates/` has not changed between `dbf5bde` and `368d125`.

## Soundness of trusted code

Nothing wrong found.

- **Unconditional is the default.** `Verifier::verify` (`crates/vlean-verify/src/lib.rs:210-221`) now fails unless the result is unconditional. A result counts as conditional when its before root came from an assumption list and is not E (`lib.rs:265-266`). An assumption tree that hashes to E holds no entries, so calling it unconditional is correct. A proof of E → P0 supplied as prior evidence counts as unconditional and is checked by the join code (`crates/vlean-join/src/root.rs:112-120`).
- **CLI exit status.** Only a leading `--allow-conditional` turns this off (`crates/vlean-verify/src/main.rs:9-12`). The old `--require-unconditional` flag is only accepted first. Giving both flags turns the second into the export path, so the command fails rather than accepting. A conditional result with the opt-in exits 0, and only the JSON `conditional` field and the stderr line distinguish it. That is documented in 10.15.
- **Library API.** `verify_allow_assumptions` is an explicit opt-in that returns `conditional`. `vlean_join::verify_root` stays public and returns `basis()`, which a caller using it directly must check. That is unchanged from before.
- **One accept re-traced.** The verifier reads the policy and export (consumer inputs) and the opening, final proof and optional prior proof (prover inputs).
  - The theorem address and info are recomputed from the export.
  - The axiom set is checked against the consumer's allowlist.
  - The opening path is folded and compared with the authenticated after root.
  - The before root is rebuilt from the consumer's tree.
  - Nothing new is taken from prover files.
- **Export reader change** (`crates/vlean-verify/src/export.rs`). Rows are still validated when the file is read; the raw line is kept and parsed again identically later. Behaviour is unchanged.
- **Alternative-kernel test** (`crates/vlean-join/src/tests.rs:560-646`). It builds a real K proof under a 17-bit range key, a real L proof with the other link prover, and a real J0 proof under the production J0 key. The J0 STARK verifies under the production key, and `verify_root` then fails with `root key pair at 1`, which is the kernel pin. The recorded run passed in 88.57 s (`docs/reports/b4-checks.json` `.alternative_kernel`). It covers depth 0 only.
- **Keys.** None changed. The eight pin arrays in `b4-checks.json` `.pins` match `docs/reports/b2-join.json` (unchanged), which section 10.13 references.

## Evidence weaker than reported

1. **Opening indices come from the manifest.** `scripts/b4-recheck.py:87,94-97` takes batch and entry indices from `manifest.json` and builds the opening with `vlean-plan opening`. This is harmless, because a wrong path can only cause rejection. But DESIGN.md:4767 says "The untrusted planner … were absent from the native theorem check", while the planner binary does compute every opening. Fix: say the opening comes from the untrusted planner and is folded by the verifier.
2. **The expected roots are independent of the proofs, but not fully independent.** The roots come from the export and stated shapes, not from the proofs (`crates/vlean-plan/examples/b4_roots.rs:26-75`). However:
   - The batch partition `GROUPS` (`b4-recheck.py:15-21`, `b4_roots.rs:13-19`) is copied by hand from the planner's output.
   - The root calculator uses `vlean-import`, the planner's own importer.
   - Only the opened theorems are cross-checked by the verifier's separate reader; the pinned 59,979-declaration comparison covers the rest.

   Fix: state that the partition is planner-chosen and cite the comparison test as the reason the importer can be trusted.
3. **Must-reject cases 4 and 5 test only the untrusted `vlean-plan opening`** (`b4-recheck.py:144-150`), not the verifier. Fix: label them as manifest robustness checks.
4. **The mixed-base proofs** were produced by the `a57715f` planner. `dbf5bde` later changed `mixed_extension` (`crates/vlean-plan/src/publication.rs:108`). They still verify under the final binaries, conditionally on N(E, And.left), as stated.

## Per demonstration

Every check under real keys agrees with the independently computed roots. Each has both a verifier call and a committed record, in `b4-reproduction.json` `.checks` and `target/b4/consumer/results.json`. There are 15 unconditional and 10 conditional checks, and the conditional results rest on 14, 16, 30 or 1 premises.

- **D1:** five strict batches (26, 312, 4, 348 and 257 rows), 14 entries, proved E → R0. Iff.mp and Iff.mpr are verified unconditionally.
- **D2 / D3:** A and B were each planned with `--base target/b4/R0/manifest.json` only. Their before root equals R0's after root, and each imports only `And` and `And.intro`. So B used nothing of A. Aclosed and Bclosed are each a Replace with an empty path, verified with E as the before root.
- **D4:** `replace combined Aclosed Blift L` is a binary Replace with the non-empty path L, giving E → N(N(R0,B),A). R0 occurs once. Iff.mp, And.left and And.right are verified unconditionally.
- **D5:** C's before root equals combined's after root (T). Its imports include And.left, which only A exports, and And.right, which only B exports. It is verified conditionally in C (16 premises) and unconditionally in finalC.
- **D6:**
  - `slot` then `replace … Bclosed R` gives a real proof of E → U with R0 twice (record: 2 occurrences).
  - `rearrange duplicate R LR branch` gives dedup, E → T, verified unconditionally.
  - Stale reuse: `stale` reused C's K proof (hard links, `created:false`) and was linked anew against U.
    - It was closed with the proof of U to give oldClosed, E → N(U,C).
    - It was attached at the empty slot of newSlot to give `attached` (R0 three times).
    - Rearranging that with L, RR gave `reused`, whose root equals finalC's, verified unconditionally.

  This matches the Attach rule of 7.3 and the stale-root paragraph of 7.5. The text says the old-root proof was needed.

Nothing is presented as shown that was only planned. The Init estimates are labelled as estimates.

## Must-reject cases

All five returned exit 1 with the expected text:
1. The mixed publication without opt-in: "theorem check rests on explicit assumptions" (`lib.rs:146`).
2. A wrong policy root (R0's): "before or after root" (`root.rs:216`).
3. A wrong before tree, N(E, And.right): same message.
4. An invalid `library_base`: "manifest after root" (`crates/vlean-plan/src/tree.rs:301`).
5. An invalid `after` tree: "manifest after tree" (`tree.rs:257`).

Cases 2 and 3 share one message and cannot be told apart.

## Completeness or robustness

1. **The memory model is at risk near the 10 GiB limit.**
   - The fit is in rows only (`crates/vlean-plan/src/select.rs:20-30`).
   - Units 4650 and 4014 have about the same padded cells (92.3M and 93.8M) but rows of 438k and 701k, and they peaked at 8.4 and 7.8 GiB. Memory tracks padding, not rows.
   - At the 700,826-row budget a batch estimated at 9,480 MiB carrying the observed 1,794 MiB underestimate would reach about 11.3 GiB.
   - Packing several units into one batch was never measured.
   - A failure would be a resource error, not a soundness problem.

   Fix: add a safety margin or plan on padded cells, and mark the 700,826-row rows as optimistic.
2. **The 10 GiB K cap was removed** in `select.rs:468` and `crates/vlean-plan/src/pipeline.rs:379`. A larger `--memory-mib` now sizes the K cgroup with no host check.
3. **The estimated hours** follow arithmetically from constants: 54.34 + 30 s per batch, plus join-layer constants (`select.rs:442`). For example, strict at 30,000 rows gives 294,550 s, or 81.8 h. The K time is fixed regardless of rows; it is consistent with B4's small K jobs at 45–62 s.
4. **Assume mode keeps only cores that planned batches need** (`select.rs:642-659`). In estimate mode those are syntactic importer dependencies (`d.deps`), so implicit imports found at replay are not counted.
5. **Estimate inputs:** the 15 coverage files with hashes in `b4-plan-init.json` `.coverage_inputs`. Totals add to 59,979 in every run.

## Untrusted tools

I found no soundness-relevant check that lives only in the planner, pipeline or composition commands. Their `verify_root` calls (`publication.rs:272`, `pipeline.rs:290`) are self-checks. Path, shape and before-root binding are enforced by the circuits, by `verify_root` and by `vlean-verify`.

## Scope

- **Unchanged since `65ee233`:** `vlean-circuit`, `vlean-trace`, `vlean-refcheck`, `vlean-cert`, `vlean-import`, `vlean-hash`, `vlean-spike`, `vlean-coverage`, all of `vlean-link`, and `vlean-join` `src/{air,trace,lib,root}.rs`.
- **DESIGN.md sections 7.1–7.7 and 10.9–10.11:** no changes.
- **Changed:** the trusted-base sentence at line 272, section 7.8, a paragraph in 10.13, and 10.14.

## Documentation

1. **B3 measurements in 10.14 were rewritten without a note:** 95.42 → 96.61 s, 47.92 → 48.75 s, and 7,323,462 → 7,323,460 bytes. The new values match `docs/reports/b3-workflow.json`, which was first committed in B4 (`a9ce911`). Fix: note that these replaced earlier figures and give their source.
2. **Self-reported reviews.** 10.15's "Review" paragraph states review outcomes that are not in any committed record. Fix: link the review records or move the paragraph out of DESIGN.md.
