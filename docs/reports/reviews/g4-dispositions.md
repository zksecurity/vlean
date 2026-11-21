# G4 review dispositions

## Measurement design

The [design review](g4-design.md) was commissioned at c377fb6. During the review the driver was implemented and the PhaseA smoke proof ran. The focused Init recordings and cut measurements started after the review returned. Independent G3 verification shared the host during the smoke proof.

| Finding | Disposition |
|---|---|
| 1, recording caps | Record the 32,768-row historical limit separately from the 250,000-row K budget. Report native singletons separately from cuts and separate the corresponding graph closures. A changed recorder and changed deadline can both contribute to recovering a singleton. |
| 2, joint blockers | Freeze both top-30 rankings and four historical outcome strata before observing the random sample. Each posterior draw closes the complete graph. Retain deterministic all-untried-fail and all-untried-fit scenarios and a namespace correlation sensitivity. Exhaustively retrying 2,787 prior successes would exceed the bounded campaign. The sample includes that stratum. |
| 3, old target sizes | Correct §10.22 and record new current-binary emissions for all three. An obsolete v9 file supplies none of the G4 evidence. |
| 4, closures and proof keys | Use E for the small fixture and the hard plans. Plan the two large overlapping closures together. The old S3 proofs have different keys. The paired blocker ranking includes 1529. |
| 5, injEq threshold | At 86,911,386 actual cells the current unsplit certificate exceeds the 79,953,920-cell ceiling. The regular budget already forces a cut. |
| 6, provenance | Use historical successes and failures for the sampling frame and the conditional projection. The evidenced floor requires current native replay, actual padded fit and closed inputs, or a current verified publication. It excludes units with only first-pass row and store counts. |
| 7, deadlines | Per-unit recording has private-memory, wall and live-row bounds. Failed large recordings identify the cap and retain their elapsed time. A deadline describes one attempt. It gives no size lower bound. Planning has a separate wall and memory scope. Re-recording during placement enters the end-to-end planning time. |
| 8, cut search | Record a bounded stride-search baseline, instrument candidate materialization and measure inclusive and exclusive cone sizes for selection. Actual padded matrices and glue-back decide success. Preserve the cut deadline as its own limiting operation. |
| 9, calibration | Keep the K ceiling at 10,240 MiB. The production pin test regenerates the K, L, J0 and J pairs against g3-keys.json. Per-worker scope peaks and object sizes remain in the demonstration records. |
| 10, shared host | Each G4 proof worker runs in a swap-free memory scope. A worker deadline is bounded by both its own ten-minute limit and the remaining whole-pipeline time. The recorded sample groups and proof runs used a checkout lock. The focused joint planner overlapped other G4 work in its own bounded scope. The final driver also serializes planners, target screens and prefix replays, and all cooperating checkouts for this user acquire a common lock in /run/lock. Independent tools that do not acquire it can still contend. New scoped measurements log load and the other active transient scopes at launch. The earlier runs retain their sampled load where available, without a retrospective list of all active scopes. |
| 11, graph and counts | Archive the exact syntactic graph and baseline records. Add replay-discovered dependencies and expand a focused plan when the planner reports a missing prerequisite. Require every member of a packed unit. The pinned Init export has 59,979 distinct public names and 59,979 distinct address values in the current importer's address table. |
| Pruning and policy | The native screen gives a conservative item/path fit per split in a bounded canonical prefix. An executable plan supplies the actual postorder items and worker trace fit. The strict verifier authenticates the complete final layout, target and axiom bound. |

The historical first pass has both a launch checkout stamp and a separate
binary hash attribution. Its 8,142 reconfirmed rows, older raised-cap
successes and retries without a commit stamp supply no current padded-trace
evidence. G4 retains the raw graph, measured core interfaces and publication
manifests so that these tiers can be counted separately. [Input provenance](../judgment-split/inputs.json).

The 22756 admission exceeded its point memory estimate by 240 MiB and fit
its 10,240 MiB worker scope. The larger joint plan serializes 346 MiB of
piece certificates. After checking its own certificate against the planned
statement, a K worker releases the plan before allocating the proof and
releases the certificate once it has built the traces. Worker scope limits,
actual padded-cell preflight and production key pins are preserved.

## Recorded-results audit at 437297e

The [independent report](g4-results.md) reproduces both strict publications,
the evidence fixpoint and the raw measurement tables. A separate 2,000-draw
simulation agrees to within 125 names at both interval endpoints.

| Finding | Disposition |
|---|---|
| 1. Recording deadlines | The projection answers the fixed 240 s recording / 120 s cut question. We declined a prior-duration-dependent limit within the 90-minute sample because it would measure different budgets across strata. The four prior successes above 240 s are censored at this budget. Section 10.23 gives their previous times, their joint influence and the reviewer's alternate outcomes. The native-kernel control further distinguishes recorder search from the cost of Lean checking. |
| 2. Provenance | The expected-key labels were added retrospectively. They are labels for the comparison file. The recorder groups carry launch commits, including dirty trees at 5e3f519, 32fd46e and 2285705. Executable hashes for the original launches are unknown. The production test regenerates the actual pins. The closing audit verifies each target opening with a hashed binary and records the proof SHA-256. New scopes record executable hashes and match them to a clean Cargo build receipt when one is available. |
| 3. One-off derivations | Archive the input and derivation of each one-off record, including the retrospectively filled status for 22756. The tracked proof-summary command independently compares every field with the retained runs without changing the unit records. [Derivations](../judgment-split/derivations.md). |
| 4. Memory | Section 10.23 gives the observed error range across both plans and the 8,993 MiB maximum. A binding memory limit calls for a smaller per-K budget and another measured split. The upper end of the 10,240 MiB allowance has no empirical margin bound. |
| 5. Timing | Section 10.23 identifies the overlapping planner, the recorder load and the missing samples for 22756. The 536 s model comparison against the 1,092 s joint plan quantifies uncertainty in the planning component. The forecast covers a representative reachable root. |
| 6. Strict count checks | Check (address, core) availability, independent importer cores and unit membership, reported fit classification, row and cell limits and exactly one piece for each prefix batch. The conservative prune-table bound is small for this corpus. Actual publication still sizes the recursive context. A read-only `--count-strict --check` compares both complete outputs. Negative tests change a prefix core, a sample import address and a prefix piece's row count in memory. |
| 7. Rearrange items | Section 10.23 gives both postorder-item counts (3/3/7) and retained openings (2/2/4). |
| 8. Reproduction and donors | Report upper middle order statistics and Python 3.14.4 for byte reproduction. The cost forecast retains the originally sampled donors, and a separate repacking restricts the nine packed-only donors to whole fits. Neither imputation enters the counts. |

The measured sample uses 12 units in the 2,705-member prior-whole stratum.
Measuring that stratum exhaustively would narrow the lower tail. The owner
can also choose longer recording or cut budgets. The 17 recorder timeouts
are an explicit post-G5 profiling item. T2 is exercised by the accepted
real-proof driver alternative. The initial three-index command and the
shared rerun from its saved recordings are both in the acceptance transcript.

The closing verifier at clean source 537af5b accepted all three target
openings and reproduced the full original verifier outputs. The native
binary from the same build repeated the five early fits (1529, 1579, 1712,
2493 and 5140) in 105.76 s of scope time. These repeated measurements use
the saved certificates and are outside the original 84.78-minute sample.
[Repeated verification](../judgment-split/verified-again.json) and
[repeated fits](../judgment-split/early-fits-checked.json).
