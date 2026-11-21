# Dispositions for independent verification of G4

The verifier worked from e5f66f1 in a separate checkout. All three strict
openings verified from E. The independent build reproduced both root name
sets, all three source/partition/glued cores, and the G4 count and evidence
index byte for byte. The reviewer ran the 73 passing boundary tests and the
G3 forced-split command, including strict verification of its resumed proof.
[Unedited independent report](g4-independent-verification.md).

| Finding | Disposition |
|---|---|
| F1, packing cost | The forecast derives its central packing factor from the median measured-to-estimated padded-cell ratio of the 17 G4 prefix batches. The factor applies to ordinary packed size estimates. Native measurements continue to determine the cost of isolated pieces. The forecast also evaluates the unscaled model and the verifier's 130% and 145% sensitivity cases on the same representative draw. |
| F2, constructor and ranges | The G5 constructor probe rejects a different node kind for each of eleven registered open-hash AIRs. Removing the selected equation removes the residual. The two offsets in both LvlLeq directions exercise four distinct range ports. A further open-expression leaf test submits a bound at the first value above the 28-bit limit and deletes its scaled-high-limb lookup in a test-local copy. These cases exercise the relations directly. |
| F3, prior | The count now computes independent Jeffreys and uniform-prior predictive intervals on the same frame and seed. The G4 verifier's independent uniform-prior result appears next to the G4 interval in §10.23. |
| F4, conditions | ROADMAP identifies the recorder and cut budgets and the assumption that historical first-pass successes still fit. |
| F5, padding | Section 10.23 attributes the 24.38 million saved cells to power-of-two padding of the 248-column expression table and gives live rule and expression growth. The unsplit trace exceeded the ceiling. |
| F6, first-pass assumption | Section 10.23 records the verifier's 50 first-pass replays and its 0.5% failure sensitivity. G6 prespecified a fresh uniform sample of 50 historical-only units. The new sampling frame excludes every G4 observation. |
| N-a, missing fixture | In a checkout without the export, the test writes SKIPPED directly to the process stderr so that successful-test capture cannot hide it. Explicit paths still undergo the pinned SHA-256 comparison. |
| N-b, class labels | Both count summaries now use the same classification function, which identifies a cut-search deadline explicitly. |
| N-c, cut version | With the revised selector all three cut controls finish within the original 120 s. Each receipt identifies the actual binary by SHA-256 and records the dispatch load. |
| N-d, N-e, joint proof labels | The repeated-verification archive and its generator now key the three receipts individually. In proof-summary.json the targets already have individual unit keys. Only shared proof generation is keyed by the joint group 26605-13263. The summary reproduces using scripts/judgment-proof-summary.py. |

The two strict-root receipts cover 37 and 1,674 Init names, with 28 in
common and 1,683 actually proved and joined from E. The original G4 replay,
fit and import-closure floor was 4,051, including 3,911 from S3 recordings
replayed and costed with the current kernel. A separate G4 model gave
40,794 assuming every first-pass success fits and every unmeasured capped
unit fails. The conditional G4 median was 50,694.

The 50 new uniform first-pass draws reproduced all 50 historical row counts
and export roots, and all 50 fit one K. Under the unmodified G4 observation
set, calibrating to the forecast's summed singleton inputs gave 5,303 proofs,
60.11 proof hours and 84.06 hours with placement and publication. The 1.33
packed-layout sensitivity gave 6,321 proofs, 75.32 proof hours and 100.80
hours. Both calculations apply the same first-pass and graph assumptions.
[First-pass results](../recorder-search/first-pass.md) and
[G4 recalibration receipt](../recorder-search/g4-recalibration.json).

The follow-up boundary run passed 48 circuit tests and 31 replay tests with
one ignored. This includes the new open-expression bound test. The pin
regeneration test passed again. The interface comparison passed on the pinned
export. A second run on a checkout without that fixture displayed
`SKIPPED pinned Init interface comparison` under the default test capture.
