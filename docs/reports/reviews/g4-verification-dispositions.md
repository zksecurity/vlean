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

## N-e verification of key bytes

All eight serialized proving and verifying keys match e5f66f1 byte for
byte. Separate release checkouts generated the G4 and G6 keys. The final
G6 run compiled the key-producing crates from b9b1f11 into an empty target
directory. The only subsequent Rust edits affected test code. The earlier
regeneration mentioned in f80fb24 ran the pin comparison. The equality
check below also compared the complete serialized objects using `cmp`.

| Key | Bytes in each build | SHA-256 in both builds |
|---|---:|---|
| K.pk | 2,779,838 | 09260c40e562b84d1da5e37ec719c818e212e528a4e454b1a4a8e695ec1b173b |
| K.vk | 2,776,852 | 6133c6cba90a69245b7e1c4bb8b7a32bf25a999f7ea712a773b2a46210ab4d2a |
| L.pk | 621,390 | 43f8d79e8bf03261d14bfd9a35017d70807b6d95e77954ea3075c6e76239988f |
| L.vk | 620,225 | e160911ad85b031210aeb1e01cc359e7974aed0536500492b5fdf744d52ceede |
| J0.pk | 549,794 | cc8bccf5964033e13da62d4c142c97f3345d536dd87750258078d82ee68dec18 |
| J0.vk | 548,673 | 1e77cedad79e4c1cca4db8b2ea9a2aaf426a013cd2de44c57c62d86a7a6e4d7e |
| J.pk | 549,142 | da3dc6e22bd8b3a82a71bf80136c24c2277ae6c5a9e7065f14bb4bb982ed70a5 |
| J.vk | 548,021 | f793091b781457870ae9c3a9a4ca63b6372ce29be416a641a77634f125882780 |

The generator used the K engine with app_params_with_100_bits_security(24),
passed its verifying key to LinkProver::new, and called vlean_join::generate_keys
for J0 and J. It serialized each proving key and its get_vk() result with
bincode 1.3.3. The G4 build started at load 1.51/1.63/1.93. The isolated
G6 build ran at 2.13/2.75/2.41 through 4.58/3.46/2.73. The archived pin
file has SHA-256 fc60b3dc78bb52e2fa462002f9fa007c552dc4dbe05470c1fe0781637c8ea8df
in both revisions. The production pin test regenerated those pins after the
new circuit negatives were added.
