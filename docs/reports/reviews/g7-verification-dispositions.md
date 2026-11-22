# G7 independent verification dispositions

The independent verifier accepted 606e9a4 subject to O1 and O2. It reproduced
the 225-unit sample, five largest measured layouts, key comparisons and strict
forecasts. The archived report has SHA-256
`66e9a90614cca1a31f262ca49cd62066858ad9a4959921358ac7feaf70bcc0fd`.
[Unedited independent report](g7-independent-verification.md).

| Finding | Disposition |
|---|---|
| O1 · 192 GB precision | Published the verifier's unvalidated range of 150–270 proofs, 11–19 proof-hours and 19–28 hours end to end on the projected 55,463-name population. The report, design and roadmap specify packing discounts, zero headroom, import and export counts, and 13-fold extrapolation. The billion-cell K batch and roughly 3,000-import Link are unstarted measurements. |
| O2 · 48690 | Counted the entire derivation within the requested budget. Its 6,656,030 rows lead Init. Prediction from the recorded large units gives 1.83 billion cells and 206.76 GB unsplit. Unit 4411 leads the measured layouts. Both 64 GB and 192 GB cover 59,977 of 59,979 names under recorded dependency closure. |
| O3 · cut probabilities | Retained the G6 screens as the split-success evidence. The stratum sample sizes and prior sensitivity are documented. |
| O4 · reachable population | Added a second 192 GB population by traversing measured whole-unit fits in dependency order. The unvalidated model gives 59 batches, 177 proofs, 12.5 proof-hours and 21.6 hours for 59,977 names. The strict check compares this result with the archived count. |
| W1 · exact pins | Cargo's two export-dependent tests exercise the six replay pins and the 48690 histogram. The six-pin test checks the input digest, replay class and complete index-to-row map using the built coverage binary. The acceptance script explicitly runs both ignored tests. |
| W2 · comparison order | Added ordinary unit tests for closed Bool reflection in both orientations, arithmetic before delta in either orientation, String.ofList witnesses, the regular-argument gate and full-spine iota with a surplus argument. In the gate test emitting the unequal arguments alone hits the row cap. Checking the two outer applications succeeds under the same cap. |
| D1 · generators | Committed the diagnostic programs, collection scripts and bounded commands for all six named files. All 20 port histograms and unfolded-name lists reproduced. Both capped snapshots reproduced their live histograms and constant sets. The three certificate projection checks reproduced byte for byte. The original AIR scan reproduces air.ndjson byte for byte. All ten units also passed a fresh replay and K constraint check with identical histograms, store sizes and export roots. The retained K timing logs, certificate hashes and strict verification outputs reproduce the two proof summaries. |
| D2 · attribution | Appendix A row 102 records the coordinator's recorder-order decision. Row 103 records the four drafting choices pending owner confirmation. Question 26 attributes the recommendation to the drafter. |
| D3 · constructor references | Corrected the §8.12 cross-reference text to point to the census report's constructor locations. |
| D4 · recovered-unit recording time | Restored the open runtime follow-up in the roadmap. G7 measured recording time and reduced row counts. |
| D5 · ranges | Section 10.25 specifies extrema for the standard-worker proof-count range and the second and penultimate of 30 draws for the hour ranges. |

## Count-only measurement

The diagnostic uses the ordinary admission, search, provider deduplication, ranks
and rollback. It retains a rule-kind journal, counters and interned references
for scope validation and materializer openings. GNU time measured 48.45 s and
3,664,064 KiB peak RSS including export load under a 9.5 GB limit with no swap.
Its observed high-water mark was 6,655,722 live emission rows. Adding 21 unique
constructor-parent and 287 digest openings gives the final count. Counts agreed
per rule with full certificates for 4055 (2,399), 3679 (76,950) and 4411
(1,885,335). An ordinary cargo test also compares the complete count with a
replayed string-iota certificate.

The 4,307,178 instantiation rows account for 64.7% of the final count.
The port took 939,580 decision calls, giving 7.08 rows per call within the
G7 band of 4–8, above the 4.4 large-unit median. The live peak directly
supersedes the prior inference of eight million unfinished rows. The verifier's
220–380 GB estimate was based on partial emission. The new 206.76 GB estimate
uses the measured final count and the large-layout log-log regression. The
actual layout, production-key ceilings and prover RAM for 48690 remain
unmeasured. Its dependant 48703 still lacks a complete replay chain.
[Full histogram and generator](../init-row-census/g7/count-only-48690.json),
[measurement and forecast](../init-row-census/report.md#unrecorded-units).

## Acceptance

- The release suites for the recorder, coverage worker, reference checker and K
  passed 377 tests. The ordinary suite skipped the two export-dependent
  diagnostics and its existing opt-in production proof test. The acceptance
  script separately ran both export-dependent tests and the comparison-order
  tests. A historical build exposed a Cargo artifact collision. The generators
  now isolate archived source builds, and the stale local artifacts were set
  aside before repeating acceptance and the instrumented AIR sample.
- Both `--count-strict --check` and `--calibrate-g4 --check` passed. G7 remains
  at 54,315 evidenced, 54,315 modeled, 55,463 projected (54,337–56,197) and
  1,683 actually proved. The uniform-prior projection is 55,501
  (54,362–56,196). No additional K, Link or Join forecast batch was proved.
- The production serializers regenerated K, Link, J0 and J from the closing
  recorder revision. All eight files compared equal to the independent
  f543221 baseline using `cmp` and matched the G7 SHA-256 inventory.
  [Byte sizes and hashes](../init-row-census/g7/count-only-keys.json).
- The complete §7.3 byte string, including its heading, is 2,358 bytes with
  SHA-256 `d49544407a501a26f161d30ece00a1f77c07fa937d590b7fad2b1a07643fbace`
  in both revisions. All 100 original Appendix A decision rows match f543221
  in order and byte for byte, including the 45 with a User source. The
  original G7 owner quotation remains verbatim in row 101.
- The three retained G4 strict openings used the original proof files. The
  verifier's results and the retained strict-output hashes are recorded in the
  archived evidence. The closing work produced a count for 48690 and updated
  the forecasts without changing a rule, circuit, checker, hash or wire format.

Disposable outputs from these checks are under `target/g7/closing` and the
process-specific `target/g7/pins-*` and `target/g7/count-pin-*` directories.
The retained census inputs are under `target/g7/census-final`.

[Acceptance commands and evidence generators](../init-row-census/g7/generators.md).
