# Certificate-wide reuse of derived conclusions (S3)

## Baseline and independent review

At 5ebea3f the recorder reconstructs an ordinary admission in one hook, after the official port checks the declaration. Each hook installs an empty operation cache keyed by ordered universe scope and the query. Direct and family inductive reconstruction can call the recorder outside such a hook. Structural operations already share a transaction journal across admissions. A committed inner operation retains its undo records for its parent. A rollback drops later providers and restores the rule buffers, arrays, scope, local mappings and admission ranks.

The 20 S2 kernel certificates for the 3,450-unit strict selection contain 4,084,892 rows. Instantiating the catalogue conclusion with wire identifiers counts 190,399 earlier repetitions (4.66%). The largest contributions are check-const (29,560), check-app (23,965), red-app (23,231), red-beta (15,829), red-trans (12,323) and red-delta (9,174). In the first-35 certificate, 447 of 6,229 rows repeat. Its largest contributors are locals-after-nil (101), check-sort (64) and check-const (50). These counts describe displayed conclusions. Admission, publication and computed helper rows can have additional bus fields. The underlying census groups each certificate independently and attributes a repeat to the later rule even if the earlier provider used a different rule. [Per-rule baseline records](certificate-reuse/baseline-by-rule.ndjson.gz).

In six typical units, wire identifiers yield 471 repeats out of 55,785 rows. Interning level and expression structure while keeping each free-variable identifier distinct gives 670. Additionally interning free variables by level and carried type gives 2,595, reproducing the independent structural census. Of the 2,124 extra matches, 1,925 depend on treating equal local descriptors as interchangeable. Abs matches the variable by identifier. With a different identifier, a consumer can lose its premise or fail its bound check. At binder opening, a variable whose level is at least the fv-bound of every subject is fresh for those subjects. [Identity experiment](certificate-reuse/baseline-identities.ndjson).

A source or target universe order changes the meaning of a raw level parameter. The materializer keys a level by its handle and full scope if it has parameters. For expressions it retains scope for both parameter-bearing terms and terms containing a free variable, whose carried type can mention parameters. Closed terms share across scopes. Array cells are interned by translated children. Distinct ambient locals can have identical descriptors. Arena handles remain valid across admissions only while the arena is retained. The batch checks its retention stamp and the frozen interfaces of referenced slots. Nested validation explicitly accounts for rollback of its own scratch suffix.

Check and Infer are different facts. DefEq is oriented. A reduction operation can choose different outputs according to delta permission, and one delta step is a separate operation. A reduction that proves a prefix but stops with a specific refusal cannot be cached as a completed operation. A reflexive result can omit the premise entirely. These distinctions apply to operation shortcuts even when two completed derivations deliver the same Red fact.

Ordinary consumers compute one plus the maximum of their actual premise ranks and floor. An earlier row in emission order can have a higher rank than a newly attempted derivation. Returning its actual rank allows that maximum to order the consumer correctly. Direct admission includes prior constructor-field ranks. Family formation computes the first rank from its premises and the previous admission. The member and constructor floors include their collected premises. The seal and its publications share the last rank. Nested publication also balances same-rank chain links. Imports supply rank zero. K range-checks ranks and strict differences in 28 bits. The highest rank in the 20 historical packed certificates was 2,340.

Claude Opus 5.5 performed the first read-only independent review. It identified three requirements for interning. Source scope must be supplied before a row can hit, since patching the most recently appended row after a hit would modify a different row. A fact must use the same per-field scope as the materializer. The key must include actual bus arguments, including computed fields such as the block root derived from member specifications. The review also identified fixed-rank publications, rollback after child commit, hits at the live-row cap and mutable environments as cases for explicit checks. It confirmed the difference between the wire and structural counts. The review proposed starting with common leaves. The owner's scope includes repeated structural and helper facts as well.

## Wire identity and the raised-cap measurements

The ten largest successful units have 29,849 earlier repetitions in 3,969,116 rows by exact wire identifiers. The independent structural census reports 291,345. Both methods find 15,013 earlier `red-proj` conclusions in 24,061 such rows (62.4%). The aggregate hides a range from 24.6% to 72.1% across these units. All ten per-rule distributions, the six typical units and all 20 actual S2 packed certificates are in the compressed baseline. [Companion measurements](raised-cap-retry.md).

| Init unit index | Baseline rows | Distinct wire conclusions | Earlier wire conclusion | Structural repeats |
|---:|---:|---:|---:|---:|
| 3566 | 831,820 | 824,156 | 7,664 | 8,736 |
| 18394 | 796,723 | 793,732 | 2,991 | 257,846 |
| 44212 | 298,006 | 295,652 | 2,354 | 2,757 |
| 41518 | 294,789 | 292,482 | 2,307 | 2,764 |
| 50762 | 293,109 | 290,615 | 2,494 | 2,723 |
| 17656 | 292,614 | 290,199 | 2,415 | 4,138 |
| 57763 | 291,493 | 289,085 | 2,408 | 2,677 |
| 30894 | 291,468 | 289,059 | 2,409 | 2,675 |
| 5172 | 290,528 | 288,054 | 2,474 | 2,728 |
| 13577 | 288,566 | 286,233 | 2,333 | 4,301 |

The simulated packs in the companion report start from separate certificates and compare structural hashes. The S2 measurements above start from the planner's packed certificates, where existing structural operations already share the raw-handle cache. Scopes and fresh binder witnesses still fragment the old stores. With positional sharing and validated binder witnesses, the real matched 3,450-unit plan shrank from 4,084,892 rows in 20 batches to 2,613,970 in 17 (36.0%). The same 3,911 addresses are exported. The strict first-35 selection fell from 6,229 to 5,116 (17.9%) in one batch. Wall times with eight Rayon threads were 17.47 s for its plan, 15.87 s for its certificate worker and 247.53 s for the 3,450-unit plan. S2's 3,450-unit plan took 282.86 s. The planner used the old matched indices as an eligibility filter and replayed every selected singleton and every candidate batch with the new recorder. [Counts for every batch](certificate-reuse/matched-plans.json).

The trace tests cover the provider policy for all catalogue rules, wire-level uniqueness and reference replay on individual units and mixed batches, positional sharing between two admissions with a must-reject rank mutation, independent source and target scope orders, rollback at a full row cap, an invalid declaration between two valid admissions, distinct block openings, and ambient locals with equal descriptors. All four cache and pre-hash pin pairs match the committed S2 record. [Pin pairs](certificate-reuse/key-pins.json).

The six typical units fell from 55,785 to 53,190 rows, saving exactly 2,595. Their new certificates and the matched first-35 certificate have zero repeated wire conclusions. The largest observed rank was 232 across the six units and 216 in the first-35 certificate. The standalone reader reports each fixed publication separately and uses the block specification opening and the nested-site constant head for the two computed projections. [Sample census](certificate-reuse/sample-after-by-rule.ndjson.gz) and [reader](certificate-reuse/census.py).

All 17 new S2-selection certificates have zero repeated ordinary conclusions by the standalone wire reader. Their deepest rank is 2,585 (12 bits), compared with 2,340 before. Rechecking the 20 historical packed certificates with the explicit computed projections confirms the original 190,399 repeat count. Certificate workers took 343.99 s in total across the 17 new batches, versus 395.37 s across 20 before, with eight Rayon threads. The new proof workers have eight dedicated logical CPUs while native scan workers use the other eight. [Packed census before](certificate-reuse/packed-before-by-rule.ndjson.gz) and [after](certificate-reuse/packed-after-by-rule.ndjson.gz).

The matched planner selection confirms the companion report's finding about substitution. Term instantiation and universe instantiation together account for 977,981 of the 1,470,922 saved rows (66.5%). The counts include derivations skipped under a reused judgment and the change in batch boundaries.

| Rule family on the same 3,450 units | Rows in 20 S2 batches | Rows in 17 S3 batches | Rows saved |
|---|---:|---:|---:|
| Term instantiation (`inst-*`) | 2,584,852 | 1,651,875 | 932,977 |
| Universe instantiation and its level and array helpers (`linst*`) | 145,944 | 100,940 | 45,004 |
| Reduction (`red-*`) | 478,953 | 311,648 | 167,305 |
| Typing (`check-*`, `infer-*`) | 310,563 | 157,446 | 153,117 |
| Abstraction (`abs-*`) | 264,597 | 187,276 | 77,321 |
| Definitional equality (`defeq-*`) | 85,283 | 66,670 | 18,613 |

## Large units and blockers

The ten-unit ranking uses the successful records at commit `8376d20`. Both versions replayed every successful unit against its original export commitment. Each selected timing used one native coverage worker with `RAYON_NUM_THREADS=8`. The old selected run used a 4,000,000-row and 420-second cap. The new selected run used a 6,500,000-row and 900-second cap. CPU load differed between runs. The times below are the recorder and materializer's `emit_seconds`, excluding reference replay and export loading.

| Unit index | Before rows | After rows | Before emit s | After emit s |
|---:|---:|---:|---:|---:|
| 3566 | 831,820 | 823,084 | 267.17 | 400.92 |
| 18394 | 796,723 | 538,877 | 19.06 | 10.42 |
| 44212 | 298,006 | 295,249 | 10.99 | 14.55 |
| 41518 | 294,789 | 292,025 | 12.39 | 16.17 |
| 50762 | 293,109 | 290,386 | 12.22 | 17.52 |
| 17656 | 292,614 | 288,476 | 8.61 | 10.64 |
| 57763 | 291,493 | 288,816 | 13.61 | 18.81 |
| 30894 | 291,468 | 288,793 | 14.30 | 19.38 |
| 5172 | 290,528 | 287,800 | 15.87 | 20.76 |
| 13577 | 288,566 | 284,265 | 8.04 | 11.33 |

Nine of these ten shrank by 0.9–1.5%. `Lean.Grind.Ring.OfSemiring.mul_helper` (18394) shrank by 257,846 rows, or 32.4%, and its emission time fell from 19.06 to 10.42 seconds. All ten still exceed 250,000 rows. The largest blocker by declarations freed alone (1529) shrank from 261,903 to 259,173. Previous 20-second limits concealed real completions on both sides of the budget, including 5140 at 205,581 new rows and 5052 at 271,151. [Unit names, timings and cap outcomes](certificate-reuse/unit-timings.tsv).

The standalone wire reader counted 3,677,771 distinct ordinary or publication rows across the ten new certificates, resetting its index between units. It found zero repeats. The largest rank in these units was 350. A separate run of the final emitter and reference checker reproduced each row count and export root. It passed one certificate at a time to the reader through anonymous memory. [Per-rule results on the ten largest units](certificate-reuse/largest-after-by-rule.ndjson.gz).

All thirty blockers ranked by declarations freed alone in the companion report completed on both recorders under higher caps. Together they fell from 7,359,123 to 6,979,368 rows (5.2%). The same 19 fit the default budget on both versions. The other 11 still exceed it. Unit 7993, `Array.toList_extract._proof_1_1`, needed a longer retry on each version. Its 568,487 rows and 1,322.98 s of emission fell to 550,480 rows and took 1,805.41 s under the new recorder. Each replay produced the same export root. The ranking by all transitive dependents also counts declarations with several blocking ancestors. [Paired blocker rows, timings and limits](certificate-reuse/blocker-timings.tsv).

A raised wall limit also resolved unit 3681, `ByteArray.utf8DecodeChar?.assemble₃._proof_7`, which has 3,574 transitive dependents. It produced 22,866 rows in 1,859.70 s of emission on one coverage worker with eight Rayon threads. Unit 3564, with 4,622 transitive dependents, fell from 407,185 rows to 402,806. Emission took 1,459.47 s before and 2,172.48 s after with the same thread setting. The export roots matched. These cases fall on opposite sides of the row budget.


To isolate recorder time, a measurement program loaded the export once and timed `emit_batch` on each group with eight Rayon threads. The first-35 emission took 0.052 s before and 0.056 s after. The 3,450-unit selection took 54.21 s across the 20 old groups, 54.16 s using the new recorder on those **same 20 groups**, and 53.29 s on the 17 groups packed using singleton costs. Fixed grouping alone reduced 4,084,892 rows to 2,669,424 (34.7%). Every fixed-group export commitment matched. The old emitter reproduced all 21 old serialized certificate contents. After the implementation review changes, the final emitter reproduced the exact contents of the new first-35 certificate and all 17 certificates supplied to K. [Per-batch emission observations](certificate-reuse/batch-emission.json).

## Provider coverage and exclusions

The exhaustive catalogue test assigns 305 of 336 rule names to ordinary conclusion projections. It covers typing in both modes, oriented equality, all reductions, level inequalities, substitution, abstraction, lookup, arithmetic, projection, eta, family, telescope and nested helpers. The remaining 31 rule names fall into the following groups.

| Rule names | How their uses are handled |
|---|---|
| `digest`, `ctor-parent` | The materializer already emits one opening per requested wire root or constructor-parent pair. |
| `ldigest`, `ladigest` | The recorder emits neither explicit row. |
| `adm-axiom`, `adm-def`, `adm-thm`, `adm-opaque`, `adm-empty`, `adm-direct`, `adm-direct-prop`, `adm-quot-type`, `adm-quot-mk`, `adm-quot-lift`, `adm-quot-ind` | These rows publish the authenticated interface and admission for unique slots and establish admission order. |
| `admission-span`, `adm-family-type`, `family-ctor`, `adm-family`, `adm-family-block` | Family stages and publications carry member facts, exact ranks and interval endpoints. |
| `nested-map-seal`, `adm-nested-block`, `nested-publish-type`, `nested-publish-aux`, `nested-publish-ctor`, `nested-publish-rule` | Each maps or publishes a stage of a particular private or public block. The maps bind the private rank. The public stages also supply the fixed-rank chain and slot or recursor facts. |
| `nested-spec-nil`, `nested-spec-ctor-nil`, `nested-spec-ctor-step`, `nested-spec-member`, `nested-spec-root` | A block emits each step of its specification chain once. The full facts include the accumulated axiom sets and computed digests. |

The first full workspace run caught an outdated assumption in the eta domain negative test. Its removed domain equality also serves an earlier `check-app`. The native test now exercises a missing field, an otherwise well-formed eta lookup at an unprovided rank, and removal of the shared provider. The circuit test isolates that same eta lookup and checks the expected lookup failure in CPU proving. The targeted replay and proving tests passed with eight Rayon threads.

The implementation review also checked the test-only rank fallbacks. The existing negative tests assert the expected rejection at the named rule or missing premise, which detects a forged case becoming valid or failing at a different check. The type shortcut copies the current native options and parameter scope and requires an existing provider of the full native result.

## Unconditional strict root

The matched 3,450 units cover 3,911 declarations. The pipeline created and verified each K, link and join artifact from an empty output directory. The final root was `[1097097418,1269071673,1556422623,753218705,1673030417,30126940,1297721935,1509228897]`. The verifier accepted `Nat.add_assoc`, `Array.ext` and `Bool.and_assoc` in default mode with an empty allowed-axiom list and empty before basis. [Proof stages, resource peaks, and verified openings](certificate-reuse/strict-proof.json).

| Stage, wall seconds at eight Rayon threads | S2 | S3 |
|---|---:|---:|
| Plan | 282.86 | 247.53 |
| Certificate workers | 395.37 | 343.99 |
| K | 1,154.43 | 933.42 |
| Link | 712.07 | 589.04 |
| Join, including lifts | 756.99 | 705.96 |
| Final verification job | 10.34 | 10.42 |
| Cold pipeline including worker launches | 3,046.04 | 2,595.49 |

The first proved batch contains 52 distinct type-checking facts that each serve as premise zero for at least two simple admissions. For example, zero-based row 2,435 is the sole provider of `Check(267,12617)`, at rank 1. Twelve admissions use it directly, including slots 34 and 36 at ranks 129 and 136. The same batch checks the inductive blocks for `Subtype` and `Nonempty`.

The pipeline saved 450.55 seconds (14.8%). Its comparison excludes the separate plan and consumer-opening checks on both sides. The final S3 proof is 333,946 bytes.

## Refilling batches on measured work

The first S3 plan charged each unit its standalone rows and expressions. Its 17 packed batches used 130,009–171,860 rows apiece. The refilled planner produced 12 batches and 2,575,267 rows for exactly the same 3,450 units and 3,911 export addresses. Eleven batches used 193,581–243,798 rows. The last used 103,030. Eight candidate groups exceeded the 10,240 MiB ceiling on actual K trace padding, with estimates from 10,279 to 10,829 MiB. [Per-batch rows, memory estimates and rejected trials](certificate-reuse/matched-plans.json).

The planner charges the full cost of the largest singleton in each dimension and three quarters of the remaining work when proposing an initial group. After a successful replay it can extend the measured group and replay once more. A failed trial can try a shorter prefix. The dependency-ordered final pass reuses checked boundaries and tests every external import. A preliminary version started from conservative singleton sums and used two refill rounds. It took 486.97 s and produced 13 batches with 2,577,077 rows. The final planner took 452.52 s with a peak RSS of 2,202,540 KiB, against 247.53 s and 1,796,108 KiB before refilling. Both S3 planner timings used eight Rayon threads on CPUs 8–15.

## Cold pipeline with refilled batches

The 12-batch run took 1,797.41 s (29.96 min) with eight Rayon threads on CPUs 8–15. This saved 798.08 s against the 17-batch recorder run and 1,248.63 s against S2. Including measured planning, the three wall times were 3,328.90 s for S2, 2,843.02 s for the initial S3 plan and 2,249.93 s after refilling. The largest K worker used 7.71 GiB under the 10 GiB ceiling. All jobs began with empty stage caches. The final proof and each of the three default-mode theorem openings verified with an empty before basis. The verifier rejected the mismatched theorem address. [Verified openings, timings and peak bytes](certificate-reuse/refilled-strict-proof.json).

| Stage at eight Rayon threads | S2 seconds | Initial S3 seconds | Refilled S3 seconds |
|---|---:|---:|---:|
| Plan | 282.86 | 247.53 | 452.52 |
| Certificate | 395.37 | 343.99 | 250.49 |
| Kernel | 1,154.43 | 933.42 | 676.32 |
| Link | 712.07 | 589.04 | 404.87 |
| Join | 756.99 | 705.96 | 446.94 |
| Final verification | 10.34 | 10.42 | 10.21 |
| Cold pipeline | 3,046.04 | 2,595.49 | 1,797.41 |

The independent reader found zero repeated conclusions among 2,575,267 rows. The highest rank was 3,511 (12 bits). Rerunning the recorder on these twelve groups reproduced every certificate supplied to K. Emission took 188.42 s in total on CPUs 0–7 with eight Rayon threads, sharing those CPUs with native coverage workers. [Per-rule census](certificate-reuse/refilled-after-by-rule.ndjson.gz) and [per-batch emission measurements](certificate-reuse/batch-emission.json).

The final proof occupies 430,122 bytes. Its after root is `[247881354,1791878664,28894453,453837237,1405060766,1872678062,1207441629,1347070253]`. The public addresses match the earlier plans. The changed batch boundaries determine the new commitment tree.

## Native coverage of all Init

The first S3 pass used eight native workers, eight Rayon threads per worker, a 32,768-live-row cap, 120 s per unit and 1,350 MiB of private memory per worker. It classified all 58,547 units and 59,979 declarations in 10,714.24 s under concurrent CPU load. Reference replay and the original export commitment matched for 54,474 units containing 55,906 declarations. The remaining 4,073 units hit resource limits, including 3,674 on live rows, 392 on time and seven on private memory. The scan recorded zero kernel, replay or recorder failures. This pass ran from the positional recorder at `f62ed46`. The later review changes are in `6aae57c`.

The coordinator closed the measurement campaign at 20:45 UTC on 2026-11-20. The first pass alone supplies the strict eligibility figures below. All 4,073 capped units were simple declarations. Strict dependency closure excludes a further 18,242 declarations. The 36,314 eligible units publish 37,664 declarations, with zero assumptions. The largest first-pass blockers by declarations released if that unit alone fits are `Nat.bitwise._unary.eq_def` (index 2493, 546), `LawfulMonad.mk'` (1579, 331) and `Int.mul_add` (941, 284). The separate paired blocker table above uses the companion report's ranking. [Complete first-pass unit records](certificate-reuse/init-units.ndjson.gz) and [all first-pass blockers](certificate-reuse/first-scan-blockers.ndjson.gz).

| Full strict Init estimate at 250,000 rows and 10,240 MiB | Batches | Eligible declarations | Estimated hours with 8 Rayon threads |
|---|---:|---:|---:|
| S2, section 10.19 | 263 | 37,397 | 12.26 |
| Before S3, companion raised-cap records | 1,369 | 49,058 | 63.45 |
| S3 first pass, summed singleton work | 237 | 37,664 | 11.06 |
| S3 first pass, projected from measured refill | **169** | **37,664** | **8.79** |

The summed-singleton estimate took 14.00 s. For refilled packing, the 3,450 matched units have 4,208,988 singleton rows in the first pass. The full eligible set has 59,048,085, or 14.029 times the matched volume. Applying this ratio to 12 checked batches and rounding up gives 169 batches and about 36.13 million packed rows. The projected planning time is 452.52 s × 14.029, or 105.81 min. The projected pipeline is 1,797.41 s × 169/12, or 7.03 h. Together they give 8.79 h. The projection assumes comparable reuse, trace padding and fixed job cost across the two selections. Coverage comes directly from the first-scan planner's strict dependency closure. Exact batch boundaries, padding and kernel-discovered imports for the full selection would require replay. The estimated planning time exceeded the coordinator's 20-minute allowance, so the full refilled plan uses this projection. The 12-batch matched run above is the verified root. [Projection inputs, formula and planner output](certificate-reuse/full-estimate.json).

The coordinator stopped the raised-cap retries and the second pass over first-pass successes. The interrupted general retry retained 856 unit records, including 670 successes, 159 wall limits and 27 live-row limits. All 8,142 retained reconfirmations on the reviewed binary matched the first pass's row count and export root. The progress log reached 10,000 classifications. The temporary SQLite spool also held out-of-order results beyond the retained prefix when the worker stopped. Those individual reconfirmation records are unavailable. Each of the 58,547 original first-pass observations is retained. The partial retries and earlier targeted high-cap runs are evidence about individual units. They do not enter the 37,664-declaration selection. [Retained pass records and summaries](certificate-reuse/scan-passes.tar.gz).

**Open performance item.** Nine of the ten largest measured units took longer to emit on the new recorder, even though each produced fewer rows. Unit 3566 rose from 267.17 to 400.92 s and unit 44212 from 10.99 to 14.55 s. The exception, `Lean.Grind.Ring.OfSemiring.mul_helper`, fell from 19.06 to 10.42 s. The timings used one coverage worker with eight Rayon threads under differing host load.

A follow-up timed six emissions of unit 44212 with the export loaded once, eight Rayon threads on CPUs 8–15 and no competing build or proof job. With the typing shortcut enabled, emission took 13.8581, 14.1609 and 14.3402 s. With a local switch bypassing native re-inference, it took 14.2904, 14.2109 and 14.4115 s. Each certificate had 295,249 rows and passed reference replay outside the timed interval. A counter immediately before the switch and oracle call stayed at zero in all six runs. Native re-inference therefore contributed none of this unit’s emission time. The cause of its slowdown and the cost on other units remain open. [Six-run timing record](certificate-reuse/oracle-isolation.txt).

## Closing checks

The final implementation passed `cargo fmt --all -- --check` and `cargo clippy --workspace --release --all-targets -- -D warnings`. The closing release workspace suite passed 437 tests with zero failures and one ignored, including the corrected eta negative tests. The previous total was 424 passed and one ignored. The run took 2,333.06 s on CPUs 8–15 with eight Rayon threads, one test at a time, two build jobs, a 10 GiB memory scope and swap disabled. Every code and test file at closure matches the one used by this run. The regenerated cache and pre-hash values for K, L, J0 and J match all four S2 pairs. [Workspace result](certificate-reuse/workspace-result.txt) and [closing pins](certificate-reuse/key-pins.json).
