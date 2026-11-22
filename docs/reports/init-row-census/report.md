# Init row census: unsplit K sizes and prover RAM

Date: 2026-11-21/22. Question from the owner: what is the largest number of rows an `Init`
declaration needs, and how much RAM would a prover need to prove `Init` declarations whole,
without splitting? Is a 192 GB machine enough?

**Unit 48690 is the largest Init declaration by counted rule rows and probably
the largest by prover RAM.** Its completed count is **6,656,030 rows**. The
large-unit regression predicts **1.83 billion padded cells and 206.8 GB**
unsplit. Its exact layout and peak prover memory have yet to be measured.

**Unit 4411 has the largest replayed certificate and measured layout.** The
private proof of `Array.extract_append` has 1,885,335 rows and 485,083,524
padded K cells. Its estimated 53,513 MiB (52.26 GiB, 56.11 GB) covers every
replayed singleton. Both 64 GB and 192 GB therefore cover 58,546 recorded
units, 59,978 local names and **59,977 of 59,979 names** after dependency
closure. Unit 48690 and its dependant, `String.fromUTF8Lossy_surrogate_append`,
still lack a complete replay chain.

Among locally recorded names the 99%, 99.9% and 100% thresholds are 5,298, 13,459 and 53,513 MiB
(about 5.56, 14.11 and 56.11 GB).
On the 59,977 names with a recorded closure, all three thresholds are
56.11 GB. The two largest traces both round to 53,513 MiB and occur in the
closures of 3,284 distinct names. All RAM figures use the measured trace
sizes and the extrapolated prover-memory formula. Every recorded trace met
the current K key's table-height, stacked-width and interaction bounds.
[Per-unit ledger](g7/units.ndjson.gz), [rankings and thresholds](g7/summary.json).

The shared three-hour clock started at 00:37:49 UTC. The final recorder began
at 01:02:22 and layout measurement finished at 02:29:24, **1 h 51 min 35 s**
including the pilots. Pass 1 attempted all 58,547 units in 1,217.31 s.
Five hit the private-memory limit. Pass 2 recovered 4411, 4414, 42535 and
50247 in its 180.49 s run. The measured peak cgroup charges of the two
recording scopes were 14.88 and 12.59 GiB. Trace sizing began after recording,
with aggregate scope limits at or below 18 GiB. Systemd recorded memory peaks
for all 239 sizing scopes. The largest sum of peaks among overlapping scopes
was 10,478,768,128 bytes (9.76 GiB), attained by the single scope sizing the
largest traces. The journal dates the first pilot's start to 00:37:49.185 and
the final sizing scope's completion to 02:29:23.574. All 58,546 certificates
produced layouts. No G7 cell count had to be imputed.
[Pass limits and remaining lists](g7/run.json), [timestamped scope accounting](g7/scope-accounting.json.gz).

The pass summaries identify the driver checkout at a28cfa8 and a836c27.
Both used the frozen b4f87b8 recorder binary, SHA-256 135419373f1b25b1942db765d05649cb75a2a50d9861e276044f1edc51aa0ba1.
The Rust changes between the worker source and those checkouts were formatting.
[Binary identities and standalone pin results](g7/verification.json).

G7 uses the recorder at `b4f87b8`. The first census used `8ebaed1`. Its
projection-headed equality search unfolded symbolic subtraction through
4,096 levels in unit 3679. The prototype reduced that certificate from
2,455,939 rows to 77,091 and recovered nine units that had exhausted 12 GiB.
The final recorder uses 76,950 rows for 3679. [Original diagnosis](../../../target/g-run/row-anomaly.md),
[kernel comparison audit](../reviews/g7-dispositions.md), [first census](#before-g7-as-measured-at-8ebaed1).

## G7 census results

### Distribution of measured work

| Percentile | Rule rows | Store rows | Padded cells | Record seconds | Worker peak MiB | Rule rows per port call |
|---|---|---|---|---|---|---|
| 50% | 982 | 641 | 694,852 | 0.015711 | 1,765.1 | 3.507 |
| 90% | 9,349 | 5,681 | 4,544,780 | 0.171893 | 3,023.3 | 5.491 |
| 99% | 113,321 | 59,804 | 33,716,962 | 1.460733 | 3,430.1 | 9.281 |
| 99.9% | 295,624 | 153,460 | 110,262,984 | 4.858359 | 3,567.6 | 22.434 |
| Maximum | 1,885,335 | 968,610 | 485,083,524 | 39.335516 | 5,404.1 | 50.481 |

Each column is ranked independently. Store rows sum the individual stores in each certificate. Recording time includes replay. Peak worker memory is cgroup charge including cache. These percentiles cover successful requests.

### Before and after for the diagnosed declarations

The port denominator counts calls to infer, whnf, whnf_core and is_def_eq_core. Native milliseconds are the median of seven admissions under fresh theorem names in the imported Init environment. The harness reuses each declaration's levels, type and value. Import and harness startup are outside the timed calls. A dagger marks before rows reused from the historical first-pass scan. Other numeric before rows were recorded during the first census. Every numeric G7 row count is a fresh recording.

| Unit | Before rows | G7 rows | Port calls | Rows/call | Native ms | Rows/ms |
|---|---|---|---|---|---|---|
| 210 | 4,621 † | 4,196 | 1,197 | 3.505 | 0.58 | 7,259 |
| 2715 | 13,967 † | 11,458 | 3,305 | 3.467 | 1.56 | 7,363 |
| 6315 | 22,425 | 12,474 | 29,940 | 0.417 | 8.43 | 1,480 |
| 3657 | private-mib | 55,702 | 10,776 | 5.169 | 5.90 | 9,447 |
| 3679 | 2,455,939 | 76,950 | 15,991 | 4.812 | 6.98 | 11,017 |
| 4055 | 1,751,301 | 2,399 | 605 | 3.965 | 0.27 | 8,740 |
| 4213 | 2,040,885 | 2,338 | 579 | 4.038 | 0.26 | 9,034 |
| 4232 | private-mib | 46,272 | 9,783 | 4.73 | 4.23 | 10,931 |
| 4280 | 2,185,799 | 2,399 | 605 | 3.965 | 0.27 | 8,934 |
| 26605 | 439,733 | 241,729 | 58,268 | 4.149 | 28.82 | 8,388 |
| 7993 | 550,480 | 375,865 | 110,733 | 3.394 | 55.70 | 6,748 |
| 21384 | 3,956,623 | 8,137 | 2,901 | 2.805 | 1.66 | 4,894 |
| 25284 | 3,479,658 | 8,284 | 2,955 | 2.803 | 1.43 | 5,791 |
| 29513 | 4,333,934 | 475,386 | 103,136 | 4.609 | 32.24 | 14,746 |
| 29510 | 1,490,208 | 289,327 | 47,097 | 6.143 | 30.70 | 9,424 |
| 22756 | 204,256 | 204,256 | 11,321 | 18.042 | 4.27 | 47,864 |
| 3999 | 2,077,859 | 1,124,043 | 342,365 | 3.283 | 181.61 | 6,189 |
| 4006 | 1,620,532 | 960,802 | 234,115 | 4.104 | 137.74 | 6,976 |
| 42535 | 2,704,420 | 1,861,954 | 508,669 | 3.66 | 307.80 | 6,049 |
| 4400 | 1,691,690 | 897,606 | 258,015 | 3.479 | 134.24 | 6,687 |
| 4411 | 2,711,192 | 1,885,335 | 506,936 | 3.719 | 310.64 | 6,069 |
| 4414 | 2,467,006 | 1,234,177 | 276,020 | 4.471 | 165.98 | 7,436 |

### Largest single-unit traces

The table includes the top 30 by measured cells and any additional units among the top 30 by rule rows. Stacked cells equal the measured stacked width times 2²⁴, bounded by 2³⁵. The row column gives the tallest individual AIR. The final column includes all VK height constraints. The [per-AIR layouts](g7/largest-layouts.ndjson.gz) give AIR index, padded rows, width and interactions per row for each present table.

| Cell rank | Row rank | Unit and declaration | Rule rows | Cells | Native ms | Rows/ms | Stacked cells | Max rows | Interactions | Key fits |
|---|---|---|---|---|---|---|---|---|---|---|
| 1 | 1 | 4411 `_private.Init.Data.Array.Extract.0.Array.extract_append._proof_1_1` | 1,885,335 | 485,083,524 | 310.64 | 6,069 | 486,539,264 | 1,048,576 | 170,898,800 | pass |
| 2 | 2 | 42535 `_private.Init.Data.Vector.Extract.0.Vector.extract_append._proof_1` | 1,861,954 | 485,082,998 | 307.80 | 6,049 | 486,539,264 | 1,048,576 | 170,898,544 | pass |
| 3 | 3 | 50247 `_private.Init.Data.Vector.Extract.0.Vector.extract_extract._proof_1` | 1,397,995 | 439,008,682 | 218.62 | 6,395 | 452,984,832 | 1,048,576 | 159,625,680 | pass |
| 4 | 4 | 4414 `_private.Init.Data.Array.Extract.0.Array.extract_append._proof_1_4` | 1,234,177 | 432,908,548 | 165.98 | 7,436 | 436,207,616 | 1,048,576 | 161,776,272 | pass |
| 5 | 5 | 3999 `_private.Init.Data.Array.Extract.0.Array.extract_append_extract._proof_1_1` | 1,124,043 | 425,231,396 | 181.61 | 6,189 | 436,207,616 | 1,048,576 | 155,542,704 | pass |
| 6 | 6 | 36196 `_private.Init.Data.Vector.Extract.0.Vector.extract_append_extract._proof_1` | 1,101,984 | 425,226,518 | 180.96 | 6,090 | 436,207,616 | 1,048,576 | 155,540,656 | pass |
| 7 | 11 | 4400 `_private.Init.Data.Array.Extract.0.Array.extract_extract._proof_1_1` | 897,606 | 264,377,332 | 134.24 | 6,687 | 268,435,456 | 524,288 | 87,505,888 | pass |
| 8 | 8 | 22541 `_private.Init.Data.BitVec.Lemmas.0.BitVec.getMsbD_extractLsb._proof_1_4` | 964,754 | 242,246,618 | 129.73 | 7,437 | 251,658,240 | 524,288 | 85,873,424 | pass |
| 9 | 7 | 46374 `_private.Init.Data.Array.Extract.0.Array.extract_reverse._proof_1_2` | 1,016,331 | 242,246,452 | 139.94 | 7,263 | 251,658,240 | 524,288 | 85,873,440 | pass |
| 10 | 10 | 53461 `_private.Init.Data.Array.Extract.0.Array.extract_add_left._proof_1_2` | 940,481 | 241,289,956 | 134.25 | 7,005 | 251,658,240 | 524,288 | 85,046,000 | pass |
| 11 | 9 | 4006 `_private.Init.Data.Array.Extract.0.Array.extract_append_extract._proof_1_3` | 960,802 | 240,840,004 | 137.74 | 6,976 | 251,658,240 | 524,288 | 84,838,480 | pass |
| 12 | 12 | 41059 `_private.Init.Data.Vector.Extract.0.Vector.extract_reverse._proof_1_1` | 764,528 | 225,448,522 | 105.69 | 7,234 | 234,881,024 | 524,288 | 81,896,688 | pass |
| 13 | 13 | 4413 `_private.Init.Data.Array.Extract.0.Array.extract_append._proof_1_3` | 687,063 | 225,079,068 | 90.60 | 7,583 | 234,881,024 | 524,288 | 81,797,664 | pass |
| 14 | 15 | 17090 `_private.Init.Data.List.ToArray.0.List.insertIdx_toArray._proof_1_8` | 616,666 | 221,926,780 | 89.38 | 6,900 | 234,881,024 | 524,288 | 81,110,880 | pass |
| 15 | 14 | 55057 `_private.Init.Data.Vector.Extract.0.Vector.extract_add_left._proof_1` | 684,460 | 219,817,366 | 99.19 | 6,900 | 234,881,024 | 524,288 | 79,902,832 | pass |
| 16 | 16 | 22538 `_private.Init.Data.BitVec.Lemmas.0.BitVec.getMsbD_extractLsb._proof_1_1` | 591,664 | 213,454,938 | 78.64 | 7,524 | 218,103,808 | 524,288 | 78,336,192 | pass |
| 17 | 17 | 41057 `_private.Init.Data.Vector.Extract.0.Vector.extract_reverse._proof_1` | 591,484 | 212,068,794 | 89.56 | 6,604 | 218,103,808 | 524,288 | 77,677,808 | pass |
| 18 | 22 | 42372 `_private.Init.Data.Int.DivMod.Lemmas.0.Int.add_one_tdiv._proof_1_1` | 535,459 | 140,225,998 | 93.74 | 5,712 | 150,994,944 | 262,144 | 44,353,680 | pass |
| 19 | 18 | 17750 `_private.Init.Data.Dyadic.Basic.0.Dyadic.toRat_add._proof_1_15` | 562,924 | 135,662,682 | 74.55 | 7,551 | 150,994,944 | 262,144 | 45,390,864 | pass |
| 20 | 19 | 17731 `_private.Init.Data.Dyadic.Basic.0.Dyadic.toRat_mul._proof_1_6` | 543,142 | 134,329,210 | 71.62 | 7,583 | 150,994,944 | 262,144 | 44,779,984 | pass |
| 21 | 21 | 18394 `Lean.Grind.Ring.OfSemiring.mul_helper` | 537,989 | 134,167,602 | 82.35 | 6,533 | 134,217,728 | 262,144 | 45,277,264 | pass |
| 22 | 20 | 22540 `_private.Init.Data.BitVec.Lemmas.0.BitVec.getMsbD_extractLsb._proof_1_3` | 540,750 | 134,073,370 | 78.84 | 6,858 | 134,217,728 | 262,144 | 45,008,224 | pass |
| 23 | 23 | 46383 `_private.Init.Data.Array.Extract.0.Array.reverse_extract._proof_1_3` | 492,759 | 128,489,044 | 65.16 | 7,562 | 134,217,728 | 262,144 | 43,684,416 | pass |
| 24 | 26 | 29513 `Char.succ?_eq` | 475,386 | 127,599,702 | 32.24 | 14,746 | 134,217,728 | 262,144 | 47,681,744 | pass |
| 25 | 24 | 4005 `_private.Init.Data.Array.Extract.0.Array.extract_append_extract._proof_1_2` | 490,354 | 126,579,356 | 66.18 | 7,410 | 134,217,728 | 262,144 | 43,042,368 | pass |
| 26 | — | 14937 `_private.Init.Data.Iterators.Lemmas.Combinators.Monadic.FilterMap.0.Std.IterM.toList_filterMapWithPostcondition_filterMapWithPostcondition'` | 283,506 | 123,233,200 | 39.20 | 7,232 | 134,217,728 | 262,144 | 38,385,488 | pass |
| 27 | — | 7851 `_private.Init.Data.Array.Lemmas.0.Array.toList_reverse.go._unary` | 318,179 | 122,343,698 | 47.97 | 6,633 | 134,217,728 | 262,144 | 39,453,952 | pass |
| 28 | 25 | 4412 `_private.Init.Data.Array.Extract.0.Array.extract_append._proof_1_2` | 475,618 | 121,657,148 | 61.53 | 7,730 | 134,217,728 | 262,144 | 42,964,832 | pass |
| 29 | 30 | 57447 `_private.Init.Data.Nat.Lemmas.0.Nat.sub_max_sub_left._proof_1_1` | 420,279 | 121,148,386 | 58.39 | 7,198 | 134,217,728 | 262,144 | 41,905,072 | pass |
| 30 | 27 | 17751 `_private.Init.Data.Dyadic.Basic.0.Dyadic.toRat_add._proof_1_16` | 457,880 | 120,574,618 | 64.55 | 7,093 | 134,217,728 | 262,144 | 42,453,232 | pass |
| — | 28 | 29806 `_private.Init.Data.Range.Lemmas.0.Std.Legacy.Range.size_eq._proof_1_2` | 450,032 | 120,287,018 | 59.52 | 7,562 | 134,217,728 | 262,144 | 42,595,664 | pass |
| — | 29 | 53431 `_private.Init.Data.List.Nat.TakeDrop.0.List.take_add._proof_1_1` | 432,398 | 119,098,488 | 62.31 | 6,940 | 134,217,728 | 262,144 | 41,394,928 | pass |

### RAM and dependency closure

| Decimal GB | Largest by cells | Largest by rule rows | Units | Local names | Closed names |
|---|---|---|---|---|---|
| 30 | 22541 | 46374 | 58,539 | 59,971 | 56,421 |
| 64 | 4411 | 4411 | 58,546 | 59,978 | 59,977 |
| 128 | 4411 | 4411 | 58,546 | 59,978 | 59,977 |
| 192 | 4411 | 4411 | 58,546 | 59,978 | 59,977 |
| 256 | 4411 | 4411 | 58,546 | 59,978 | 59,977 |
| 512 | 4411 | 4411 | 58,546 | 59,978 | 59,977 |

| Binary GiB | Largest by cells | Largest by rule rows | Units | Local names | Closed names |
|---|---|---|---|---|---|
| 30 | 4400 | 46374 | 58,540 | 59,972 | 56,429 |
| 64 | 4411 | 4411 | 58,546 | 59,978 | 59,977 |
| 128 | 4411 | 4411 | 58,546 | 59,978 | 59,977 |
| 192 | 4411 | 4411 | 58,546 | 59,978 | 59,977 |
| 256 | 4411 | 4411 | 58,546 | 59,978 | 59,977 |
| 512 | 4411 | 4411 | 58,546 | 59,978 | 59,977 |

Every RAM estimate uses 1,700 MiB plus 112 bytes per padded cell. The closed columns require every recorded dependency to fit individually. The rows and members for any decimal capacity can be enumerated with `tables-g7.py --names 192`, adding `--closed` and/or `--modeled` as needed. Add `--blocked` for the complementary names and each unit responsible.

At 30 GB the following measured units exceed local RAM. 3999, 4400, 4411, 4414, 36196, 42535, 50247.

| Population | Names | 99% GiB / GB | 99.9% GiB / GB | 100% GiB / GB |
|---|---|---|---|---|
| Measured local | 59,978 | 5.17 / 5.56 | 13.14 / 14.11 | 52.26 / 56.11 |
| Measured closures | 59,977 | 52.26 / 56.11 | 52.26 / 56.11 | 52.26 / 56.11 |

### Unrecorded units

| Unit and declaration | Phase | Limit or refusal | Affected names including own |
|---|---|---|---|
| 48690 `_private.Init.Data.String.Lemmas.Lossy.0.String.fromUTF8Lossy_surrogate_append._proof_1_10` | emit | private-mib (12288) | 2 |

Each affected name and its provider index are in [the compressed blocker ledger](g7/blocked.ndjson.gz).

Unit 48690 is the private UTF-8 surrogate lemma used by unit 48703,
`String.fromUTF8Lossy_surrogate_append`. Native Lean took 572.11 ms
(seven-run median). The port accepted it in 939,580 decision calls,
including 876,333 calls to whnf_core. It performed 239,726 beta reductions,
117,571 delta reductions, 24,931 iotas, 10,898 natural operations and
3,515,068 term visits. In the second census pass, witness emission reached
12,606,332 KiB sampled private memory after 40.34 s.

Two diagnostic recordings stopped at 500,000 and 4,000,000 live rows and
captured the active derivation. At the second stop, 2,591,316 rows were
instantiation rules, 409,951 were red-trans and 386,638 were red-app.
The stack was composing reductions through iota. Bool.rec accounted for
9,801 of the 13,600 iotas, Decidable.rec for 2,458 and Option.rec for 1,210.
Both snapshots contained exactly the 97 delta constants unfolded by the
port. The later snapshot retained 2,845,800 undo entries and sampled
6,000,720 KiB of private memory. The limiting operation was retaining the
instantiation and reduction witnesses while evaluating the surrogate
case. The independent verifier found that native time and port calls were
respectively 1.84 and 1.85 times those of 4411. Its snapshot used 6.2 GB
at four million live rows. Linear extrapolation suggested more than eight
million unfinished rows at 12 GiB and **220–380 GB** for an unsplit proof.
Those were the verifier's estimates from partial emission. The match of all
97 unfolded constants with the port ruled out the earlier projection anomaly.
[Independent verification, section G](../reviews/g7-independent-verification.md#g-unit-48690).

The count-only recorder completed the same derivation, including provider
deduplication, speculative rollback and the materializer's 21 constructor-parent
and 287 digest openings. It retained **6,656,030 rule rows**. Full certificate
histograms on 4055, 3679 and 4411 agreed with count-only mode in every bin.
GNU time reported 48.45 seconds wall time and 3,664,064 KiB peak RSS inside
a 9.5 GB scope with swap disabled, including export loading. The observed
high-water mark before materialization was 6,655,722 live rows. This directly
supersedes the verifier’s eight-million-live-row inference. The diagnostic
produced no certificate for 48690, so its dependency-closed
status in the census and strict forecasts stays as recorded.

| Operation | 48690 | 4411 |
|---|---:|---:|
| Rule rows per decision call | 7.08 | 3.72 |
| Instantiation rule rows | 4,307,178 | 1,079,298 |
| Instantiation rows per port beta | 17.97 | 13.62 |
| Retained red-beta / port beta | 485,561 / 239,726 | 137,663 / 79,237 |
| Retained red-iota / port iota | 22,883 / 24,931 | 11,213 / 13,125 |

Instantiation while composing iota reductions accounts for much of the cost.
Instantiation rules make up 64.7% of the final total. The median for recorded
units of at least 100,000 rows is 4.4 rows per call. Unit 48690 falls within
the G7 comparison band of 4–8, with the existing single-argument beta and
substitution witnesses. The count gives no evidence of a new out-of-band
comparison step.

The G7 log-log fit on 784 measured large layouts predicts
`ceil(exp(6.12835143 + 0.96742969 × ln(6,656,030)))` = **1,830,165,077
padded cells** using the full-precision coefficients. At 1,700 MiB plus
112 B/cell this is **197,183 MiB (192.56 GiB, 206.76 GB)**. Both cell count
and RAM are extrapolations. The census has no measured layout or key-ceiling
check for this unit.
[Regression coefficients](g7/summary.json), [counted histogram](g7/count-only-48690.json),
[live snapshots](g7/limit-48690.json), [port counters](g7/port-steps.ndjson),
[native timings](g7/native.ndjson).

<details>
<summary>Final count by rule kind for 48690</summary>

| Rule | Rows | Rule | Rows |
|---|---:|---|---:|
| `abs-app` | 41 | `linsta-snoc` | 23 |
| `abs-hit` | 6 | `linstl-max` | 1 |
| `abs-lam` | 4 | `linstl-param` | 13 |
| `abs-pi` | 9 | `linstl-skip` | 3 |
| `abs-skip` | 54 | `linstl-succ` | 9 |
| `adm-thm` | 1 | `lz-imax` | 3 |
| `apps-nil` | 22,926 | `lz-zero` | 1 |
| `apps-snoc` | 58,134 | `nat-add-nil` | 8,563 |
| `check-app` | 66 | `nat-add-snoc` | 8,601 |
| `check-const` | 24 | `nat-logic-nil` | 2,209 |
| `check-fvar` | 2 | `nat-logic-step` | 2,209 |
| `check-lam` | 11 | `nat-power-even` | 5 |
| `check-nat` | 5 | `nat-power-odd` | 1 |
| `check-pi` | 4 | `nat-power-zero` | 1 |
| `concat-nil` | 43,626 | `nat-product-complete` | 2 |
| `concat-snoc` | 4,290 | `nat-product-inner-start` | 1 |
| `ctor-parent` | 21 | `nat-product-inner-step` | 2 |
| `defeq-app` | 5 | `nat-product-small` | 8 |
| `defeq-pi` | 10 | `nat-product-start` | 2 |
| `defeq-red` | 32,451 | `nat-product-step` | 1 |
| `defeq-sort` | 2 | `nat-shift-left` | 66 |
| `defeq-symm` | 4 | `nat-shift-nil` | 33 |
| `digest` | 287 | `red-app` | 644,294 |
| `get-last` | 153,871 | `red-beta` | 485,561 |
| `get-prev` | 13,202 | `red-delta` | 97 |
| `inst-app` | 1,618,666 | `red-iota` | 22,883 |
| `inst-lam` | 572,268 | `red-nat-add` | 96 |
| `inst-let` | 10,466 | `red-nat-beq-true` | 96 |
| `inst-pi` | 142,391 | `red-nat-ble-false` | 2,048 |
| `inst-proj` | 18,273 | `red-nat-ble-true` | 4,096 |
| `inst-skip` | 1,648,080 | `red-nat-land` | 193 |
| `inst-var` | 297,034 | `red-nat-lor` | 2,080 |
| `leq-imax-l0` | 2 | `red-nat-mod` | 142 |
| `leq-zero` | 3 | `red-nat-pow` | 2 |
| `lget-last` | 8 | `red-nat-shift-left` | 33 |
| `lget-prev` | 5 | `red-nat-succ` | 64 |
| `linst-app` | 247 | `red-nat-succ-lit` | 2,112 |
| `linst-const` | 65 | `red-nat-zero` | 1 |
| `linst-lam` | 169 | `red-proj` | 18,270 |
| `linst-pi` | 36 | `red-trans` | 685,720 |
| `linst-proj` | 1 | `red-zeta` | 8,192 |
| `linst-skip` | 203 | `spine-app` | 121,268 |
| `linst-sort` | 14 | `spine-head` | 31 |
| `linsta-nil` | 7 |  |  |

</details>

### Rows per decision call

19,642 of 58,546 recordings are within 4–8 rows per port call. For the other 38,904 recordings the per-unit ledger gives the two leading rule families, three leading rules and the decision-call counts.

| Leading retained row family outside 4–8 | Units |
|---|---|
| substitution and abstraction | 38400 |
| typing | 364 |
| digest | 99 |
| declaration and inductive admission | 21 |
| lam-prefix-step | 17 |
| universe comparisons | 2 |
| reduction and equality | 1 |

### Strict coverage and modeled proof cost

| Run | Evidence floor | Model | Jeffreys median (95%) | Uniform median (95%) | Actually proved |
|---|---|---|---|---|---|
| G6 | 4,071 | 40,842 | 52,316 (47,107–53,970) | 50,687 (46,032–53,596) | 1,683 |
| G7 | 54,315 | 54,315 | 55,463 (54,337–56,197) | 55,501 (54,362–56,196) | 1,683 |

| Scenario | Logical batches | Proofs | Proof-hours | End-to-end hours |
|---|---|---|---|---|
| G6 · 10 GiB / 250k rows | 1,861 | 9,111 (6,512–11,905) | 97.5 (75.2–123.5) | 127.5 (101.9–158.2) |
| G7 · 10 GiB / 250k rows | 1,440 | 4,531 (4,342–5,307) | 53.0 (51.7–60.9) | 67.9 (66.2–78.3) |
| G7 · 192 GB / 55,463 names (unvalidated) | 52 | 150–270 | 11–19 | 19–28 |
| G7 · 192 GB / all 59,977 reachable names (unvalidated point model) | 59 | 177 | 12.5 | 21.6 |

The independent verifier's ranges for the 192 GB projected-population scenario include sensitivity to charging the sum of the members’ cells. The 30 population draws in count.json vary split outcomes under fixed packing assumptions. [G6 count](../judgment-split/count.json), [G7 model outputs](g7/count.json).

G7 has measured layouts for all 58,546 recorded units, and 58,451 satisfy both the
10 GiB and 250,000-row worker limits. Six additional local fits reuse earlier
evidence. The evidence floor and model coincide because no singleton layout
needed estimation. The posterior still estimates split success for 89 recorded
units outside these fits. Its remaining screened stratum samples have sizes
3, 1 and 4, so their cut probabilities remain uncertain.

The unvalidated 192 GB scenario charges each packed batch 41–70% of the sum of
its members’ measured singleton cells. The largest is modeled at 1.70 billion
cells against 2.88 billion summed. Batches fill RAM with zero headroom. They
carry up to 3,149 imports and 7,277 exports. The largest measured Link had 303
imports and one export. RAM and K time per cell are extrapolated 13 times beyond
the calibration proof. Validation requires one packed K batch of at least one
billion padded cells and one Link with about 3,000 imports.

## Repeating G7

The [diagnostic generators and acceptance commands](g7/generators.md) reproduce
the comparison counters, capped snapshots, constraint checks, K proof
measurements, G4 verification outputs and count-only histogram.

Build the release worker with `cargo build --locked --release -p vlean-coverage
--features census-metrics` and the layout reader with `cargo build --locked
--release -p vlean-plan --example census_cost`. From the repository root run
`python3 docs/reports/init-row-census/rerun.py target/g7/census` with a new
output path. The first two recordings under target/g7/census and target/g7/census-fixed
exposed and measured extra work on units 210, 2715 and 6315. The final run
uses target/g7/census-final and the original 03:37:49 UTC deadline. For a fresh run
the default budget is three hours. The driver finishes both recording passes before starting layout
measurement. Its scopes use up to 18,432 MiB in aggregate and share a
three-hour deadline. The worker writes compressed certificates directly.
To run the standalone row regression against a rebuilt recorder, use
`python3 docs/reports/init-row-census/test-row-counts.py --record NEW_DIRECTORY`.
Per-unit cgroup peaks include retained worker pages and charged file cache.
The sampled private-anonymous-page metric used for the recording limit
remains available for comparison with the original census.

Run `python3 docs/reports/init-row-census/analyze-g7.py target/g7/census
docs/reports/init-row-census/g7`, then `python3
docs/reports/init-row-census/time-largest.py` and `python3
docs/reports/init-row-census/tables-g7.py`. Run `python3
scripts/judgment-split-demo.py --count-strict` to compute the strict forecasts,
then repeat with `--count-strict --check` and `--calibrate-g4 --check` to
check the saved forecasts and the G4 calibration. `tables-g7.py --forecast`
prints the coverage and proof-cost tables from the archived counts. Exact layouts contribute to
the measured table. Where traces could not be built, the separate model fits
log cells against log rows for certificates below and above 100,000 rows.
Its maximum-residual estimate is an empirical sensitivity case.

## G7 unsplit K calibration

Unit 3949 from the retained first census has 543,260 rule rows. With 16 Rayon
threads, `census_prove` replayed its certificate, built a **130,460,776-cell**
trace, proved it in one batch, verified it and checked both public commitments.
The 20 GiB systemd scope had swap disabled. GNU time measured the prover
process at **14,547,428 KiB peak RSS** (14,206.5 MiB). The formula predicts
15,634.7 MiB, 1,428.2 MiB above the measurement. The run took 55.02 seconds
wall time, including 15.17 seconds of trace generation, 37.63 seconds of
proving and 0.074 seconds of verification. The proof serialized to 655,008
bytes. This calibration reuses the old certificate and measures a fresh proof.

The two G7 proof measurements imply a slope of 110.93 bytes per cell.
Extending the straight line through those measurements gives 51,721 MiB
for 4411, compared with the formula's 53,513 MiB, a difference of 3.46%.
For the largest 192 GB model batch the corresponding estimates are 180,070
and 183,105 MiB, differing by 1.69%. The packing model uses all 183,105 MiB.
It reserves nothing beyond the formula's 1,700 MiB intercept. Height effects,
allocator behavior or a superlinear term could change the actual peak.
All whole-unit thresholds above the 130.46-million-cell calibration and both
high-memory batching scenarios are point estimates.

| Production key | SDK preset | l_skip | n_stack | stacked width | VK-specific soundness bits |
|---|---|---:|---:|---:|---:|
| K | app_params_with_100_bits_security(24) | 4 | 20 | 2,048 | 100.089831 |
| Link | leaf_params_with_100_bits_security() | 4 | 17 | 2,048 | 100.011720 |
| Join (J0 and J) | internal_params_with_100_bits_security() | 2 | 17 | 512 | 100.107973 |

K, Link and Join respectively use log blowup 1, 2 and 3, and maximum
constraint degree 3, 4 and 4. WHIR uses unique decoding for K and Link and
list decoding with m = 2 for Join. The respective folding / μ grinding bits
are 5 / 15, 4 / 13 and 18 / 20. All three use BabyBear with a degree-four
extension, k_whir = 4, 20 query-phase grinding bits, maximum log final
polynomial length 10 and a 100-bit security target. LogUp uses the field
order as its interaction bound, log maximum message length 7, and grinding
derived from the PCS list-size bound with a floor of 18 bits.
[Pinned SDK constructors](https://github.com/openvm-org/stark-backend/blob/a6b4761/crates/stark-sdk/src/config/mod.rs),
[LogUp parameter selection](https://github.com/openvm-org/stark-backend/blob/a6b4761/crates/stark-sdk/src/config/log_up_params.rs).

The K ceiling is 2^24 rows per table and 2^35 stacked cells. The lifted
interaction count must stay below 2,013,265,921 and satisfy the VK's trace-height
constraints. The 5.15-bit estimate in DESIGN §8 belongs to the earlier
correctness-test preset. The production K has 224 AIRs, exceeding the
SDK's generic 100-AIR inventory assumption. DESIGN §§8.13 and 10.21 give
the VK-specific estimates above. Key construction checks the 100-bit floor.
[Planner K key generation](../../../crates/vlean-plan/src/pipeline.rs#L236),
[Link engine](../../../crates/vlean-link/src/lib.rs#L124),
[Join key generation](../../../crates/vlean-join/src/lib.rs#L175),
[VK measurements](../g3-keys.json).

## G7 recorder checks

All ten sampled certificates passed the existing K constraint debugger and
reference replay against the pinned importer. The sample comprises 0, 1, 2,
210, 2715, 3657, 3679, 4055, 22756 and 26605. A real unsplit K proof for 3679 took **32.66 s**
wall time inside the 10,240 MiB scope. The prover and verifier accepted its
30,210,046-cell trace and both commitments. Peak RSS was 3,687,736 KiB and
the proof was 566,832 bytes. The census recorder at b4f87b8 reproduced the original seven sample
certificates byte for byte, including the one used for the real proof. The two G4 roots still verify the
three strict target openings already recorded in G4. Their retained SHA-256
digests are f881858e… for 22756 and b2cfbf60… for the shared 26605 / 13263
root. G7 did not regenerate them. The decompressed census certificates match
all ten debugger inputs by SHA-256. The census build passed 362 existing
tests. After review, the complete release suites for vlean-trace,
vlean-refcheck and vlean-circuit passed **368 tests**, including six new
Cargo regressions for projection and congruence order. One existing
production proof test was ignored. A rebuilt release recorder reproduced
all ten debugger inputs byte for byte and all six exact row pins. Every
pre-existing negative assertion was retained.
[Constraint results](g7/air.ndjson), [proof measurements](g7/proofs.json),
[suite command and certificate digests](g7/verification.json),
[retained G4 verification outputs](g7/g4-verifications.json).

The four pairs of production keys were regenerated from separate source
archives of f543221 and b4f87b8 using the same bincode serializer. All eight
files compared equal over their full length. The semantic changes are in the
recorder. The final a16b79f source comparison also returned zero from
`cmp -s` on all eight pairs. [Lengths and SHA-256 for each comparison](g7/keys.json).

For unit 3679 the certificate's red-delta rows name exactly the 172 constants
the decision port unfolded. Nat.sub is absent. The complete certificate uses
27 Nat.rec iotas. Unit 4055 likewise unfolds exactly the port's 26 constants
and has two Nat.rec iotas. The former memory-limit case 3657 unfolds the
same set of 175 constants as the port, with 15 Nat.rec iotas.
[Per-unit comparison](g7/projection-check.json).

### Char.Ordinal and the long telescope

Unit 21384 fell from 3,956,623 to **8,137** rule rows (2,901 port calls,
1.66 ms native median). Unit 25284 fell from 3,479,658 to **8,284** (2,955
calls, 1.43 ms). Together they had only 171 port delta steps. The new
proofs spend most of their rows instantiating terms. Unit 29513 fell from
4,333,934 to **475,386** rows. Here the native kernel took 32.24 ms and the
port used 103,136 calls, including 4,103 iotas and 4,098 literal expansions
as subsidiary events. Unit 29510 took 30.70 ms and 47,097 calls for **289,327**
rows. These last two units perform substantial arithmetic in the decision
phase itself. Each native median uses seven calls with a fresh declaration
name to the Lean 4.36.0 harness.

Unit 22756 retained **204,256** rows on 11,321 port calls. Its 119,677
inst-app, 37,981 inst-skip and 13,818 inst-pi rows contribute 84% of the
certificate. The first two abstraction categories, abs-skip and abs-app,
contribute 9,743 and 5,276 rows. Instantiating the 96-binder telescope one
binder at a time accounts for more rows than abstraction. The port uses
batched substitutions and the denominator excludes its 35,724 substitution
node visits.
[Rule histograms](g7/diagnosis.ndjson), [port events](g7/port-steps.ndjson),
[native timing runs](g7/native.ndjson).

### Kernel work across the recorded population

Of 58,547 admission units, 58,546 replayed against the pinned exporter. All
58,439 units with an archived baseline row count replayed. Of those, 4,563
were measured in the first census, declining from 492,414,068 to 293,464,223
rows (40.4%). For 53,876 the first census reused an earlier recorded row
count. These declined from 118,876,765 to 106,777,327 (10.2%). The original
reuse check found zero mismatches on 698 re-recordings. Across both sources
rows fell from 611,290,833 to 400,241,550 (34.5%). There were 16,017
smaller certificates, 40,409 with the same row count and 2,013 larger ones.
The largest increase was String.toList_empty, 631 reused rows to 9,031 newly measured. Its port decision
performed 87 delta and 18 iota steps and visited 4,725 term nodes. In its
certificate 2,046 rows are inst-skip, 1,938 inst-app and 768 inst-lam.
The 107 newly recordable units add 9,634,149 rows, giving 409,875,699
measured rule rows across the new census.

All 69 units above 20 rows per port call have substitution and abstraction
as their largest retained rule family. Across the 15,193 units with at
least one port iota, the maximum ratio of retained iota rules to port iotas
is 2. For 43,341 units both counts are zero. Twelve Fin/USize bitwise
theorems have four red-iota-eta witnesses apiece and zero port iotas.
The complete corpus has 1,472,519 retained iota rules for 1,624,622 port
iota events. [Outlier indices and per-unit iota exceptions](g7/population-checks.json).

The correlation between log rule rows and log port calls is 0.979. The
median is 3.51 rows per call across all recorded units and 4.38 among
the 784 units with at least 100,000 rows. For those 784, the 10th–90th
percentiles are 3.89–4.90 and 651 are in the originally proposed 4–8
band. Shared providers and reflexive premises keep small witnesses short.
At the other end, Lean.Grind.Config.noConfusionType emits 24,332 rows for
482 calls. Its four largest instantiation rules account for 23,137 rows.
Lean.Grind.Config.mk.inj emits 104,079 rows for 2,954 calls. Its four
largest instantiation rules account for 82,479. The 96-binder family
shows why a single ratio cannot describe every declaration with this
catalogue.

Units 4400, 4411 and 4414 are Array.extract auxiliary theorems. Their
respective row counts are 897,606, 1,885,335 and 1,234,177. Native medians
are 134.24, 310.64 and 165.98 ms. The port made 258,015, 506,936 and
276,020 calls, including 4,648, 13,125 and 8,809 iotas. For 4411 it
visited 2,296,664 term nodes. The corresponding Vector.extract unit 42535
has 1,861,954 rows, 508,669 calls, 13,117 iotas and a 307.80 ms median.
These traces spend hundreds of thousands of rows on instantiation and on
carrying reductions through applications. The decision procedures also
perform substantial work on these declarations.

The complete before and after certificates for 22756 compare byte-for-byte
equal, SHA-256 e3b66ebcfa8c0b3fb93b140eb5422349b1fa26f8b8c9a00a211f14e4c5ae77f0.
Unit 6315 illustrates a separate cost. A kernel decision before argument
witness construction reduced emission from 126.98 to 0.21 seconds, with
the same 12,474 rows and the same rule histogram and export commitment.
[Targeted counters](g7/diagnosis.ndjson), [search timings](g7/search-6315.json),
[native timing runs](g7/native.ndjson).

### Assumptions in the strict-coverage and cost models

The strict count retains the exact G6 publications, packed interface evidence
and measured cuts whose replay interfaces match the pinned importer. It adds a
local whole-unit fit when G7 replay succeeded, a K layout was measured, every
key ceiling passed, the certificate had at most 250,000 rule rows, and the RAM
formula fit the 10,240 MiB worker. A name enters the evidence floor after its
dependencies enter. The graph combines the frozen syntactic dependencies
with the actual replay imports. The model also admits unvisited layouts on
the fresh G7 regression, conditional on the key ceilings. A failed layout
measurement supplies no local fit.

The conditional projection samples whether remaining recorded, non-inductive
units can be cut. Within each G6 stratum it uses the observed cut successes
among screened units still too large to fit whole. Candidates outside the
original strata borrow the pooled screened rate. Units in one stratum share
a beta-drawn success probability and have independent Bernoulli outcomes
given that probability. Each draw reuses a provider's outcome everywhere it
appears in the dependency graph. The two priors are Beta(½,½) and Beta(1,1).
Each uses 1,000 draws with the frozen G6 seed plus one and the 2.5% / 97.5%
order statistics. Old successful cuts remain evidence. A previously timed-out
cut may succeed on a smaller G7 witness. Inductive blocks remain indivisible.

The cost comparison holds the representative Jeffreys-median population fixed
across the 10,240 MiB, 192 GB (decimal), and 192 GiB scenarios. Ready units
are packed in dependency order, preferring newly released dependants. The
first scenario also bounds batches at 250,000 rows. The two high-memory
scenarios fill to RAM alone. The model reserves 1,700 MiB per K process and
charges 112 bytes per padded cell. For a pack it charges the greater of the
largest constituent layout and 83% of (1,000,000 + 160 × summed rows + 256 ×
summed expressions), the G6 median on 17 batches. Singletons use measured
cells when available, then the fresh G7 regression. The G6 106% singleton
factor supplies costs for legacy-only evidence. The model assumes packed
layouts also satisfy the keys' height and interaction bounds. Large-batch
packing, throughput and RAM beyond the calibration point are extrapolations.

As a sensitivity check, the highest interaction count per padded cell in
the singleton census was 0.60926 (rounded up), and the highest table-height
per cell among the 32 ranked layouts was 0.002473 (rounded up). At the
1.70-billion-cell modeled peak, retaining those densities would give about
1.04 billion lifted interactions and a tallest table padded to 2²³. The
limits are 2,013,265,921 and 2²⁴ respectively. Actual packed layouts can
have different densities and must be checked before proving.

A unit requiring cuts reuses its measured G6 pieces when those pieces meet
the worker limits. Otherwise a draw borrows a successful split's ratios of
total piece rows and cells to unsplit size, each floored at one. It divides
the predicted work evenly into enough pieces to meet the limits. The model
charges the donor's measured cut-and-glue time where present and zero where
unavailable. It retains G6's K, Link and Join timing equations, binary
composition with unary lifts, and measured prune time. For example, the
K-only timing equation gives 76.31 s for the 130,460,776-cell calibration
and 44.18 s for unit 3679. The measured proving phases took 37.63 s and
29.33 s respectively. The 192 GB model extrapolates this timing equation
to batches larger than either proof. End-to-end hours
include planning, recording, trace preparation and orchestration on one
worker. The excess of each fresh recording time over G6's per-unit and
per-row planning allowance is charged once. The cost range uses 30 spaced
Jeffreys-posterior population draws and independent donor selections. Proof
counts use their extrema. Hour ranges use the second and penultimate ordered
values. These are scenario sensitivities. G7 produced no new joined
publication. [Counting and packing implementation](../../../scripts/judgment-split-demo.py).

### G7 files available for cleanup

The abandoned pilots are `target/g7/census` and `target/g7/census-fixed`.
After accepting the archived hashes and measurements, the duplicate K sample
directories `target/g7/{air,confirmed,final,fresh,spine,verified,reviewed}-certs`,
the duplicated key/source directories `target/g7/{base,after,confirmed-keys,gated-keys,reviewed-keys}`,
and the decompressed calibration copy `target/g7/calibration-3949.bin` can be
removed. The diagnostic files are `target/g7/scratch`, the archived-source
and build copies in `target/g7/limit48690`, and `target/release/limit48690`.
The final raw certificates and layouts are in `target/g7/census-final`.

## Before G7, as measured at 8ebaed1

Three kinds of number appear below:

- **measured**: recorded or costed in this run;
- **reused**: first-pass rows from `certificate-reuse/init-units.ndjson.gz`;
- **extrapolated**: a fitted relation, labelled where used.

- **Largest unit with measured cells: 42535**
  (`_private.Init.Data.Vector.Extract.0.Vector.extract_append._proof_1`). It has 2,704,420 rule
  rows and **863,661,436 padded cells** (measured). The K RAM estimate is **91.7 GiB**
  (extrapolated from the formula). The diagnosis classes this unit as genuinely large (family C).
  Unit 4411 (`Array.extract_append._proof_1_1`, not diagnosed) is the same size: 2,711,192 rows
  and 863,660,234 cells.
- **Largest unit by rule rows: 29513** (`Char.succ?_eq`), at **4,333,934 rule rows** (measured).
  Its trace costing was OOM-killed, so its cells are extrapolated: 1.19 G central and 1.92 G upper
  bound, giving 125–202 GiB. Units 21384 (3,956,623 rows) and 25284 (3,479,658 rows) are similar.
  The diagnosis does not cover these three units.
- **RAM for every recordable unit to be proved whole:** about 92 GiB if the largest unit is a
  measured one. With the three extrapolated Char.Ordinal units it is 125 GiB (central) to
  202 GiB (upper).
- **What 192 GiB covers:** every recorded unit except, at the upper bound, 29513. That is
  58,438 of 58,547 units and 59,870 of 59,979 names fit whole. After dependency closure,
  **56,050 names** (93.45%) are provable at 128 GiB and above. This is the same number as with
  unlimited RAM. The other 3,929 names are blocked only by the 108 units that were not recorded.
  RAM does not block them.
- **With the 14 artefact units and the 108 unrecorded units set aside as pending:** 99% and 99.9%
  of names are reachable at **91.7 GiB**. This is conditional on the pending units fitting after
  the recorder fix; the prototype suggests they will. All 59,979 names are provable from 202 GiB
  (upper bound, 125 GiB central), and 3,935 of them depend on a pending unit.

### Provenance

- Recorder and kernel tooling at commit `8ebaed1`. Release binaries were rebuilt at the start
  with `cargo build --locked --release --bins -p vlean-coverage -p vlean-plan -p vlean-refcheck`.
- Two measurement-only examples were added in separate commits. Neither changes a rule, circuit,
  hash, certificate format or key.
  - `aadb343` adds `crates/vlean-plan/examples/census_cost.rs`. It computes the padded cells of
    the unsplit trace for many certificates with one key. It uses the same definition as
    `KernelCosts::measure`, verified on 22756, which reproduced 86,911,386. It also reports
    per-table heights, lifted interactions, stacked width and the key's height constraints.
  - `9d6f0aa` adds `census_prove.rs`, a single unsplit K proof. It was not used, because the
    calibration proof was skipped on request.
- Pass 1 ran at `aadb343` with a clean tree; pass 2 ran at `9d6f0aa`. The recorder sources are
  identical to `8ebaed1` in both.
- SHA-256 hashes are in [binaries.sha256](binaries.sha256):
  - `vlean-coverage` `59283c87…`
  - `census_cost` `e303bc23…`
  - export `93b61a43…`
- Production K key: `app_params_with_100_bits_security(24)`, read from the key itself (l_skip 4,
  n_stack 20, stacked height 2^24, w_stack 2048, `max_interaction_count` = p = 2,013,265,921,
  224 AIRs, one trace-height constraint).

### Method

1. **Selection** ([select.py](select.py), seed 2026112201). It takes all 4,073 first-pass capped
   units (3,674 live-row, 392 wall, 7 memory) and 598 first-pass successes:
   - 100 drawn uniformly, to re-check rows;
   - the 100 largest;
   - 40 per rule-row decile.

   That gives 4,671 units. The roughly 195 units measured in G4/G6 were re-recorded with the
   rest rather than reused.
2. **Pass 1** ([pass1.sh](pass1.sh)). `scripts/coverage.py` ran with 2,097,152 live rows,
   3,072 MiB private memory per worker and 240 s, with 6 workers. The whole run sat in one
   delegated-memory scope of 14 GiB and took 2,250 s. Results: 4,556 ok, 109 hit the 3 GiB cap,
   and 15 workers exited. The exits were cgroup OOM kills of the shared 14 GiB scope, not the
   units' own caps; see [Incidents](#incidents). The 15 were indices 3910, 3913, 4213, 4240,
   4280, 16431, 16703, 18720, 45781, 45913, 49557, 49909, 50609, 51785 and 51995.
3. **Pass 2** ([pass2.py](pass2.py), order in [pass2-order.json](pass2-order.json)). It took the
   124 units that failed in pass 1, with 3679 and the six `recorder private-mib` units from
   `count.json` first. The others were ordered by the number of names they block. The limits were
   2^28 live rows, 12 GiB private memory and 900 s, one worker, in chunks of 4. It stopped at
   the time limit after 44 units: 16 recorded and 28 hit 12 GiB. **80 were not attempted**; they
   are listed below. The log is in [pass2-log.ndjson](pass2-log.ndjson).
4. **Cost.** Each recorded certificate's unsplit singleton K trace (with its declaration imports)
   was built by `census_cost` and summed as padded cells. That gives 4,551 measured units.
   Certificates are kept zstd-compressed (18× smaller) under `target/census/*/certs/`.
5. **Analysis** ([analyze.py](analyze.py), tables from [tables.py](tables.py)). It produced
   [units.ndjson.gz](units.ndjson.gz), one row per admission unit (58,547), and
   [summary.json](summary.json).

The dependency graph is `syntactic-dependencies.json.gz` plus the replay imports measured in
G4/G6. It is closed as in `--count-strict`: a unit is provable only if all its dependencies are.

#### Checks

- **Reference replay.** Every certificate recorded as `ok` (all 4,556 + 16) was replayed by
  `vlean_refcheck::check` inside the coverage worker. The worker requires the export root to equal
  the importer's export tree of the unit's members, and every import core to be an importer core.
  This covers the 30 largest and every other recorded unit. No replay was rejected.
- **First-pass rows.** All 100 uniformly drawn first-pass units re-recorded with **identical rule
  rows and export roots**. So did all 598 re-recorded first-pass units: 0 mismatches.

### Distribution

The percentiles below run over the 58,439 units that have a size: 4,551 measured, 53,876 reused
from the first pass with extrapolated cells, and 12 recorded here with extrapolated cells.

| | p50 | p90 | p99 | p99.9 | max |
|---|---:|---:|---:|---:|---:|
| Rule rows, all units | 1,029 | 11,065 | 180,616 | 584,051 | 4,333,934 |
| Padded cells, all units | 3.77 M | 18.4 M | 58.7 M | 201 M | 1.92 G (extrapolated upper bound) |
| Rule rows, 3,965 recorded first-pass capped units | 84,499 | 219,478 | 707,138 | 2,711,192 | 4,333,934 |
| Padded cells, same units | 32.1 M | 62.5 M | 222 M | 864 M | 1.92 G (extrapolated upper bound) |

In the cell percentiles over all units, the 53,876 reused first-pass units carry conservative
extrapolated cells. Every one of them is at most 46.3 M cells (6.5 GiB). The largest measured
first-pass-sized trace is 17.6 M cells.

Recording in pass 1, for the 3,949 capped units it recorded:

- median 1.2 s, p99 14.5 s, maximum 75.8 s;
- sampled private peak: median 728 MiB, maximum 3,047 MiB.

In pass 2, the recorded units took 38–233 s and peaked at 4.2–10.6 GiB.

#### Largest 30 units by padded cells

In the anomaly-family column:

- A, B and mem are emission artefacts (pending re-measurement).
- C is genuinely large (still −41% for 4006 under the prototype).
- A dash means the unit is not named in the diagnosis.

The two-pass columns are "Prod. key fits" (stacked height 2^24, width 2048, interactions < p) and
the brief's ceilings (stacked height 2^19 at l_skip 2, width 4096, interactions < 2^30).
"Extrapolated" rows have no table data. A recorder peak is a sampled private peak. A trace-gen
peak is the `census_cost` RSS for that single certificate.

| # | Unit | Anomaly family | Name | Rule rows | Expressions | Padded cells | Cells | Est. K GiB | Tallest table (height) | Lifted interactions (l_skip 4) | Prod. key fits | 2^19×4096 stack fits | <2^30 interactions | Record s | Recorder peak MiB | Trace-gen peak MiB | Source |
|---:|---:|---|---|---:|---:|---:|---|---:|---|---:|---|---|---|---:|---:|---:|---|
| 1 | 29513 | – | `Char.succ?_eq` | 4,333,934 | – | 1,919,172,274 | extrapolated (upper) | 201.8 | – | – | – | – | – | 142.6 | 10,871 | OOM at 19 GiB scope | pass2 |
| 2 | 21384 | – | `Char.ofOrdinal_ordinal` | 3,956,623 | – | 1,758,458,242 | extrapolated (upper) | 185.1 | – | – | – | – | – | 126.7 | 10,032 | OOM at 19 GiB scope | pass2 |
| 3 | 25284 | – | `Char.ordinal_ofOrdinal` | 3,479,658 | – | 1,554,412,172 | extrapolated (upper) | 163.8 | – | – | – | – | – | 95.3 | 8,813 | OOM at 19 GiB scope | pass2 |
| 4 | 42535 | C | `_private.Init.Data.Vector.Ex…ctor.extract_append._proof_1` | 2,704,420 | 1,276,947 | 863,661,436 | measured | 91.7 | expression-2 (2^21) | 322,028,272 | yes | **no** (height 2^21 > 2^19) | yes | 121.8 | 6,957 | 15,596 | pass2 |
| 5 | 4411 | – | `_private.Init.Data.Array.Ext…ay.extract_append._proof_1_1` | 2,711,192 | 1,291,829 | 863,660,234 | measured | 91.7 | expression-2 (2^21) | 322,028,160 | yes | **no** | yes | 122.2 | 7,249 | 15,637 | pass2 |
| 6 | 4414 | – | `_private.Init.Data.Array.Ext…ay.extract_append._proof_1_4` | 2,467,006 | 1,119,819 | 850,634,762 | measured | 90.4 | expression-2 (2^21) | 320,762,224 | yes | **no** | yes | 82.8 | 7,313 | 14,640 | pass2 |
| 7 | 3679 | A | `_private.Init.Data.String.De…codeChar?.assemble₃._proof_5` | 2,455,939 | 1,064,112 | 789,680,776 | measured | 84.0 | expression-2 (2^21) | 313,800,928 | yes | **no** | yes | 60.7 | 6,240 | 14,304 | pass2 |
| 8 | 21345 | – | `_private.Init.Data.Char.Ordi…ofOrdinal_ordinal._proof_1_4` | 1,192,882 | – | 556,092,823 | extrapolated (upper) | 59.7 | – | – | – | – | – | 22.2 | 3,047 | deferred | pass1 |
| 9 | 4061 | – | `UInt8.toBitVec_eq_of_isUTF8ContinuationByte` | 1,171,888 | – | 546,692,460 | extrapolated (upper) | 58.7 | – | – | – | – | – | 75.8 | 3,025 | deferred | pass1 |
| 10 | 4280 | B | `_private.Init.Data.String.De…_parseFirstByte_eq_threeMore` | 2,185,799 | 968,142 | 517,177,280 | measured | 55.6 | expression-2 (2^20) | 184,868,992 | yes | **no** | yes | 232.6 | 5,546 | 10,797 | pass2 |
| 11 | 4413 | – | `_private.Init.Data.Array.Ext…ay.extract_append._proof_1_3` | 1,103,961 | – | 516,230,532 | extrapolated (upper) | 55.5 | – | – | – | – | – | 38.4 | 2,906 | stopped | pass1 |
| 12 | 3910 | A | `_private.Init.Data.String.De…f8EncodeCharFast._proof_1_12` | 2,176,842 | 937,652 | 507,448,098 | measured | 54.6 | expression-2 (2^20) | 184,602,160 | yes | **no** | yes | 45.6 | 5,823 | 10,835 | pass2 |
| 13 | 22540 | – | `_private.Init.Data.BitVec.Le…etMsbD_extractLsb._proof_1_3` | 1,078,851 | – | 504,951,250 | extrapolated (upper) | 54.3 | – | – | – | – | – | 25.8 | 2,733 | deferred | pass1 |
| 14 | 3999 | C | `_private.Init.Data.Array.Ext…ct_append_extract._proof_1_1` | 2,077,859 | 1,004,871 | 503,983,210 | measured | 54.2 | expression-2 (2^20) | 174,388,352 | yes | **no** | yes | 116.3 | 5,651 | 10,665 | pass2 |
| 15 | 22538 | – | `_private.Init.Data.BitVec.Le…etMsbD_extractLsb._proof_1_1` | 1,011,504 | – | 474,646,937 | extrapolated (upper) | 51.2 | – | – | – | – | – | 23.7 | 2,682 | deferred | pass1 |
| 16 | 4213 | B | `_private.Init.Data.String.De…of_parseFirstByte_eq_twoMore` | 2,040,885 | 904,115 | 471,207,872 | measured | 50.8 | expression-2 (2^20) | 172,539,776 | yes | **no** | yes | 205.1 | 5,144 | 10,142 | pass2 |
| 17 | 29500 | – | `_private.Init.Data.Char.Ordinal.0.Char.succ?_eq._proof_1_5` | 999,709 | – | 469,331,380 | extrapolated (upper) | 50.6 | – | – | – | – | – | 20.9 | 2,572 | deferred | pass1 |
| 18 | 4400 | – | `_private.Init.Data.Array.Ext…y.extract_extract._proof_1_1` | 1,691,690 | 827,842 | 456,966,970 | measured | 49.3 | expression-2 (2^20) | 164,108,528 | yes | **no** | yes | 88.8 | 4,536 | 9,140 | pass2 |
| 19 | 42372 | – | `_private.Init.Data.Int.DivMo….Int.add_one_tdiv._proof_1_1` | 970,328 | – | 456,079,550 | extrapolated (upper) | 49.2 | – | – | – | – | – | 40.8 | 2,562 | deferred | pass1 |
| 20 | 29510 | – | `_private.Init.Data.Char.Ordinal.0.Char.succ?_eq._proof_1_9` | 1,490,208 | 661,815 | 453,318,994 | measured | 48.9 | expression-2 (2^20) | 167,711,728 | yes | **no** | yes | 37.9 | 4,262 | 8,314 | pass2 |
| 21 | 4006 | C | `_private.Init.Data.Array.Ext…ct_append_extract._proof_1_3` | 1,620,532 | 755,355 | 448,830,282 | measured | 48.5 | expression-2 (2^20) | 164,459,920 | yes | **no** | yes | 74.8 | 5,203 | 8,790 | pass2 |
| 22 | 4055 | B | `_private.Init.Data.String.De…of_parseFirstByte_eq_oneMore` | 1,751,301 | 776,142 | 447,090,624 | measured | 48.3 | expression-2 (2^20) | 166,465,408 | yes | **no** | yes | 152.0 | 4,683 | 9,064 | pass2 |
| 23 | 29806 | – | `_private.Init.Data.Range.Lem…acy.Range.size_eq._proof_1_2` | 936,207 | – | 440,669,709 | extrapolated (upper) | 47.6 | – | – | – | – | – | 20.2 | 2,498 | deferred | pass1 |
| 24 | 41057 | – | `_private.Init.Data.Vector.Ex…tor.extract_reverse._proof_1` | 890,711 | – | 420,087,668 | extrapolated (upper) | 45.5 | – | – | – | – | – | 31.1 | 2,309 | deferred | pass1 |
| 25 | 3566 | – | `_private.Init.Data.Nat.Bitwi…_sub_succ_div_two._proof_1_1` | 823,084 | 373,824 | 237,457,428 | measured | 26.4 | expression-2 (2^19) | 83,847,152 | yes | yes (width 453) | yes | 14.5 | 2,100 | 4,493 | pass1 |
| 26 | 11215 | – | `_private.Init.Data.String.Le…tf8Size_le_of_le._proof_1_16` | 804,012 | 343,407 | 231,110,816 | measured | 25.8 | expression-2 (2^19) | 86,033,296 | yes | yes (441) | yes | 16.3 | 2,306 | 4,397 | pass1 |
| 27 | 11213 | – | `_private.Init.Data.String.Le…tf8Size_le_of_le._proof_1_15` | 767,034 | 326,815 | 231,105,584 | measured | 25.8 | expression-2 (2^19) | 86,032,864 | yes | yes (441) | yes | 15.3 | 2,030 | 4,273 | pass1 |
| 28 | 4236 | – | `_private.Init.Data.String.De…utf8EncodeChar_eq._proof_1_9` | 744,456 | 316,481 | 230,916,172 | measured | 25.7 | expression-2 (2^19) | 86,004,560 | yes | yes (441) | yes | 16.1 | 1,895 | 4,197 | pass1 |
| 29 | 3794 | – | `_private.Init.Data.String.De…Size_eq_three_iff._proof_1_5` | 735,185 | 312,199 | 230,913,408 | measured | 25.7 | expression-2 (2^19) | 86,003,536 | yes | yes (441) | yes | 14.5 | 1,873 | 4,165 | pass1 |
| 30 | 3793 | – | `_private.Init.Data.String.De…Size_eq_three_iff._proof_1_4` | 730,322 | 310,035 | 230,912,780 | measured | 25.7 | expression-2 (2^19) | 86,003,536 | yes | yes (441) | yes | 14.6 | 1,862 | 4,149 | pass1 |

The 12 extrapolated rows have no table data:

- 8 pass-1 certificates were deferred because they needed more than the 4.5 GiB costing scope.
- 1 (4413) was stopped at wrap-up.
- 3 pass-2 costings (25284, 21384, 29513) were killed at 16.4–17.2 GiB RSS inside a 19 GiB
  scope while the machine was over budget; see [Incidents](#incidents).

The 2^24 rows-per-table ceiling is met everywhere.

**Parameter ceilings.** These are measured on all 4,551 costed units.

- **Production key:** every measured unit fits. The largest stacked width is 52 of 2048, the
  largest lifted interaction count is 322 M (below p = 2.01 G), and no unit violates the trace
  height constraint.
- **Brief's ceilings** (stacked height 2^19, width 4096, interactions < 2^30, which are the
  `test_system_params_small(2, 17, 3)` values in DESIGN.md §8): 12 measured units do not fit,
  because one table is taller than 2^19. In all of them that table is `expression-2`, which is
  248 columns wide and holds the expression store of more than 524,288 rows. The 12 are 3679,
  3910, 3999, 4006, 4055, 4213, 4280, 4400, 4411, 4414, 29510 and 42535. Everything else
  stacks into at most 453 of 4096 columns, and every unit stays below 2^30 interactions.
- The ceiling that binds first is therefore **RAM**, not a parameter. Under the brief's
  ceilings it is the 2^19 single-table height. Interactions run at about 0.37 per padded cell,
  so 2^30 would be reached near 2.9 G cells.

### Rows-to-cells relation (independent of the artefact)

The relation was fitted by least squares in log space, padded cells = e^a · rows^b, on the
measured units.

- **Large units:** 1,596 measured units with at least 100,000 rule rows, from 100 k to
  2.71 M rows.
  - Fit: a = 6.2205, b = 0.9602, so roughly linear.
  - Residuals: p5 −0.18, median −0.02, p95 +0.19, maximum +0.48 in natural-log units.
  - Cells per row: minimum 230, median 308, maximum 514.
  - This fit with its maximum residual gives the upper bounds used for the 12 extrapolated
    recorded units. For 3.48–4.33 M rows the central values are 0.96–1.19 G cells.
- **First-pass-sized units:** 928 measured units of at most 33,046 rows. A separate fit with its
  maximum residual gives the conservative cells assigned to the 53,876 reused first-pass units.
  Their largest assigned value is 46.3 M cells; the largest measured first-pass-sized trace is
  17.6 M.
- **Small certificates** are dominated by fixed tables. The smallest trace is 148,642 cells at
  13 rows, and the median over all measured units is 364 cells per row.

The extrapolation range of this relation is modest:

- The large fit spans 100 k–2.71 M rows.
- The three Char.Ordinal units at 3.5–4.3 M rows extrapolate it by up to 1.6× in rows.
- The first-pass extrapolation stays inside its measured row range.

### Cells-to-RAM estimate

Model used so far for one K proof: **RAM ≈ 1,700 MiB + 112 bytes × padded cells**, so one GiB of
prover memory carries about 9.36 M cells. It was calibrated on K workers up to about 80 M cells:

- 2,345 MiB measured against 3,276 MiB predicted;
- 7,470 MiB measured against 7,230 MiB predicted;
- across the G4 plans, the peak minus the estimate ranged from −1,661 to +786 MiB.

**This census extrapolates the model beyond its calibrated range:**

- 3679 at 790 M cells and 42535 at 864 M cells are **10–11× beyond** it;
- the extrapolated Char.Ordinal upper bound of 1.92 G cells is **24× beyond** it.

No K proof was run above 80 M cells. The optional calibration proof was skipped on the
coordinator's instruction. [`census_prove`](../../../crates/vlean-plan/examples/census_prove.rs)
is ready for it (see below).

Trace generation alone, without proving, peaked at 16.7–24.0 bytes per padded cell (median 19.3)
on the 251 traces above 100 M cells: 15.6 GiB for 42535. So a prover needs at least that before
the proving system's own memory, which the 112 bytes per cell is meant to cover.

### RAM thresholds

The cell capacity is (RAM − 1,700 MiB) / 112 B. RAM is the memory available to one K worker, in
GiB.

#### As measured

Every unrecorded unit blocks its dependants.

| Prover RAM (GiB) | K cell capacity | Largest unit that fits whole (rows / cells) | Units fit whole | Names fit whole | Names provable after dependency closure | Units over RAM | Units never recorded | Names blocked only by a dependency |
|---:|---:|---|---:|---:|---:|---:|---:|---:|
| 30 | 271,693,531 | 3566 (823,084 / 237,457,428) | 58,415 | 59,847 | 55,982 | 24 | 108 | 3,865 |
| 64 | 597,650,870 | 21345 (1,192,882 / 556,092,823 extrapolated) | 58,432 | 59,864 | 56,020 | 7 | 108 | 3,844 |
| 128 | 1,211,217,627 | 42535 (2,704,420 / 863,661,436) | 58,436 | 59,868 | 56,050 | 3 | 108 | 3,818 |
| 192 | 1,824,784,384 | 21384 (3,956,623 / 1,758,458,242 extrapolated upper) | 58,438 | 59,870 | 56,050 | 1 (29513, upper bound 201.8 GiB) | 108 | 3,820 |
| 256 | 2,438,351,140 | 29513 (4,333,934 / 1,919,172,274 extrapolated upper) | 58,439 | 59,871 | 56,050 | 0 | 108 | 3,821 |
| 512 | 4,892,618,166 | 29513 | 58,439 | 59,871 | 56,050 | 0 | 108 | 3,821 |

The units over RAM at each threshold:

- **30 GiB:** 3679, 3910, 3999, 4006, 4055, 4061, 4213, 4280, 4400, 4411, 4413, 4414, 21345,
  21384, 22538, 22540, 25284, 29500, 29510, 29513, 29806, 41057, 42372 and 42535.
- **64 GiB:** 3679, 4411, 4414, 21384, 25284, 29513 and 42535.
- **128 GiB:** 21384, 25284 and 29513.
- **192 GiB:** 29513, at its upper bound.

At the central extrapolation all three of 21384, 25284 and 29513 fit at 128 GiB. The plateau at
56,050 names is set by the 108 unrecorded units, not by RAM. With these data, 99% and 99.9% of
names cannot be reached at any RAM.

#### Artefact set aside

Here the 14 artefact units (families A, B and mem) and all 108 unrecorded units are pending
re-measurement. They are treated as non-blocking in the closure and excluded from the "fit
whole" counts. In this table, "names provable" includes the names whose closure contains a
pending unit, so those counts are conditional.

| Prover RAM (GiB) | Largest non-pending unit that fits whole (rows / cells) | Non-pending units fit whole | Names provable after closure | of which depend on a pending unit | Names provable with no pending unit in the closure | Non-pending units over RAM |
|---:|---|---:|---:|---:|---:|---:|
| 30 | 3566 (823,084 / 237,457,428) | 58,415 | 56,345 | 363 | 55,982 | 19 |
| 64 | 21345 (1,192,882 / 556,092,823 extrapolated) | 58,428 | 56,658 | 643 | 56,015 | 6 |
| 128 | 42535 (2,704,420 / 863,661,436) | 58,431 | 59,944 | 3,900 | 56,044 | 3 |
| 192 | 21384 (3,956,623 / 1,758,458,242 extrapolated upper) | 58,433 | 59,960 | 3,916 | 56,044 | 1 |
| 256 | 29513 (4,333,934 / 1,919,172,274 extrapolated upper) | 58,434 | 59,979 | 3,935 | 56,044 | 0 |
| 512 | 29513 | 58,434 | 59,979 | 3,935 | 56,044 | 0 |

The RAM needed for 99% and for 99.9% of names in this case is 93,949 MiB, or **91.7 GiB**. That
is set by 42535 and 4411/4414 at their measured sizes. The RAM needed for all names is set by
29513: 202 GiB at the upper bound, 125 GiB at the central value.

The three Char.Ordinal units (29513, 21384, 25284) and 4400, 4411, 4414 and 29510 were recorded
here at 1.5–4.3 M rows but are not named in the diagnosis. They come from the same recorder and
show the same multi-million-row pattern. The Array/Vector `extract` units look like family C (the
genuinely large one). Whether the Char.Ordinal ones are artefacts is **not determined**. I
expect the repeated census to settle it; this is a hypothesis.

### Units that could not be recorded

There are 108 such units.

**28 attempted in pass 2, all of which exhausted the 12 GiB private-memory cap.** It took
35–57 s, or about 480 s for 4240 and 4312. The limiting operation was emission: the recorder
retains the derivation in memory, and none reached the 2^28 live-row or 900 s limits. At the
2.6–2.7 KB per retained row seen on the recorded giants, 12 GiB corresponds to at least about
4.5 M rows when killed. That is an estimate. Together the 28 block **3,771 names** (union of their
dependency closures).

- Nine are diagnosed "mem" units, which the prototype emits at 35k–105k rows: 3657, 3675, 3676,
  3680, 3686, 3913, 4232, 4312 and 45316.
- The other 19 are in the same failure class but not diagnosed: 3595, 3660, 3695, 3818, 3820,
  3827, 3914, 3917, 4240, 4297, 4299, 4304, 4307, 4311, 11218, 16146, 21332, 29501 and 29506.

| Unit | Pass 1 | Pass 2 | Names blocked (unit and downstream) |
|---:|---|---|---:|
| 3675, 3676, 3680 | 3 GiB after 9–11 s | 12 GiB after 38–45 s | 3,576 each |
| 3686, 3695 | 3 GiB after 9–10 s | 12 GiB after 39–40 s | 3,575 each |
| 3657, 3660 | 3 GiB after 9–10 s | 12 GiB after 40 s | 3,574 each |
| 3595 | 3 GiB after 10 s | 12 GiB after 36 s | 3,570 |
| others | see `summary.json` → `blocked` | | 1–3,569 |

The blocking sets overlap almost completely: they sit in one chain of `utf8DecodeChar?` /
`utf8EncodeChar` lemmas.

**80 pass-2 units were not attempted** because of the time limit. All of them exhausted 3 GiB in
pass 1, or were OOM-killed in the shared scope (16431, 16703, 18720, 45781, 45913, 49557, 49909,
50609, 51785, 51995). Together they block **211 names**. In pass-2 order:

11220, 11221, 11358, 11294, 21411, 16703, 18080, 26869, 11427, 29300, 29301, 18720, 22351, 37858,
46374, 22541, 29062, 36196, 45913, 49521, 50247, 51566, 53461, 55057, 23394, 25845, 25846, 34463,
39924, 41059, 43051, 46049, 46416, 48690, 49524, 49525, 49940, 50406, 52556, 53939, 54512, 54513,
56188, 56417, 57851, 13812, 16431, 17315, 27525, 27875, 30375, 30574, 36076, 37340, 37486, 38375,
38568, 39789, 40750, 40973, 42993, 45061, 45781, 47321, 47561, 48577, 49557, 49909, 50609, 51165,
51785, 51995, 52643, 53004, 53151, 54827, 55627, 56958, 57639, 57956.

The full per-unit list with attempts and names blocked is `summary.json` → `blocked`.

### Incidents

- **The pass-1 scope hit its 14 GiB limit**, with at least 2 OOM kills reported and 15 `worker-exit`
  rows. Six workers at up to 3 GiB each do not fit on this machine, because only about 20 GB of
  RAM was free: `/tmp` (tmpfs) holds 8.1 GB of old session scratch. Those 15 units went to pass 2.
- **Disk.** Uncompressed certificates briefly reached 30 GB, with 22 GB of disk left. The cost
  consumer was changed to compress each certificate on arrival and decompress only the batch it
  costs.
- **Memory over budget (my error).** Around 23:40–23:50, pass 2 costed its 3.5–4.3 M-row
  certificates in a 19 GiB scope while the pass-1 large-certificate consumer (4.5 GiB scope) was
  still running. Machine use reached about 29 GB, above the 26 GB limit of the brief. Those three
  costings were killed (25284, 21384, 29513), and the coordinator stopped the run.

### How to rerun

These steps run from `/root/vlean` after the recorder fix. Scratch goes under `target/census/`, a
new directory per run. The scripts here hard-code `ROOT=/root/vlean` and
`target/census/<pass>/...`.

```sh
# 0. Build (bounded)
systemd-run --scope -q -p MemoryMax=16G -p MemorySwapMax=0 env CARGO_BUILD_JOBS=8 \
  cargo build --locked --release --bins -p vlean-coverage -p vlean-plan -p vlean-refcheck
systemd-run --scope -q -p MemoryMax=16G -p MemorySwapMax=0 env CARGO_BUILD_JOBS=8 \
  cargo build --locked --release -p vlean-plan --example census_cost --example census_prove
mkdir -p target/census/scripts && cp docs/reports/init-row-census/*.py docs/reports/init-row-census/*.sh target/census/scripts/

# 1. Selection (writes target/census/pass1.json and selection.json)
python3 target/census/scripts/select.py

# 2. Pass 1, recording only (2,097,152 live rows, 3,072 MiB, 240 s). Use --jobs 4 and
#    MemoryMax=14G on this host. Six workers overflowed the scope here.
target/census/scripts/pass1.sh          # edit --jobs first; writes target/census/pass1/DONE

# 3. Costing of small certificates while pass 1 records (6 shards x 2 threads, each <=3.5 GiB,
#    certificates above 60 MB deferred; every certificate is compressed on arrival)
target/census/scripts/consumers.sh target/census/pass1 6 2 3500 60000000

# 4. After pass 1 has finished (nothing else running), cost the deferred large certificates
#    one at a time with enough memory (about 19 B per padded cell; 1 M rows needs about 9 GiB):
CENSUS_THREADS=8 python3 target/census/scripts/consume.py target/census/pass1/certs \
  target/census/pass1/costs.ndjson --retry-deferred --memory-mib 18432 \
  --max-bytes 1000000000000 --single-bytes 0

# 5. Pass 2: units that hit a pass-1 limit, one at a time (12 GiB, 900 s, 2^28 live rows). Build
#    target/census/pass2.json (ordered list) as described above, then
python3 target/census/scripts/pass2.py target/census/pass2 target/census/pass2.json --chunk 4 \
  --stop-at "$(date -d '+90 min' +%s)" > target/census/pass2.log
#    pass2.py costs each certificate after its chunk with --cost-mib 19456. Run nothing else
#    meanwhile.

# 6. Analysis and tables
python3 target/census/scripts/analyze.py docs/reports/init-row-census
python3 target/census/scripts/tables.py docs/reports/init-row-census

# Optional calibration proof of one large unsplit trace (prediction 1,700 MiB + 112 B/cell):
zstd -d target/census/pass1/certs/26605.bin.zst -o target/census/calib-26605.bin
/usr/bin/time -f '%M KiB %e s' systemd-run --scope -q -p MemoryMax=19G -p MemorySwapMax=0 \
  target/release/examples/census_prove target/census/calib-26605.bin
```

Memory guidance for staying under 26 GB:

- Never cost a certificate above about 60 MB (about 250 k rows) while recordings run.
- `census_cost` peaks at about 19 bytes per padded cell: 15.6 GiB at 864 M cells, and more than
  17 GiB for the 3.5–4.3 M-row certificates at 8ebaed1.
- The pass-2 recorder needs 12 GiB plus a loader of about 0.5 GiB.
- `/tmp` holds 8 GB of RAM in tmpfs; clearing it gives the run more headroom.

With the fixed recorder most certificates should be 30–45% smaller, so costing memory falls in
proportion.

Analysis changes for the rerun:

- update `ANOMALY` in `analyze.py`, or empty it, once the diagnosis no longer applies;
- `PASSES` lists the pass directories, and later passes override earlier ones per unit.

### Files

| Path | Contents |
|---|---|
| [units.ndjson.gz](units.ndjson.gz) | One row per admission unit (58,547). |
| [summary.json](summary.json) | Percentiles, fits, both threshold tables, top 30, the blocked list, pass-2 attempts and not-attempted. |
| [selection.json](selection.json), [pass2-order.json](pass2-order.json) | Unit selections. |
| [pass1-scan-summary.json](pass1-scan-summary.json), [pass2-log.ndjson](pass2-log.ndjson) | Raw run summaries. |
| `select.py`, `pass1.sh`, `consume.py`, `consumers.sh`, `pass2.py`, `analyze.py`, `tables.py` | The scripts. |
| `target/census/` (not committed) | Compressed certificates (pass 1 7.0 GB including one 224 MB duplicate, pass 2 0.5 GB), the raw scans and the cost NDJSON. |

The fields of each `units.ndjson.gz` row are:

- index, name, kind, members;
- first-pass class;
- rows source (`measured pass1`, `measured pass2/cNNN`, `reused first pass` or `not recorded`);
- recorder class, rule rows, store rows, record and emit seconds, sampled recorder peak;
- replay status;
- padded cells and their source (`measured` or `extrapolated (…)`);
- for measured units: expressions, declaration imports, tallest table and height, lifted
  interactions, stacked width and the ceiling checks;
- estimated K MiB, closure K MiB for both variants, and whether the closure contains a pending
  unit;
- the row-anomaly family, where named;
- all recording attempts.

#### Suggested removals

I did not delete these.

- `target/census/pass1/certs/4413.bin`, a 224 MB uncompressed duplicate of `4413.bin.zst` left by
  the stopped consumer.
- `target/census/analysis-test/`, a preview of the analysis.
- `target/census/pass1/batch*.list` and `*.time`, temporary.
- `/tmp/claude-0/-root-vlean/*` session scratch directories of earlier sessions, 6.2 GB in tmpfs
  (RAM).
- `target/census/*/certs/` once the certificates have been regenerated with the fixed recorder:
  about 7 GB.
