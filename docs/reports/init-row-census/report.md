# Init row census: unsplit K sizes and prover RAM

This November 2026 census measured unsplit proofs at `b4f87b8`. The
[later split-proof measurements](../judgment-split/g8/report.md) include
the full recording of unit 48690, which exceeded the original memory limit.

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

The pass summaries identify the driver checkout at a28cfa8 and a836c27.
Both used the frozen b4f87b8 recorder binary, SHA-256 135419373f1b25b1942db765d05649cb75a2a50d9861e276044f1edc51aa0ba1.
The Rust changes between the worker source and those checkouts were formatting.
[Binary identities and standalone pin results](g7/verification.json).

G7 uses the recorder at `b4f87b8`. The first census used `8ebaed1`. Its
projection-headed equality search unfolded symbolic subtraction through
4,096 levels in unit 3679. G7 reduced the certificate from 2,455,939 rows to 76,950.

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
