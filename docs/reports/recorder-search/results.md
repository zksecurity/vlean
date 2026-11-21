# Recording and replay on the G4 deadlines

Native times are archived Lean medians. The historical native harness did not log host load. Port times come from the baseline
decision interval. G4 stopped every recorder at 240 s. Emit seconds exclude
replay. The fit column uses both initial screens and the four deadline retries with the revised cutter. The load column gives the one-minute load at dispatch for the
original G4 recording group, baseline port measurement and new recording. The G4 load was logged at group start. Each NDJSON record also
contains the five- and fifteen-minute loads.

| Unit | Lean ms | Port ms | G4 s | New emit s | Rows | Replay | 1-min load (G4 group / port / new) | Fit (G4 cutter or G6 deadline retry) |
|---:|---:|---:|---:|---:|---:|---|---|---|
| 3564 | 30.17 | 45.95 | ≥240 | 5.365 | 402806 | equal core | 2.95 / 4.65 / 3.43 | 4 K pieces |
| 3566 | 47.95 | 99.53 | ≥240 | 11.678 | 823084 | equal core | 2.95 / 4.65 / 3.43 | cut search deadline |
| 3679 | 8.21 | 18.43 | ≥240 | — | — | private memory at 22.67 s | 2.32 / 4.65 / 3.43 | retained certificate exceeds size caps |
| 4275 | 1.09 | 2.55 | ≥240 | 0.329 | 12808 | equal core | 2.32 / 5.88 / 3.37 | one K |
| 4285 | 1.95 | 4.44 | ≥240 | 0.429 | 24930 | equal core | 2.32 / 5.88 / 3.37 | one K |
| 4321 | 23.13 | 38.21 | ≥240 | 4.146 | 265532 | equal core | 2.95 / 5.61 / 3.37 | 2 K pieces |
| 5052 | 14.20 | 29.67 | ≥240 | 5.124 | 271151 | equal core | 3.75 / 5.61 / 3.42 | 2 K pieces |
| 7249 | 10.55 | 17.58 | ≥240 | 2.697 | 204456 | equal core | 2.32 / 5.61 / 3.42 | one K |
| 7993 | 52.42 | 69.22 | ≥240 | 16.612 | 550480 | equal core | 3.75 / 6.45 / 3.38 | cut search deadline |
| 17648 | 41.11 | 50.21 | ≥240 | 5.030 | 322402 | equal core | 2.32 / 6.45 / 3.38 | 3 K pieces |
| 18841 | 13.51 | 26.19 | ≥240 | 3.627 | 258812 | equal core | 2.19 / 6.45 / 3.43 | 3 K pieces |
| 24665 | 17.28 | 35.64 | ≥240 | 2.165 | 157166 | equal core | 7.41 / 6.99 / 3.43 | one K |
| 34333 | 0.26 | 0.78 | ≥240 | 0.130 | 2379 | equal core | 2.32 / 5.88 / 3.40 | one K |
| 46862 | 2.83 | 5.39 | ≥240 | 0.837 | 53960 | equal core | 2.32 / 6.43 / 3.40 | one K |
| 50717 | 27.32 | 40.00 | ≥240 | 5.388 | 351473 | equal core | 2.32 / 6.99 / 3.40 | 13 K pieces |
| 50785 | 28.73 | 45.37 | ≥240 | 5.140 | 297348 | equal core | 2.32 / 6.99 / 3.40 | 2 K pieces |
| 56673 | 5.54 | 12.26 | ≥240 | 0.893 | 3997 | equal core | 2.19 / 6.43 / 3.45 | one K |

The 16 completed emissions took 61–240 times their measured port decision interval. Each result carries a checked derivation with 2,379–823,084 rule rows.

The independent verifier raised the limits for 3679 to 8 GiB private memory and 8,388,608 live rows. It recorded 2,455,939 rows in 50 s at 6.39 GB peak and replayed with equal import and export cores. Memory tracked the retained certificate. The measured size exceeds both standard recorder budgets, including the 2,097,152-row cap. The cutter also exhausted its 8 GiB scope. The standard-budget classification remains a failure. [Verifier’s measurement, §G](../reviews/g6-independent-verification.md).

## G4 cut-search deadlines

Each original G4 cut search stopped at 120 s. Each new screen used the revised cutter with the same row and memory limits and checked the glued declaration core. The load column gives the 1-minute averages for old emission, new emission and new cut at dispatch.

| Unit | Lean ms | Port ms | Old emit s | New emit s | Rows | New cut and sizing s | Fit | Load |
|---:|---:|---:|---:|---:|---:|---:|---|---|
| 7302 | 19.53 | 32.46 | 63.33 | 5.75 | 385872 | 96.59 | 4 K pieces | 5.80 / 1.71 / 1.54 |
| 18394 | 90.63 | 150.55 | 10.83 | 9.52 | 538877 | 107.06 | 5 K pieces | 5.80 / 1.71 / 1.20 |
| 24423 | 18.49 | 28.97 | 40.16 | 4.04 | 324141 | 84.83 | 7 K pieces | 5.36 / 2.15 / 2.39 |

The release cutter built with the selection change at f0f832f has SHA-256 c9e193380465106d4f41fa59046318f24172ea14283db26845083eb22ce75b99. The initial G6 screen of the 17 recorder deadlines used the G4 cutter c5a93a4eba0dabd203ca47819428579d0c6c720880bfc84b05c120d462958d23. Raw cutter receipts retain the dispatch loads, binary digests, piece layouts and row budgets.
