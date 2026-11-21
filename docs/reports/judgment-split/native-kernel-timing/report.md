# Native kernel timing (Lean v4.36.0, commit 611c117)

Harness: KernelTime.lean via 'lean --run', Kernel.Environment.addDeclCore env 0 0 (no heartbeat/recdepth limit), thmDecl under a fresh name each rep, from the original imported Init env; 7 reps, IO.monoNanosNow; one process per declaration. Raw: timing.ndjson (7 reps), pass1.ndjson (1 rep), timing.err (per-process RSS/wall). Negative controls are indices -101..-104 (same value, type True): all rejected with 'declaration type mismatch', taking as long as the accepted check. Value DAG = distinct nodes by structural Expr.hash (collisions could only undercount).

| index | short name | native min ms | native median ms | value DAG | value tree | consts | recorder (240 s run) | rule rows | earlier pass |
|---|---|---:|---:|---:|---:|---:|---|---:|---|
| 3564 | testBit_two_pow_sub_succ._proof_1_3 | 25.92 | 30.17 | 2529 | 472006 | 113 | stopped at 240 s (wall-seconds), peak 139 MiB | — | resource-limit reason=32768 at 0.3 s |
| 3566 | two_pow_succ_sub_succ_div_two._proof_1_1 | 46.99 | 47.95 | 3743 | 937999 | 107 | stopped at 240 s (wall-seconds), peak 580 MiB | — | resource-limit reason=32768 at 0.3 s |
| 3679 | assemble₃._proof_5 | 7.58 | 8.21 | 716 | 21873 | 86 | stopped at 240 s (wall-seconds), peak 1753 MiB | — | resource-limit reason=32768 at 0.2 s |
| 4275 | utf8DecodeChar?.toBitVec_val_assemble₄ | 1.07 | 1.09 | 558 | 17567 | 53 | stopped at 240 s (wall-seconds), peak 40 MiB | — | resource-limit reason=120 at 120.1 s |
| 4285 | String.toBitVec_getElem_utf8EncodeChar_three_of_utf8Size_eq_four | 1.91 | 1.95 | 524 | 11537 | 72 | stopped at 240 s (wall-seconds), peak 43 MiB | — | resource-limit reason=120 at 120.1 s |
| 4321 | extract_eq_self_iff._proof_1_2 | 22.73 | 23.13 | 1985 | 241417 | 87 | stopped at 240 s (wall-seconds), peak 341 MiB | — | resource-limit reason=32768 at 24.0 s |
| 5052 | getElem_mapFinIdx_go._proof_1_5 | 13.85 | 14.20 | 1818 | 178871 | 81 | stopped at 240 s (wall-seconds), peak 418 MiB | — | resource-limit reason=32768 at 0.3 s |
| 7249 | memcmpSlice_eq_true_iff._proof_1_5 | 9.81 | 10.55 | 872 | 55865 | 82 | stopped at 240 s (wall-seconds), peak 329 MiB | — | resource-limit reason=32768 at 0.3 s |
| 7993 | toList_extract._proof_1_1 | 49.46 | 52.42 | 8447 | 2162311 | 89 | stopped at 240 s (wall-seconds), peak 365 MiB | — | resource-limit reason=32768 at 1.1 s |
| 17648 | toRat_ofIntWithPrec_eq_mkRat._proof_1_3 | 37.18 | 41.11 | 3712 | 1591981 | 87 | stopped at 240 s (wall-seconds), peak 391 MiB | — | resource-limit reason=32768 at 25.1 s |
| 18841 | sshiftRight_eq_of_msb_true._proof_1_4 | 13.22 | 13.51 | 1646 | 694638 | 104 | stopped at 240 s (wall-seconds), peak 369 MiB | — | resource-limit reason=32768 at 0.4 s |
| 24665 | map_add_toList_rco._proof_1_1 | 16.03 | 17.28 | 1570 | 273295 | 79 | stopped at 240 s (wall-seconds), peak 466 MiB | — | resource-limit reason=32768 at 67.9 s |
| 34333 | Int8.zero_shiftLeft | 0.24 | 0.26 | 148 | 1437 | 27 | stopped at 240 s (wall-seconds), peak 43 MiB | — | resource-limit reason=120 at 120.1 s |
| 46862 | Dyadic.roundDown_le | 2.79 | 2.83 | 1033 | 18433 | 111 | stopped at 240 s (wall-seconds), peak 59 MiB | — | resource-limit reason=120 at 120.1 s |
| 50717 | le_countP_tail._proof_1_1 | 25.71 | 27.32 | 2048 | 408866 | 80 | stopped at 240 s (wall-seconds), peak 301 MiB | — | resource-limit reason=32768 at 5.5 s |
| 50785 | toInt_and._proof_1_2 | 27.99 | 28.73 | 2876 | 873507 | 111 | stopped at 240 s (wall-seconds), peak 347 MiB | — | resource-limit reason=120 at 120.1 s |
| 56673 | Int64.mod_zero | 5.48 | 5.54 | 51 | 127 | 14 | stopped at 240 s (wall-seconds), peak 222 MiB | — | resource-limit reason=32768 at 0.6 s |
| 7302 | utf8ByteSize_slice._proof_1_2 | 18.67 | 19.53 | 1929 | 190733 | 83 | ok, 62.3 s, cut search hit 120 s | 385872 | resource-limit reason=32768 at 1.2 s |
| 18394 | OfSemiring.mul_helper | 84.19 | 90.63 | 4373 | 192293 | 44 | ok, 11.6 s, cut search hit 120 s | 538877 | resource-limit reason=32768 at 1.7 s |
| 24423 | mapFinIdxM._proof_5 | 18.17 | 18.49 | 2252 | 204683 | 78 | ok, 42.9 s, cut search hit 120 s | 324141 | resource-limit reason=32768 at 0.5 s |
| 22756 | mk.injEq | 4.18 | 4.41 | 3658 | 43687 | 12 | ok, 15.2 s | 204256 | resource-limit reason=32768 at 0.7 s |
| 26605 | splitRevInTwo'_snd._proof_1_2 | 27.66 | 30.74 | 2042 | 369673 | 104 | ok, 68.2 s | 439733 | resource-limit reason=32768 at 1.0 s |
| 13263 | isLongestMatchAt_iff_isLongestMatchAt_ofSliceFrom._proof_1_2 | 17.11 | 17.94 | 1934 | 199657 | 81 | ok, 61.1 s | 387588 | resource-limit reason=32768 at 0.5 s |
| floor | Nat.add_comm | 0.063 | 0.070 | 30 | 55 | 7 | | | |
| floor | Nat.succ_le_succ | 0.313 | 0.345 | 125 | 262 | 16 | | | |
| floor | Nat.zero_add | 0.044 | 0.049 | 31 | 41 | 9 | | | |
| floor | Bool.not_not | 0.123 | 0.153 | 62 | 133 | 9 | | | |
| floor | List.length_append | 0.797 | 0.807 | 189 | 1113 | 24 | | | |
