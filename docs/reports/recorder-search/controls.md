# Control declarations

Times measure certificate emission. Each of the two runs replayed all 30
against the same importer. The raw before and after observations give the
three load averages at dispatch and the end-to-end time including replay.

| Unit | Before s | After s | Before rows | After rows |
|---:|---:|---:|---:|---:|
| 100 | 0.00710 | 0.00592 | 25 | 25 |
| 4800 | 0.00491 | 0.00349 | 50 | 50 |
| 7302 | 63.32729 | 5.74693 | 385872 | 385872 |
| 9300 | 0.00054 | 0.00068 | 12 | 12 |
| 12300 | 0.00081 | 0.00131 | 43 | 43 |
| 12400 | 0.00034 | 0.00049 | 24 | 24 |
| 13263 | 62.18608 | 6.18184 | 387588 | 387588 |
| 13700 | 0.00038 | 0.00047 | 20 | 20 |
| 17400 | 0.00072 | 0.00072 | 38 | 38 |
| 18394 | 10.82725 | 9.52228 | 538877 | 538877 |
| 21600 | 0.00044 | 0.00045 | 27 | 27 |
| 22756 | 13.92426 | 13.31880 | 204256 | 204256 |
| 24000 | 0.00057 | 0.00054 | 37 | 37 |
| 24423 | 40.16349 | 4.04147 | 324141 | 324141 |
| 24700 | 0.00056 | 0.00039 | 8 | 8 |
| 26605 | 71.68279 | 5.83974 | 439733 | 439733 |
| 28000 | 0.00070 | 0.00072 | 38 | 38 |
| 30000 | 0.00043 | 0.00077 | 39 | 39 |
| 30100 | 0.00061 | 0.00068 | 38 | 38 |
| 33900 | 0.00047 | 0.00059 | 38 | 38 |
| 40800 | 0.00036 | 0.00029 | 24 | 24 |
| 43100 | 0.00039 | 0.00048 | 38 | 38 |
| 43400 | 0.00033 | 0.00035 | 37 | 37 |
| 44200 | 0.00048 | 0.00048 | 38 | 38 |
| 45200 | 0.00080 | 0.00071 | 44 | 44 |
| 49200 | 0.00022 | 0.00019 | 13 | 13 |
| 54800 | 0.00040 | 0.00033 | 19 | 19 |
| 55500 | 0.00021 | 0.00016 | 13 | 13 |
| 55600 | 0.00043 | 0.00034 | 34 | 34 |
| 56600 | 0.00102 | 0.00076 | 50 | 50 |

A separate run saved the emitted certificate bytes for every control. All 30
matched the stored pre-G6 files byte for byte. The comparison includes the
24 checked-in fixtures and the six G4 worker outputs.
[File paths and SHA-256 pairs](control-certificates.ndjson).
