# Performance plan

Goal: shrink the end-to-end time of `vlean prove` on one large machine, from reading the export to
the verified publication. Every stage counts: planning, kernel proofs, links and joins.

Headline metric: **singleton rule rows proved per second, end to end.** Singleton rows are a
property of the input, so the figure is comparable across batch sizes, schedulers and machines.
Packed rows per second hides the gain from larger batches and is only a prover-efficiency figure.

## Decisions

- **One large machine.** Speed must grow with both cores and RAM. Distributing batches across
  machines is out of scope.
- **Batch size is an explicit flag.** `--rows` and `--memory-mib` fix the batches. The machine
  decides how many jobs run at once and how many threads each receives. The plan and its roots
  stay a function of the binary, the export and the flags, on any machine.
- **Batch cuts need not be precise.** The planner checks recorded batches against their
  budgets and keeps accepted boundaries.
- **No alias rule for now.** Admitting identical helper declarations by name alone would save at
  most about 5.5% of kernel-proof rows on Init and needs a new K key.

## Baseline

The full-Init run and the AWS measurements use commit `a4ccb6f0`.

### Full Init, development box

16 cores (Zen 2, AVX2), 30 GiB, `--rows 1000000 --memory-mib 28000 --partial`. The result
verifies. It covers 55,053 units in 304 batches: 390.0M singleton rows, 209.5M packed rows.
3,494 units are excluded, comprising 3,550 declarations. Seven exceed the recording limit of
1,048,576 live rows and the rest depend on them. The run took 23 h 39 min, 4,581 singleton rows
per second.

| Stage | Wall | Real work | Cores busy (of 16) |
|---|---:|---:|---:|
| Record pass | 1.68 h | 1.68 h | 1.2 |
| Plan: per-unit recording | 2.50 h | 2.50 h | 1.4 |
| Plan: packing | 2.78 h | 2.78 h | 1.4 |
| Certificate checks | 5.21 h | about 0 | 1.2 |
| Kernel proofs | 6.07 h | 2.59 h | 3.3 |
| Link proofs | 2.64 h | 0.90 h | 5.0 |
| Join proofs | 2.60 h | 0.68 h | 3.9 |

"Real work" excludes parsing the 2 GB plan, which every job did once or twice at about 20 s per
parse. Per job, net of that: kernel 30.7 s (6 s of it trace generation), link 10.6 s, join 7.5 s.
Kernel proofs peaked at 18–20 GiB. A job that only loads the plan and the export peaked at
6.2 GiB, so part of the kernel peak may be the worker's copy of the plan.

### Init prefix, AWS `m7a.4xlarge`

16 cores (Zen 4, AVX-512), 61 GiB. The first 3,450 declarations, 8.30M singleton rows, one
prover at a time.

| | 250,000 rows | 750,000 rows | 3,000,000 rows |
|---|---:|---:|---:|
| Batches | 24 | 8 | 3 |
| Packed rows | 5.29M | 4.33M | 3.76M |
| Planning | 232 s | 312 s | 267 s |
| Proving | 539 s | 294 s | 186 s |
| End to end | 785 s | 615 s | 461 s |
| Kernel peak memory | 4.3 GiB | 15.1 GiB | 30.8 GiB |
| Singleton rows/s, end to end | 10,575 | 13,501 | 18,024 |

Whole pipelines side by side at 250,000 rows, first 1,350 declarations:

| Provers × threads | Packed rows/s, whole machine | Against one prover | Cores busy |
|---|---:|---:|---:|
| 1 × 16 | 8,100 | 1.00× | 8.8 |
| 2 × 8 | 11,560 | 1.43× | 11.4 |
| 4 × 4 | 14,020 | 1.73× | 13.5 |
| 8 × 2 | 15,670 | 1.93× | not recorded |

Two provers at 750,000 rows gave 1.50× over one. The development box is about 1.3× slower than
this machine at planning and 1.6× slower at proving.

### Regression workloads, development box

`scripts/benchmark-init.py` derives two exports from `VLEAN_INIT_EXPORT` (default
`/root/vlean-ext/exports/init.ndjson`). It copies the executable once and measures
three fresh work directories per export, using 750,000 rows, 24,576 MiB and 16
Rayon threads. It checks load before each run and strictly verifies each
publication outside the measured interval.

The prefix stops after the same 3,450 declaration records as the AWS benchmark.
The reference layout covers eight batches with 4,550,620 packed rows.
The heavy export includes the three earliest successful census units in the
225,000–280,000 row band, their dependencies, the literal bootstrap and all four
quotient declarations. It keeps the original export order and intern table
indices. The reference layout covers 1,494 units and three batches with
1,866,464 packed rows. Comparable throughput uses the frozen census counts of
8,303,620 prefix rows and 2,836,973 heavy rows. The archived runs below report
their own recorder counts of 8,633,513 and 2,994,124 rows.

Median [min, max] of three runs in seconds, except the rate. The reference
build is `d60ce117` and the job-file build is `ab8e5ffc`.

| Metric | Prefix before | Prefix after | Heavy before | Heavy after |
|---|---:|---:|---:|---:|
| End to end | 797.15 [793.20, 801.94] | 809.19 [802.69, 829.54] | 299.37 [298.82, 304.22] | 300.08 [298.06, 302.61] |
| Record | 111.06 [110.98, 113.34] | 111.29 [110.69, 120.45] | 42.46 [42.24, 44.25] | 44.15 [43.41, 45.30] |
| Plan | 295.87 [295.79, 298.16] | 302.35 [299.73, 314.34] | 91.19 [89.91, 91.25] | 91.24 [90.62, 91.78] |
| Certificate checks | 2.08 [2.07, 2.13] | 0.73 [0.73, 0.74] | 3.35 [3.19, 3.37] | 0.31 [0.30, 0.31] |
| Kernel | 239.82 [239.42, 240.74] | 248.26 [243.94, 249.38] | 100.55 [99.67, 101.84] | 101.46 [100.66, 101.78] |
| Link | 84.44 [83.36, 84.68] | 83.18 [82.49, 83.90] | 31.15 [30.85, 31.24] | 30.64 [30.56, 30.82] |
| Join | 55.32 [53.78, 55.88] | 55.80 [54.70, 56.38] | 21.57 [21.20, 21.87] | 22.05 [21.99, 22.17] |
| Final | 1.46 [1.42, 1.49] | 1.41 [1.39, 1.46] | 1.37 [1.36, 1.47] | 1.41 [1.38, 1.44] |
| Publication | 3.11 [3.09, 3.24] | 3.21 [3.17, 3.24] | 2.36 [2.35, 2.38] | 2.38 [2.34, 2.41] |
| Startup and setup | 3.19 [3.15, 3.24] | 2.79 [2.79, 2.85] | 6.65 [6.53, 6.78] | 6.65 [6.50, 6.69] |
| Singleton rows/s, end to end | 10,830 [10,766, 10,884] | 10,669 [10,408, 10,756] | 10,001 [9,842, 10,020] | 9,978 [9,894, 10,046] |

The end-to-end median rises 1.5% for the prefix and 0.2% for the heavy
workload. Median certificate-stage time falls from 2.08 to 0.73 seconds for the prefix and from 3.35 to 0.31 seconds for
the heavy workload. Fresh runs start zero certificate workers. Maximum descriptor
load is 12.4 ms, including the link openings when required. Strict verification
accepts all twelve publications with identical batch plans and roots per input.

### Full Init storage and loading

An offline conversion uses the archived plan and the matching hash version at
`a4ccb6f0` with the current storage code. The 2.07 GB plan takes 18.3 s to
parse and produces a 25.7 MB index for 304 batches and 328 joins with the exact
original manifest bytes. A cached
plan-only invocation, including the full export, peaks at 0.88 GiB RSS. The
largest batch descriptor is 700 kB and its read, hash and parse take 18 ms.
The largest join descriptor is 482 bytes. The largest separate link opening is
1.70 MB and takes 6 ms to read, hash and decode. The cut witness archive holds
six binary files and uses 1.01 GB, with a second copy in the certificate cache.

The archived worker timings put about 12.3 h in full-plan loading and the
certificate stage. Applying the measured layout and checksum overheads to that
run gives an estimated 11.4 h end to end.

### What the baseline shows

- **Most of the time is not proving.** Plan parsing took about 10 h, planning 7 h, and real
  proving 4.2 h.
- **Planning is serial and repeats itself.** Each unit is recorded at least four times on one
  core: the record pass, the per-unit pass, a packing trial and a refill.
- **Proving leaves cores idle.** One job runs at a time. A kernel job keeps 4–7 cores busy, a
  link or join 10–13.
- **Throughput follows busy cores.** It stayed at 920–1,040 packed rows per busy core-second from
  one prover to four.
- **Larger batches are cheaper.** Links and joins cost about 12 s per batch on AWS whatever the
  batch size, and larger certificates share more derived facts (packed to singleton ratio 0.64,
  0.52, 0.45 at the three budgets). Memory is the price.

## Plan

Steps are ordered by time recovered. Full Init end-to-end estimates use archived
proof times. Planning and the regression workloads are timed separately.

| After step | End to end | Basis |
|---|---:|---|
| Reference pipeline | 23 h 39 min | measured |
| 1. Pipeline waste removed | about 11.4 h | archived stage times and offline loading measurements |
| 2. One-pass planner | see planning and regression measurements below | measured separately from full Init proving |
| 3. Machine-sized scheduler | no full Init timing | scoped regression measurements below |
| 4–5. Prover and structure | unknown | depends on prover and batch-layout experiments |

### 0. Instrumentation and benchmark

Run `scripts/benchmark-init.py` from the worktree. It builds once and freezes
the executable, or copies one supplied via `--binary`. Worker job lines report
phase wall times, CPU time, faults and memory peaks. The planner and queue report
progress on stderr. The `prove --json` result includes elapsed time, job seconds and
core-seconds by kind, and the expression-based singleton row estimate and rate. The benchmark
calculates the comparable rate from the independent Init row census.

### 1. Pipeline storage and certificate checks

The launcher holds the scheduling index and publication manifest. Workers read
only their job's inputs and receive the scope budget on the command line.
Link openings and cut certificates live outside the index. The launcher
streams certificate checksums and schedules only mismatches or missing files.
The original witness for each cut remains available for repair.

In representative prefix jobs, K spends 7.5 s generating traces at 1.5 cores,
23.8 s proving at 7.6 cores, and 1.9 s replaying natively on one core. Link and
Join spend 9.5 s and 7.5 s proving at 12.8 and 11.6 cores. Key generation takes
0.15 s for K and about 0.7 s for Link or Join. Self-verification takes 0.06 s for
K, 0.03 s for Link and 0.42 s for Join.

### 2. One-pass planner

Forked recorders share one import. The initial ranges use expression-node counts and fixed
fractions of the budgets. The coordinator accepts ranges in export order, verifies that their
imports are already available, bisects over-budget ranges, and handles a refused singleton
and its dependents. Oversized singletons go through judgment cuts. Completed recording
checkpoints bind the executable, export, initial tree and budgets.

A final batch publishes its certificate and job descriptor as soon as the coordinator accepts it.
K uses those inputs. Link adds the K proof and the batch's prefix openings and roots, already
known at acceptance. The canonical join tree and its global indices depend on the final plan.

At the regression budgets, the 55% packed-work estimate proposes 13 prefix and five heavy
batches, all accepted without splits. At 43% the planner emits ten prefix batches and four
heavy batches in 27.3 s and 25.0 s. The 49% probe emits 11 and five, including a heavy split,
in 33.0 s and 38.2 s. The single global estimate stays at 55%. Full Init already needs 83
splits at that setting. Larger proposed ranges would make the recorder repeat more work
on the dense parts of the library. The expression estimate is 14.07M singleton rows for
the prefix and 5.14M for heavy, compared with 8.30M and 2.84M in the census. On full Init
the estimate is 384.45M against 390.02M census rows.

#### Verified regression workloads

Each value is the median [min, max] of three runs. All six publications pass
strict verification. Preparation includes every stage before the first K job.
Throughput uses the same frozen singleton census for the job-file baseline
(`ab8e5ffc`) and the contiguous planner (`c52f9056`).

| Metric | Prefix baseline | Prefix contiguous | Heavy baseline | Heavy contiguous |
|---|---:|---:|---:|---:|
| Preparation (s) | 416.53 [414.51, 438.34] | 31.93 [30.61, 32.27] | 141.95 [140.80, 143.77] | 24.27 [23.85, 24.75] |
| K, link, join, final (s) | 387.96 [384.96, 389.37] | 509.58 [505.65, 510.98] | 155.50 [154.70, 156.16] | 201.37 [200.07, 202.84] |
| End to end (s) | 809.19 [802.69, 829.54] | 544.98 [539.40, 546.19] | 300.08 [298.06, 302.61] | 228.25 [226.45, 230.11] |
| Singleton rows/s | 10,262 [10,010, 10,345] | 15,237 [15,203, 15,394] | 9,454 [9,375, 9,518] | 12,429 [12,329, 12,528] |
| Batches | 8 | 13 | 3 | 5 |
| Packed rows | 4,550,620 | 4,908,682 | 1,866,464 | 1,965,178 |

Preparation meets the 60 s prefix and 45 s heavy targets. Proving takes another
122 s on the prefix and 46 s on the heavy workload, mostly in the extra links
and joins. A four-run alternating probe of the same 724,251-row kernel job
across the original and job-file builds gives median prove times of 24.17 s and
24.27 s. The earlier whole-prefix proving difference does not reproduce there.

#### Full Init planning

The scoped `vlean plan` probe at 1,000,000 rows and 28,000 MiB, with a binary
predating recorder resubmission (`4dd2b643`), takes 36 min 48 s
against the 30-minute target. It covers the archive's exact 55,053 units and
excludes the same 3,494 units (3,550 declarations). It produces 385 physical
batches, including two pieces of one judgment cut. The archive has 304 batches.
The packed count is 216,478,670 of 390,018,677 census singleton rows (55.50%),
compared with 209,523,269 (53.72%) in the archive.

The coordinator proposes 310 ranges, bisects 83 ranges and filters 13 after
exclusions. It consumes 487 recording attempts, of which 177 are re-recordings.
Median row fill is 61.2%. The counts in successive 10-percentage-point fill
bands are 33, 22, 19, 14, 24, 67, 85, 57, 37 and 27.

The coordinator peaks at 1.03 GiB RSS. The six recorders and coordinator peak
at 22.82 GiB of anonymous memory and 26.86 GiB in the cgroup including its file
cache. No recorder is killed. The work directory occupies about 43 GiB, with
cut witnesses hard-linked into the certificate cache.

Measured CPU seconds are 4,594 for recording, 3,424 for K trace measurement,
637 for native replay, 109 for the cut, 96 for certificate serialization and
hashing, 25 for ordered consumption and 22 for importing the export. Certificate
writes take 118 s of summed worker wall time including flushes. Average CPU
use is 4.08 cores. Ordered consumption spends 2,136 s waiting for recorders.

A full diagnostic at `fa463030`, with speculative midpoint recording and ordinary
certificate writes disabled, takes 28 min 52 s and emits byte-identical plan and manifest
files. Seven recorders start, with six remaining after four cgroup worker kills
trigger one exclusive retry. It queues 92 speculative halves and consumes 485
attempts, including 175 re-recordings and 11 filtered ranges. The coordinator
peaks at 1.05 GiB RSS, with 25.71 GiB of anonymous memory and 27.34 GiB total
in the scope. It sustains 5.34 busy cores and spends 1,652 s waiting for replies,
including 709 s at the lookahead limit and 23 s at the reservation limit. Its
CPU time is 4,646 s recording, 3,509 s measuring trace size, 646 s replaying,
113 s cutting, 24 s consuming, 23 s importing and under 1 s writing cut witnesses.
The 36 min 48 s certificate-producing timing is from the earlier planner. Rerunning
with ordinary certificate writes requires enough space for speculative files
alongside the retained complete work directory and the 6 GiB free-space floor.

A write-disabled probe of the compact-refill planner (`3a887f33`) at the same
budgets takes 30 min 32 s. It emits 360 physical batches and 364 Joins with
215,436,872 packed rows. The covered and excluded unit sets are unchanged.
Median row fill increases from 61.2% to 63.1%, and batches below 20% fill fall
from 55 to 32. All 25 attempted refills succeed. The six recorders consume
513 attempts, including 203 re-recordings, with no kills. The measured scope
peaks at 24.13 GiB without swap and averages 5.44 busy cores. Recording and K
trace measurement use 4,925 and 3,834 core-seconds. This is a layout diagnostic
without proof or ordinary certificate writes.

### 3. Machine-sized scheduler

One queue admits ready K, Link and Join jobs under the same memory and thread
budget as the streaming planner. Aligned subtrees and cut joins have fixed
statements before the plan is complete. A confirmed scope kill retries alone.
The planner's padded-cell cutoff does not change with the runtime fit model.

At 750,000 rows and 24,576 MiB, medium K batches with 290,662–544,527 rows and
9,930–12,089 MiB of variable padded-cell reservation peak at 7,643–8,573 MiB.
Two smaller prefix batches peak at about 4,700 MiB, and the 664,044-row batch
peaks at 14,791 MiB. Link peaks at about 4,200 MiB, early Join at about 3,900
MiB on the heavy workload and Final at 594 MiB. The runtime model reserves
5,120 and 9,216 MiB in the two measured bands. Outside them it rounds up the
larger of 1,024 MiB plus 24 KiB per packed row and 1,024 MiB plus 71% of the
variable padded-cell reserve, with a 16,384 MiB floor for the large stack band.
Link reserves 4,352–4,608 MiB. Binary Join
over Links reserves 4,352 MiB, and ordinary joins over Join proofs reserve
1,536–2,560 MiB. Rearrange has a 6,144 MiB initial scope.
The planner commits one third of the machine budget, with a 4 GiB floor
clipped to the plan and machine limits. It bounds its forked recorders using
256 MiB plus 6 KiB per expected live row.

| Scoped probe at the regression flags | Prefix (s) | Heavy (s) | Prefix / heavy busy proof cores |
|---|---:|---:|---:|
| Initial streamed queue | — | 188.12 | — / 8.84 |
| Fixed subtrees and recursive tail threads | — | 168.40 | — / 10.13 |
| Large-K headroom and spare threads | 350.56 | 163.77 | 11.27 / 10.52 |
| Tightened K bands, 20 thread slots | 336.85 | 173.21 | 11.70 / 9.75 |
| Mixed admission and balanced thread shares | 324.15 | 164.77 | 12.16 / 10.80 |
| Measured refill, including the first batch | 357.23 | 157.65 | 9.91 / 10.39 |
| First batch publishes immediately, before the stack-floor correction | 391.43 | 170.64 | 9.25 / 8.53 |

Each value is one run with strict verification. The last prefix probe uses
1,355 K, 1,424 Link and 989 Join core-seconds. Its last Link completes about
32 s before publication, leaving a mostly serial join path. An average of
4.73 cores are outside proof work during proving, including overlapping planning.
About 244 thread-slot seconds
are explicitly unassigned, mostly waiting on dependencies. A gap between
thread allotment and real CPU work accounts for most of the idle cores.

Refill reduces prefix/heavy batch counts from 13/5 to 10/4, and packed rows
from 4.909M/1.965M to 4.790M/1.928M. The prefix planner performs three additional
recordings and spends 232.9 instead of 169.5 core-seconds. It emits several more
large K jobs that cannot run together. In the first refill probe the first K
also waits for the first union to finish. Publishing the first batch directly
keeps that startup delay off the proving path, but changes which ranges merge.
The immediate-publication prefix has 11 K batches. A 560,637-row K uses
14,995 MiB after a scope kill at 14,848 MiB and succeeds on the exclusive retry.

At 28,000 MiB a single frozen build gives the following strictly verified
sweep. The preferred widths are six threads for both K and recursion, with
larger K jobs eligible for more.

| Workload | Row cap | Thread slots | Batches | Seconds | Busy proof cores |
|---|---:|---:|---:|---:|---:|
| Prefix | 600,000 | 20 | 12 | 329.69 | 11.25 |
| Prefix | 750,000 | 20 | 10 | 351.73 | 9.48 |
| Prefix | 1,000,000 | 16 | 8 | 361.73 | 8.17 |
| Prefix | 1,000,000 | 20 | 8 | 343.73 | 8.29 |
| Heavy | 750,000 | 20 | 4 | 181.02 | 8.53 |

The 600,000-row prefix is fastest in this sweep despite four additional Links
and Joins relative to the million-row configuration. The latter cuts proof
work to about 2,725 core-seconds at 20 slots, but five K scopes each reserve
over half the machine and their elapsed times sum to 250 s. At those measured
job times their serial memory demand alone exceeds the 210 s proof window
needed to average 13 busy cores. The planner avoids creating a large-stack K
when refilling two compact batches. Even so, at 1,000,000 rows the admission
model prices 241 of the 360 full-Init batches above half of the 28.5 GiB
admission ceiling on this box. The scheduler cannot overlap those K jobs.

At the regression flags (750,000 rows, 24,576 MiB), the compact-refill build (`3a887f33`)
uses the `VLEAN_CPU_SLOTS=20`, `VLEAN_KERNEL_THREADS=6` and
`VLEAN_RECURSION_THREADS=6` overrides. No refill fires in these runs.
All six fresh publications
pass strict verification. Values are median [min, max].

| Workload | End to end (s) | Census singleton rows/s | Busy proof cores |
|---|---:|---:|---:|
| Prefix | 324.38 [322.13, 324.48] | 25,599 [25,590, 25,777] | 12.29 [12.17, 12.37] |
| Heavy | 172.96 [171.75, 176.11] | 16,403 [16,109, 16,518] | 9.96 [9.94, 10.07] |

The prefix meets 330 s, but 26,000 rows/s requires 319.37 s at this census.
Heavy misses 150 s and both workloads miss 13 busy proof cores. Median K,
Link and Join work is 1,346/1,429/1,004 core-seconds on prefix and
566/550/430 on heavy. A prefix run starts K at 10.5 s, the first Link at
33.9 s and an aligned Join at 62.6 s, before planning exits at 65.3 s.
The scheduler commits up to 28,296 MiB on the prefix and 26,112 MiB on heavy.
In the median heavy run, the 16,896 MiB K cannot share the budget with two
medium K jobs. The last K starts at 85.3 s and its Link completes at 144.4 s.
Three dependent Joins and the final check then take another 22.4 s. The queue's
unassigned thread-slot seconds in that run are 592 waiting on dependencies,
201 for memory and 76 to retain space for a large K. The fastest measured
candidate for a full run is `--rows 600000 --memory-mib 28000` with 20 slots
and six-thread preferences. It is not a full-library optimum. The full proof
run remains gated on the regression targets.

The scoped release workspace suite passes 712 tests with 8 ignored in 36 min 15 s.
The debug recorder test exercises stopped and killed workers. A separate
scope-limit probe confirms that an OOM retries exclusively without excluding
an input. Eight SIGINT and SIGTERM probes at scope startup leave no worker
unit and release the run lock. One-job and streamed schedules strictly verify
the same publication and claim statements, with byte-identical plan and
manifest files and different proof bytes.

#### Default scheduler with elastic planning

The `196df9e5` release binary uses the regression flags (`--rows 750000
--memory-mib 24576`) with no scheduler overrides. The benchmark supplies the
machine's 16 Rayon cores, so the defaults are 20 slots and six-thread K and
recursion preferences. All six fresh publications pass strict verification,
with identical plan and manifest bytes per workload. No refill or scope kill
occurs in these runs.

| Workload | End to end, seconds, median [min, max] | Busy proof cores, median | First K start, seconds, median | Batches |
|---|---:|---:|---:|---:|
| Prefix | 349.39 [343.81, 362.58] | 11.62 | 10.55 | 13 |
| Heavy | 166.83 [159.79, 171.28] | 10.51 | 12.99 | 5 |

The heavy workload meets 173 s. The prefix misses 324 s even though the first
K starts at about the same time as in the earlier benchmark. In the prefix
runs, the median proving window is 333.63 s and the final link finishes about
33 s before publication. Readiness, scope admission and that dependency tail
remain material. This is not a full-Init timing.

The scoped release workspace suite passes 730 tests with 8 ignored. Debug
recorder tests recover a killed recording and preserve refill plan bytes.
A forced 128 MiB scope kill on K 0 under `--partial` is retried at 4096 MiB.
The publication passes strict verification with no exclusions.

On the first 4,500 Init declarations, `--rows 600000 --memory-mib 28000`
with default thread settings produces 61 batches and 17.85 million K rows.
Planning takes 544 s alone and 1,023 s while proving. The first K starts
11.71 s after invocation. The planner starts with six active recorders, then
spends 803 s with one. Neither the planner coordinator nor any K worker is
killed. One recorder needs a serial retry and a larger lease. All 61 K proofs
and 61 links finish within the 1,500 s probe, which stops with early joins
still running. A separate resume completes and passes strict verification.
The plan and manifest match the plan-only run byte for byte. This is not
a completed end-to-end timing.

For the 275 s with at least three ready K jobs (including both small and
large batches) and a pending link, the probe averages 19.91 of 20 admitted
thread slots, 12.12 of 16 busy cores, and 25,564 MiB reserved against
9,989 MiB sampled in the worker scopes. Scope usage peaks at 21,699 MiB
against 28,416 MiB maximum committed, with no swap. Keeping slots admitted
does not yet keep every physical core busy.

The matched 597,841-row K job spends 1.699 s on native replay in the
baseline log and zero in this binary. Reading and authenticating the
certificate takes 0.785 s versus 0.847 s. Trace generation takes 6.859 s
versus 6.531 s and proving takes 29.544 s versus 30.749 s. These are
matched job shapes from separate live schedules, not isolated A/B timings.

### 4. Prover internals

To investigate in this order, once step 0 gives the split.

- **Key generation per process.** Every kernel and link job regenerates the K key, a link job
  also builds the link key, and every join job generates both join keys. If this is seconds per
  job, use long-lived prover workers or keys cached on disk.
- **Local proof checks.** The kernel worker authenticates the certificate before generating
  traces and does not replay it natively. `ensure_proof` still verifies the proof locally
  before publication. Its cost is measured separately from proving.
- **Threading inside a kernel job.** The parallel part of a kernel job keeps 7.4 of 16 cores
  busy, and fewer as batches grow. Profile trace generation and the loops over the 231 AIRs.
- **Allocation.** The huge-page hint is off for kernel batches above 8,704 MiB because it was
  measured slower there. The run logged 4.1 billion minor page faults, but about 1,850 plan
  parses of 6 GiB each explain most of them. Measure faults and system time per job after step 1
  before trying another allocator or buffer reuse.
- **Kernel memory.** K needs about 18 GiB per million rows on AWS. Less memory per row means
  larger batches or more concurrent jobs on the same machine.

### 5. Structural levers

- **Default batch size.** Sweep `--rows` × concurrent jobs at fixed RAM to support a recommendation.
  `vlean` prints a suggested value for the machine it runs on and never chooses it itself.
- **Order for sharing.** Identical helper declarations are 5.5% of Init's singleton rows and sit
  a median 17,568 units apart. First test whether order matters at all: pack the same units in
  export order and shuffled, and compare the packing ratio.
- **Oversized units.** Seven units over the recording limit exclude 6% of Init's units through
  their dependents. Raise the limit on a larger machine or cut them.
- **GPU engine.** The backend ships a CUDA engine; vlean is fixed to the CPU engine.

## How it should scale

```
time ≈ startup + max(planning, proof core-seconds / busy proof cores) + tail + verification
```

- **Cores** set how many jobs run at once.
- **RAM per core** sets the batch size that still fills the cores. Filling 16 cores takes about
  four kernel proofs, so 250,000-row batches need about 1.1 GiB per core and 750,000-row batches
  about 3.8 GiB per core.
- **Example.** A 128 GiB, 64-core machine has 2 GiB per core. By the same rule it would run
  about sixteen kernel proofs at about 8 GiB each, so batches near 400,000 rows. Links and joins
  use more cores per job and less memory, so the real mix allows somewhat larger batches. Expect
  roughly 4× the proving speed
  of a 64 GiB, 16-core machine if throughput keeps following busy cores. That has been measured
  only up to 16 cores.

## Not planned

- **Rule and recursion changes.** The alias rule is deferred by decision. `inst-skip` fusion,
  multi-binder instantiation and join arity are open questions in DESIGN.md section 13 and belong
  there until the profile shows whether rows, cells or fixed costs dominate.
- **Parallel recording inside one batch.** Not needed while batches are cut up front and recorded
  side by side. It returns only for multi-million-row batches.
