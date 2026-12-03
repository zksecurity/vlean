# Performance

The comparable throughput metric is **singleton rule rows per second from
export read to publication**. Strict verification is outside the publication
timer. The independent census gives 390,018,677
singleton rows for supported Init. Packed rows depend on the layout.
Timings below use 16 Zen 2 cores and 30 GiB of RAM.

## Full Init plan-only

At `ed29927`, `vlean --json plan` on the pinned Init export with
`--rows 1000000 --memory-mib 28000` exited 0 in **57 min 18.71 s**.
It covered **58,547 admission units**, with none skipped or excluded, and
wrote `after.vlist`. The planning scope peaked at **19.75 GiB** and the work
directory occupied **48.09 GiB**. The plan has **370 logical batches and 397
physical K batches**, with **8 units cut into 35 pieces**. The after-root is
`40d4e59d4687032d13f3f9c0009791db71a5d60632bae94c4c8acaa64b084050`.
No proofs were generated.

## Full Init (historical run)

`c2f1d497`, `--partial --rows 1000000 --memory-mib 28000`, default
threads. Publication takes **3 h 23 min 26 s**, or **31,953 singleton
rows/s**. Strict verification accepts unconditionally in 64 s, with
55,053 units covered and 3,494 excluded. The original run (`a4ccb6f0`)
at those flags takes 23 h 39 min, or 4,581 singleton rows/s. The tuned
run is **6.98× as fast** at the same coverage.

| Job | Count | Core-s | Median wall (s) | Median / max scope peak (MiB) |
|---|---:|---:|---:|---:|
| K | 360 | 50,896 | 46.35 | 15,085 / 16,801 |
| Link | 360 | 39,526 | 20.07 | 4,069 / 4,188 |
| Join | 364 | 25,809 | 16.06 | 2,198 / 4,097 |

The queue has 27,595 MiB at startup. Sampled memory peaks at 23,717 MiB
and averages 13,015 MiB against 25,142 MiB committed during proving.
There are no proof-scope or machine-level OOM kills. Nine recorder
processes hit the planner scope limit, recovered by six retries. The
service and proof scopes use no swap. Host processes outside the run
have 2.4 GiB swapped before launch, with 13.4 MiB swapped out during it.

The first K starts at 49 s. Planning completes after 1 h 12 min, by
which point 147 K proofs and 18 Links are complete. Recording spends
61 min two-wide and 9.5 min one-wide, but large K jobs and the planner
lease leave little room for recursion during that period. Busy cores
average 6.84 during overlap and 12.48 afterward, with a best 15-minute
window of 14.28. The post-plan backlog average is 12.52, below 14.5.
One 3 min 25 s sampler gap is omitted from the sample averages.

The run takes 38 min longer than the 2 h 45 min prediction. Proof CPU
is close to the projection (116k versus 119k core-s), but its predicted
13–14 cores do not hold as a run average (10.45 actual). The 254 K jobs
at more than half the admission budget occupy 2 h 32 min of serialized
proving. The scheduler records 41.5k idle capacity-seconds blocked on
memory and 18.5k on trace promotion, with 151 successful promotions.
The last K waits 2 h 09 min to
start after its batch is published, then its Link, six Joins and final
assembly take 49 s after K finishes. Publication writing takes 23 s.

## Admission and recording

Each proof runs in a swap-free scope. The sum of the hard limits fits the
launcher's memory budget. A single K can start its read and trace phase in
an idle memory gap and wait for its full proving limit. There is no
statistical memory overcommit. CPU admission charges measured demand by
job kind and phase, with a separate cap on nominal threads. The planner
measures ordinary K shapes without forming the padded matrices. Cut jobs
retain the larger lease needed to inspect traces.

Fresh proofs of the first 4,500 Init declarations at 600,000 rows and
28,000 MiB used default thread settings. Admission budgets were 28,572 and
28,581 MiB. The tuned measurement uses `d6518a5e`. Both runs covered
4,468 units in 61 batches and excluded the same 32. The plan, manifest
and strict verification result were byte-identical.

| Metric | Reference (`f1a475a3`) | Tuned scheduler |
|---|---:|---:|
| Publication wall (s) | 1,549 | 1,475 |
| Streamed planning wall (s) | 1,054 | 1,117 |
| Busy cores, whole proving window | 12.19 | 13.15 |
| Busy cores, ≥3 ready K after planning | 14.16 | 14.86 |
| Reserved/sampled MiB in that backlog window | 18,093 / 7,340 | 26,611 / 12,104 |
| K / Link / Join core-s | 5,411 / 6,508 / 4,912 | 5,489 / 6,886 / 5,032 |
| Proof / recorder scope kills | 0 / 2 | 0 / 2 |

The post-planning backlog windows lasted 186 and 80 seconds. Peak sampled
scope memory fell from 22,502 to 20,900 MiB. Neither run caused host
swap-outs or a host-level OOM. Proof CPU rose 3.4% in aggregate, with the
Link increase also present at the same four- and five-thread widths.
Planning at this small row cap still has a long serial cut path. At the
selected million-row setting the fitted slice finishes planning in 399
seconds, with one active recorder for 111 seconds and two for 228.

## Layout choice

Same 4,500 declarations, default thread settings, 28,000 MiB. All
publications pass strict verification. The final cap fit measurements
use `d6518a5e`; the intermediate layouts use the same admission rules
with earlier cap fits.

| Rows | K / Link / Join | Wall (s) | Mean K / Link / Join core-s |
|---|---:|---:|---:|
| 600,000 | 61 / 61 / 75 | 1,475 | 90 / 113 / 67 |
| 750,000 | 42 / 42 / 52 | 1,247 | 103 / 109 / 68 |
| 1,000,000, initial cap fit | 23 / 23 / 23 | 891 | 130 / 110 / 74 |
| 1,000,000, calibrated wide K | 23 / 23 / 23 | 734 | 134 / 113 / 71 |

The million-row settings reduce recursive work enough to win even at
lower utilization on the short slice. A near-million-row K at 2²⁶ GKR
leaves peaked at 15,547 MiB and reserved 16,896 MiB with the calibrated
model, down from 26,368 MiB with the row proxy. Lowering the million-row
heavy bucket to 16,000 MiB produces six batches rather than four and
takes 154.11 rather than 131.48 seconds. The launcher suggests 1,000,000
rows with 28,000 MiB for this machine class.

## Regression workloads

`scripts/benchmark-init.py` times three fresh proofs per export at 750,000
rows and 24,576 MiB, with default scheduling. Strict verification is
outside the timer. These measurements use `d6518a5e`.

| Workload | Median seconds [min, max] | Target |
|---|---:|---:|
| Prefix | 307.15 [299.27, 307.39] | 324 |
| Heavy | 147.47 [146.11, 148.23] | 167 |

All six publications verify, with byte-identical plan and manifest files
within each workload.

The prefix regression was an admission cliff. Two medium K workers and
two Links needed 28,672 MiB under the prior caps. The regression measurements
had 27,146–27,392 MiB available to the queue. At a controlled 27,200 MiB
budget, the same thirteen batches take 352.75 s on the reference and 312.59 s
with the fitted scheduler. Time with two K and two Links running goes from
zero to 34.27 s. Both publications pass strict verification.

## Verification

The scoped release workspace suite passes 734 tests with nine ignored.
The debug recorder fixtures exercise kill recovery and live lease growth
after a real scoped OOM. One-job and concurrent schedules at different
machine memory budgets strictly verify the same publication and claim
statements, with identical plan and manifest bytes.

## Scope

The prover stack, circuit constraints, keys and proof parameters are unchanged.
Execution caps and thread grants never determine a successful plan or its
publication statement. `VLEAN_RECORD_MEMORY_MIB` lowers the planning scope
allowance independently of K memory. This replaces the historical terminal
singleton row cap with a memory-bounded retry. Only the explicit, plan-bound
`--record-rows` option can exclude a unit for exceeding a live recording row
limit. Further prover-internal work is outside this scope.
