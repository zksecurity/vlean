# Recorder synthetic profile, 2026-11-17

Source: `7162dca` (profiling changes over `df47bd4`). Raw samples:
[recorder-profile.jsonl](recorder-profile.jsonl). These are scoped event measurements, not
serialized certificates or a real Init throughput estimate.

Reproduce from the repository root:

```sh
cargo run --release -q -p vlean-trace --features recorder-metrics --example recorder-profile -- 3 > /tmp/recorder-profile.jsonl
```

Rust 1.91.1, x86_64 Linux, AMD EPYC-Rome virtual CPU, 16 visible CPUs. Single-threaded
harness, no CPU pinning or frequency control. Three samples of each case in one process;
times below are medians, not a statistical confidence interval. The schema catalog is warmed
before samples. Inputs are built before timing. Port and recording runs use separate fresh
arenas. The port baseline is structural substitution or inference, as appropriate; admission
and carried-type walks have no baseline. Recording inference includes the authoritative port
and event reconstruction. The optional visit counters and counting allocator add overhead,
so timing ratios must not be treated as production overhead measurements.

## Workloads and accounting

- `shared_dag`: n shared application nodes built by repeatedly using the previous node as both
  children, rooted at bound variable 0; substitute Prop. This is a structural relation test,
  intentionally not a well-typed application. It asserts exactly n+2 witness rows.
- `nested_binders`: n lambdas with domain `Sort u` and innermost bound variable 0; infer through
  the real TypeChecker recording hook, including operation and row-scope validation.
- `admission_shared` / `admission_distinct_scopes`: 1/4/16/64 independently named definitions
  of the eight-binder term, sharing parameter name u or using distinct parameter names.
  Types are built as Pi chains before timing. Every declaration goes through
  `Recording::admit_declaration`; arenas stay alive, and the supplied axiom-set handle is 0
  (its contents still belong to materialization/A3). Input arena nodes are in the raw data.
- `carried_type_walks`: n registered locals; the next carried type is `let _ : Type := x in Type`
  referring to the previous type-valued local. Types reduce to Type. Perform n fresh `fvb`
  walks over the final type; registration is outside timing. This isolates repeated carried-type
  traversal rather than claiming to be an admitted declaration.

`heap_peak_delta` and `heap_retained_delta` measure process live **requested allocation bytes**
above the post-setup baseline, with a global System allocator wrapper tracking alloc/realloc/free.
They exclude allocator metadata, fragmentation, stack and RSS. Retained is a net delta (including
freed input declaration buffers); it is not an isolated witness allocation total. Peak deltas
include recorder maps, rule fields, scratch walks and kernel growth. JSON formatting and
rule-size serialization happen after measurement. `allocation_calls` counts alloc/realloc calls.

Journal accounting records the high-water entry count, reserved Vec bytes, and live owned
payload capacity bytes (keys, old arrays and old admission parameter lists). The last two are
separate maxima; summing them is an upper bound, not a simultaneous sampled peak. Memo-key
clone bytes count the element lengths copied to the map by transactional memo inserts only,
and clone allocations count those inserts' nonempty scope/source-scope/argument vectors.
They exclude scope/source-scope copies made while building lookup keys (including cache hits),
row scope copies and checkpoint scope copies. Those costs are included in overall allocation
and heap figures but are not attributed separately. `rule_scope_bytes` measures row scope
contents, not the number of copies. Every fixture has at most one universe parameter; distinct
scopes vary parameter identity, not scope length. Multi-parameter scopes and per-lookup key,
row and checkpoint clone attribution remain planner/optimization follow-ups. Cleared journals
keep their reserved Vec capacity. Metrics are thread-local, support one active recorder per
thread, and must be reset outside transactions. A misplaced reset is diagnosed by a debug
assertion on payload removal; release removal saturates instead of wrapping. It does not restore
accurate counters after misuse. Counters are disabled in default builds.

`fvb_nodes` counts memo misses per walk, including carried types; `scope_expression_nodes`
counts unique expression visits per scope walk. `row_scope_fields` counts validated fields
whose expression/level content is walked. These overlap: row validation invokes both `fvb`
and scope discovery. They attribute work by visits, not separate elapsed CPU time.
`rule_json_bytes` is the sum of JSON-encoded RuleInstances; `rule_scope_bytes` is the sum of
scope element lengths in bytes. These describe witness size and exclude array/map storage,
JSON collection delimiters and certificate materialization. Raw samples also include snoc table
lengths, arena nodes and local-context entries.

## Results

![Measured scaling](recorder-profile.svg)

| Case | Size | Recorder ms | Port µs | Rows | Peak heap KiB | Journal entries | Journal reserved / payload B | fvb visits | Scope visits |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| shared_dag | 8 | 0.048 | 2.97 | 10 | 14.5 | 10 | 1792 / 240 | 54 | 0 |
| shared_dag | 16 | 0.077 | 2.80 | 18 | 26.4 | 18 | 3584 / 432 | 170 | 0 |
| shared_dag | 32 | 0.132 | 4.60 | 34 | 50.3 | 34 | 7168 / 816 | 594 | 0 |
| shared_dag | 64 | 0.385 | 6.34 | 66 | 98.1 | 66 | 14336 / 1584 | 2210 | 0 |
| nested_binders | 8 | 0.305 | 5.00 | 34 | 56.5 | 25 | 3584 / 540 | 728 | 465 |
| nested_binders | 16 | 0.583 | 3.70 | 66 | 110.1 | 49 | 7168 / 1052 | 2276 | 1433 |
| nested_binders | 32 | 1.678 | 5.14 | 130 | 218.1 | 97 | 14336 / 2076 | 7868 | 4905 |
| nested_binders | 64 | 5.996 | 8.04 | 258 | 434.4 | 193 | 28672 / 4124 | 29036 | 17993 |
| admission_shared | 1 | 0.829 | — | 119 | 184.6 | 84 | 14336 / 1528 | 2387 | 1534 |
| admission_shared | 4 | 2.944 | — | 476 | 681.7 | 84 | 14336 / 1528 | 9548 | 6136 |
| admission_shared | 16 | 12.870 | — | 1904 | 2682.5 | 84 | 14336 / 1528 | 38192 | 24544 |
| admission_shared | 64 | 48.905 | — | 7616 | 10682.8 | 84 | 14336 / 1528 | 152768 | 98176 |
| admission_distinct_scopes | 1 | 0.841 | — | 119 | 184.6 | 84 | 14336 / 1528 | 2387 | 1534 |
| admission_distinct_scopes | 4 | 2.982 | — | 476 | 689.9 | 84 | 14336 / 1528 | 9548 | 6136 |
| admission_distinct_scopes | 16 | 11.913 | — | 1904 | 2712.4 | 84 | 14336 / 1528 | 38192 | 24544 |
| admission_distinct_scopes | 64 | 54.992 | — | 7616 | 10799.5 | 84 | 14336 / 1528 | 152768 | 98176 |
| carried_type_walks | 8 | 0.020 | — | 0 | 1.0 | 0 | 0 / 0 | 136 | 0 |
| carried_type_walks | 16 | 0.076 | — | 0 | 2.0 | 0 | 0 / 0 | 528 | 0 |
| carried_type_walks | 32 | 0.323 | — | 0 | 3.9 | 0 | 0 / 0 | 2080 | 0 |
| carried_type_walks | 64 | 1.284 | — | 0 | 7.7 | 0 | 0 / 0 | 8256 | 0 |

## Interpretation and remaining work

Structural memoization removes the previous exponential row growth: the shared DAG has n+2
rows, including at n=64. Repeated validation still revisits shared subterms: `fvb` visits
increase approximately quadratically, from 54 to 2,210 across n=8..64, despite only 10..66 witness rows.

Nested inference produces 4n+2 rows, while fvb and scope visits grow approximately quadratically
on this family. At n=64 the recorder visits 29,036 fvb nodes and 17,993 scope expression nodes.
This supports targeting per-operation/per-scope traversal reuse before assigning library-scale
budgets. It does not establish an asymptotic bound for all terms.

The 64-declaration distinct-scope batch retains 7,616 recorder rows, 4,737 kernel arena nodes
and 3,072 locals. Input arena nodes are 1,089; kernel growth contributes the remaining 3,648.
The shared batch also grows (3,099 nodes and 3,072 locals), since each admission opens fresh
binders. The journal's 84-entry peak stays per declaration, while witness and live arenas grow
across the batch. Clearing the journal therefore does not bound batch memory. The isolated
carried-type workload visits n(2n+1) nodes, showing the cost of n repeated walks over an n-deep
carried-type chain even with per-walk DAG memoization.

This closes the requested synthetic measurement, not performance readiness for Init or Mathlib.
Next steps: reuse traversal results safely with scope/variable identity in cache keys; measure
real supported Init batches after materialization; establish row/heap/time budgets and a batch
planner; measure RSS and allocator effects separately. No numerical large-library budget is
selected from these small synthetic samples. No optimization or admission semantics changed.
