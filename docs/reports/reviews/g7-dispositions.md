# G7 equality audit dispositions

The baseline for this audit is f543221. Line references below refer to the
vendored Lean kernel at that commit. Decision counts use the sum of calls to
infer, whnf, whnf_core and is_def_eq_core, including cache hits.

| Review finding | Recorder decision |
|---|---|
| F1. The full projection pass unfolds the selected field | c350e5a introduces separate positive and stuck-cache keys for cheap core reduction, core reduction with full projection subjects, and WHNF. Beta, zeta and iota continue in the selected mode. The recording hook uses the port's projection flag. |
| F2. One-sided lazy delta | c350e5a tries the opposite projection application before taking a delta step. If the projection sticks, its reason is preserved and the selected definition is unfolded. |
| F3. Matching projections | fe1754d consults the port's lazy delta step on the two subjects. When the port selects subject equality, emission tries the checked defeq-proj premise. When both reach constructors it compares the selected fields. 7d95c5a removes a second, unconstrained oracle comparison after lazy delta is inconclusive. Unit 2715 spent over 5,000 sampled stack frames in that comparison and exhausted the first-pass allowance. The selected-field witness takes 11,458 rows. If both projections stick, checked subject congruence remains available. |
| F4. Congruence and eta | fe1754d compares ordinary application heads and then term arguments from left to right, retaining the rank of each prefix. Equal regular heads use Lean's separate outside-in arguments-first path. Structure eta follows ordinary application comparison. Unit equality follows structure eta. The explicit string-literal / String.ofList pair is retained before delta so the six-member string fixture still exercises defeq-string. Moving it after delta at fe1754d lost that case (five members). |
| F5. Failed alternatives, oracle lifetime | An admission already uses one oracle throughout emit_admission (tc.rs, admit_recorded). Independent oracles for standalone hooks preserve the decision caches. b4f87b8 shares the port's level and right-to-left argument comparison and its semantic failure cache for equal regular heads. Existing scoped witnesses and literal universe congruence are tried first. Other speculative catalogue alternatives remain transactional, because witnesses can change as providers are added or rolled back. A sampled stack in 6315 showed nested failed argument witnesses and rollback. The semantic guard reduced emission time from 126.98 s to 0.21 s for the same 12,474 retained rows. |
| F6. Proof irrelevance on recursive comparison | The catalogue has one-sided defeq-red and symmetry. Reconstruction can therefore reverse the orientation of a subgoal. Infer and WHNF have caches in the admission oracle. Keep the quick and proof-irrelevance checks on the actual oriented subjects, including on a reduction re-entry. |
| F7. Reflection | 83b34c8 uses the port's WHNF decision on a closed expression compared with Bool.true and records the successful reduction. It recognizes both orientations because defeq-red is one-sided. |
| F8. Literal arithmetic | 83b34c8 tries closed arithmetic on either side before selecting a definition. Full WHNF also tries a natural operation before unfolding. Eager evaluation follows the oracle's flag. |
| Additional application reduction | 9a1a53d passes the complete constant-headed spine to iota, including surplus arguments. The old code tried recursor reduction on each prefix. Quotient eliminators keep their saturated witness so the existing constructor-element mutation test isolates the Get premise. The overapplied quotient fixture otherwise carries a nonempty tail (array 32 instead of 0). |

**Rule granularity.** Lean can instantiate multiple lambda bodies in one kernel
operation (type_checker.cpp, lines 510–521), and compare a binder telescope
with accumulated substitutions. The catalogue's red-beta, defeq-lam and
defeq-pi each bind one variable. Recorded typings, level comparisons, digit
facts, projections and substitutions require explicit premises. The denominator
counts calls into the port, including constant-time cache hits. Each retained
row in the numerator is a rule instance at catalogue granularity.

**Universe representation.** The early literal congruence pass accounts for
trees that simplify to the same port expression. Removing it could force delta
on two definitions whose levels already agree. Preserve the earlier
certificate-wide provider lookup for the same reason. The old small-parameter
AIR debugger and production K prover both check the resulting certificates.


## Pre-census implementation review

1. The regression coefficients now have a dedicated variable in the summary.
2. At 01ac141 all seven AIR certificates compared byte-identical with the
   proved sample. The second bounded scan used 7d95c5a. The final census worker at b4f87b8 also checks each core field and applies the regular-head decision. The AIR sample also
   includes 210, 2715 and 22756.
3. Every absent scan row is now a not-attempted blocker, including in the
   transitive name lists.
4. While the original deadline permits, a failed first scope is followed by
   a first-pass recovery of absent rows, then the raised-cap retry. The
   outer scope bounds the physical charge, while per-worker anonymous memory
   retains the first census's sampling definition. A hard child cgroup limit
   on total charge would also count compressed output pages.
5. Layout failures retain their exit status, limit and error log. They stay
   outside modeled whole-unit fits. Unvisited certificates may have an
   explicitly conditional statistical estimate.
6. The strict count and RAM table share the fresh layout fit. A G6 cost donor
   can supply a cost for an independently evidenced fit. It cannot establish
   a new whole-unit fit.
7. Section 11.3 records the explicit String.ofList and saturated quotient
   witness choices under decision 102. Both use the existing rules. The
   quotient-element mutation and the six-member string fixture remain intact.
8. Application head comparison now uses the same optional premise helper as
   argument comparison, including its test-only mutation path.
9. The recorded local and transitive thresholds carry separate denominators.
10. The driver first queries the compiled worker for census-metrics support.
    It checks each successful row for counters and dependency metadata.
11. The scanner emits certificates only on an opaque-theorem native pass.
    A successful retry with theorem unfolding classifies the unit as
    uncovered and produces no certificate or rows-per-step ratio.

The first bounded scan exposed a natural arithmetic cycle in unit 210.
Stack samples alternated literal expansion with successor compression.
7d95c5a compares successors before reduction and rejects disjoint zero and
successor constructors in a speculative equality. Unit 210 then replayed
with 4,196 rows. Both corrected cases have regression pins. The abandoned
scan remains in target/g7/census and shares the restarted scan's time budget.
