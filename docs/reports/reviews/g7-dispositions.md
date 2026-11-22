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


## Reduction paths

| Vendored type_checker.cpp | Port and retained witness |
|---|---|
| whnf_core, lines 464–495, immediate terms and cache | Variables without a local value, sorts, binders, constants and literals stop at the head. Export loading already removes metadata. Lean may reuse a previously cached full core result in a cheap query. Recording keys its positive and stuck lookups by mode and scope so it can supply the required derivation. |
| whnf_fvar and zeta, lines 406–412 and 538–540 | A let expression substitutes its value and continues in the same mode. Lean can also follow a let-bound local declaration. Decision 17 substitutes the value in recorded terms. A standalone request to reduce a let-bound free variable has a documented refusal. |
| reduce_proj, lines 415–450, and whnf_core, lines 499–505 | The projection flag selects core reduction or WHNF on the subject. A string literal is expanded and normalized. Parent, field index and selected argument are authenticated by red-proj or its string variant. Reduction then continues on the field in the original mode. |
| Application head and beta, lines 506–535 | Lean gathers the entire spine, normalizes its head and consumes consecutive lambdas together. A constant-headed recursor uses the full spine. Changed nonconstant prefixes use red-app, and each lambda requires a red-beta and a substitution witness. This is the rule-granularity proposal in §14. |
| Quotient and inductive reductions, lines 387–402 | Quotient reduction uses WHNF on the major. Its saturated witness carries surplus arguments through red-app. Inductive reduction uses the cheap-recursor flag on its major, including a string expansion. The recorded K-like, structure-eta and literal cases include the extra typing and constructor evidence specified by each rule. |
| whnf, lines 702–740 | After full-projection core reduction, the recorder tries natural arithmetic, then one delta head and repeats. A changed core result re-enters the WHNF query so an existing witness can be reused. Rechecking a core-normal result can cost a cache lookup. Carrying one delta step through an application requires a reduction row per prefix. |
| lazy_delta_reduction, lines 949–1077 | Natural offsets precede closed arithmetic. The one-sided projection preference precedes head delta, and regular equal heads share the port's argument decision and failure cache. Other heads follow reducibility hints. Nat digit witnesses authenticate accelerated arithmetic. |
| is_def_eq_core, lines 1128–1203 | The ordered comparison, matching projections, reflection and the final application/eta/unit cases are itemized in F1–F8 above. Equality re-entry can add a symmetry or one-sided reduction witness. Scope-aware provider lookup and literal-level congruence can settle obligations earlier than native delta. |

The order of successful port reductions and the number of rows needed to
check them are distinct measurements. For 3657, 3679 and 4055 the sets of
delta-unfolded constant names in the finished certificates and the port
matched exactly. [Name and iota comparisons](../init-row-census/g7/projection-check.json).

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

## Final independent review

The reviewer inspected f543221..adccc81. The unedited report is
[archived here](g7-final.md).

1. **Regression coverage.** Six Cargo tests at 5a994bb implement the design
   review's synthetic cases. They distinguish cheap-core, full-projection
   core and WHNF on a projection exposed by beta, including the recording
   hook. They assert which definitions may unfold for a projected regular
   head and for one-sided delta in each orientation. Matching projections
   exercise both subject congruence and agreement on just the selected field.
   Constructor congruence precedes structure eta. A stuck full projection
   preserves its subject refusal and emits zero rows. The separate export
   regression also replayed and matched all six exact row counts.
   [Cargo tests](../../../crates/vlean-trace/src/emission/kernel_order_tests.rs),
   [export checks](../init-row-census/g7/verification.json).
2. **Authority and exceptions.** Decision 102 lists the four recorder-only
   choices. DESIGN §11.3 describes their operation. Section 14 item 26
   records the open owner question and recommendation. The commissioning
   brief authorizes proceeding with a derivation-only choice. The entry
   attributes this implementation choice to the coordinator.
3. **Before data.** The report, DESIGN §10.25 and the reproducible summary
   now distinguish the 4,563 first-census measurements (40.4% reduction)
   from the 53,876 reused measurements (10.2%). Together they account for
   the reported 34.5% reduction. The 631-row before result for 6476 was reused.
4. **RAM extrapolation.** The report compares the stipulated formula to
   the line through both real proofs. Their 3.46% difference at 4411 and
   1.69% difference at the 192 GB modeled batch describe model sensitivity.
   The 192 GB case fills to the formula, without a separate reserve.
5. **Scope and build provenance.** The systemd journal has exact memory
   peaks and timestamps for every sizing invocation, all with zero swap.
   The largest sum of overlapping scope peaks was 9.76 GiB. The interval
   from first pilot scope start to final layout scope exit independently
   corroborates the 1 h 51 min duration. Run summaries identify the two
   driver checkouts. The verified worker hash identifies the frozen
   recorder. The standalone rerun's six rows, commitments, checkout and
   dirty status are now archived. [Journal accounting](../init-row-census/g7/scope-accounting.json.gz),
   [verification ledger](../init-row-census/g7/verification.json).
6. **Roadmap.** The G7 census supersedes the 3,920 outstanding measurements.
   The real unsplit proof closes the specific 3679 cutter-memory question
   for this goal. The roadmap retains 3566/7993 cut search and adds the
   48690 memory investigation and the §14 follow-ups. Finding 1's tests
   were implemented in this step.
7. **Population invariants.** All 69 recordings above 20 rows per decision
   call have substitution and abstraction as their largest retained family.
   Their indices and per-unit explanations are archived. Of 15,193 units
   with positive port iotas, the maximum retained red-iota count divided by
   port iotas is 2. Across 43,341 units both counts are zero. The remaining
   12 have four red-iota-eta witnesses each and zero port iotas, so a
   universal multiplicative iota bound does not hold. The exact delta-name
   sets match on 3657, 3679, 4055 and both bounded snapshots of 48690.
   The population ledger collects rule kinds and event kinds, without
   per-constant names. A population-wide name-set comparison remains a
   diagnostic for a future instrumented census. The reference checker
   and K check the actual catalogue witnesses.
   [Population counters](../init-row-census/g7/population-checks.json).
8. **Packed ceilings.** The report gives the singleton interaction and
   table-height densities and the resulting conditional sensitivity at
   the 192 GB peak. Because packing can change table composition and
   padding, an empirical density comparison cannot certify an unbuilt batch.
   The model retains the explicit ceiling assumption for those batches.
9. **Calibration certificate.** The single authorized 120–150 million
   cell proof used retained 3949. Its original certificate hash, new proof
   measurements and 20 GiB scope are archived. The G7 certificate for 3949
   instead has 280,308 rows and 67,678,930 cells. The calibration used
   the original input to reach the specified size.
10. **Sample field.** `matches_original_seven_sample` is null for the three
    additional units. The ten separate final-census hash matches and
    22756's historical byte comparison remain recorded.
11. **Reflexivity.** A debug assertion at the ordinary application
    congruence entry documents the nonreflexive precondition. The quick
    equality check omits the reflexive premise.
12. **Bool reflection.** Section 11.3 describes both orientations and
    re-entry after a one-sided reduction, with the oracle WHNF cache.
