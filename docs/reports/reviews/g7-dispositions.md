# G7 equality audit dispositions

The baseline for this audit is f543221. Line references below refer to the
vendored Lean kernel at that commit. Decision counts use the sum of calls to
infer, whnf, whnf_core and is_def_eq_core, including cache hits.

| Review finding | Recorder decision |
|---|---|
| F1. The full projection pass unfolds the selected field | c350e5a introduces separate positive and stuck-cache keys for cheap core reduction, core reduction with full projection subjects, and WHNF. Beta, zeta and iota continue in the selected mode. The recording hook uses the port's projection flag. |
| F2. One-sided lazy delta | c350e5a tries the opposite projection application before taking a delta step. If the projection sticks, its reason is preserved and the selected definition is unfolded. |
| F3. Matching projections | fe1754d consults the port's lazy delta step on the two subjects. When the port selects subject equality, emission tries the checked defeq-proj premise. When both reach constructors it compares the selected fields. |
| F4. Congruence and eta | fe1754d compares ordinary application heads and then term arguments from left to right, retaining the rank of each prefix. Equal regular heads use Lean's separate outside-in arguments-first path. Structure eta follows ordinary application comparison. Unit equality follows structure eta. The explicit string-literal / String.ofList pair is retained before delta so the six-member string fixture still exercises defeq-string. Moving it after delta at fe1754d lost that case (five members). |
| F5. Failed alternatives, oracle lifetime | An admission already uses one oracle throughout emit_admission (tc.rs, admit_recorded). Independent oracles for standalone hooks preserve the decision caches. The port's failed comparison is insufficient to rule out an emission derivation: the catalogue compares literal universe trees and can use earlier scoped providers. Witness failure can change as providers are added or rolled back. Keep speculative alternatives transactional. Their failures cost search time but contribute zero retained rows. |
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
