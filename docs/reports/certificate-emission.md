# A2 certificate emission, 2026-11-17

The emitter produces certificate **version 1**, with the 98 unchanged base-calculus rule schemas
and seven import-interface kinds. This is witness generation; A3 derivation checking and the
kernel circuit remain unimplemented. A codec round trip or an emitted file is not an acceptance
claim, and conditional imports do not assert that providers exist in a proved context.

## Reproduce the fixtures

Lean v4.36.0 and lean4export df81913 are pinned. `tests/lean/regenerate.sh` regenerates the
checked-in NDJSON from the Lean sources and from the selected built-in Init declarations.
Set `VLEAN_EXPORTER` to the pinned exporter's binary path. The script uses the pinned elan
version and adds `tests/lean` to LEAN_PATH; generated `.olean` files are ignored.

```sh
VLEAN_EXPORTER=/root/vlean-ext/lean4export/.lake/build/bin/lean4export tests/lean/regenerate.sh
cargo run -p vlean-trace --bin vlean-certify -- tests/lean/PhaseA.ndjson target/phase-a.cert.json \
  --export baseP --export baseProof --export polyId --export deltaId --export letId \
  --export idProof --export useAxiom --export propAlias --export throughDelta --export throughLet \
  --prims 0,0,0,0,0,0,0,0
cargo run -p vlean-trace --bin vlean-certify -- tests/lean/InitSelected.ndjson target/init-selected.cert.json \
  --export id --export Function.comp --export Function.const --export Eq.symm --export Eq.trans \
  --prims 0,0,0,0,0,0,0,0
```

`--prims` is mandatory and supplies eight canonical BabyBear integer limbs. The all-zero
commitment above is an explicit fixture input, not a computed primitive-table commitment.
The base-calculus emitter uses no primitive-rule rows. A later checker/verifier must bind this
field to the expected primitive-table commitment; these fixture commands do not settle that
future table specification. `--bincode` selects the fixed-width little-endian binary transport.

Phase A emits 10 slots, no imports, 62 expressions and 176 rule rows. The Lean source includes
axioms, a polymorphic identity, dependent binders, theorem admission and uses of an admitted
constant. `throughDelta` and `throughLet` force the delta and zeta rules during type comparison.
The selected Init batch emits 5 exports, 4 imports, 678 expressions and 1,491 rule rows.
It opens Eq's inductive, constructor and recursor interfaces, plus a simple definition.

Fixture SHA-256 values:

- PhaseA.ndjson: `1e53f58ef87e53b5875cb68c307d5b3cc6df718fe60ad2fb78937ed44c9e17aa`
- InitSelected.ndjson: `4adea22562648a5541e7517e9f5257cddf9417720c767511f9aa382171d0447e`
- Excluded.ndjson: `68d7246f56d3bafa27878caa82b3b5a30b994f53c4eb5d92754a42b237e17a0a`

`Excluded.lean` is a real Lean theorem that a kernel execution report can consider a candidate:
delta reveals a literal under an application and equality can finish by identity. Materialization
rejects the literal node needed for that import value. Execution counters are not used as a
substitute for node representability checks.

## Boundaries and selection

`Boundary::from_export` freezes the typed kernel interfaces alongside the importer's addressed
metadata. `Batch::admit` validates previously used constant-fact interfaces before another
admission. Every materialized slot must still match its frozen interface, and emitted type,
value and info hashes are recomputed against the importer's commitments. Simple addresses are
also recomputed; block-member addresses remain conditional boundary commitments, with provenance
belonging to linking/inductive proofs. Frozen equality includes kind, universe order, type,
value and kernel metadata, conservatively rejecting even changes that do not affect type facts.

`emit_selected` checks exactly the named exports in source order. All other declarations are
explicitly unselected conditional imports. A requested export that fails recording, has excluded
nodes, has an unencodable dependency or has no address is an error; it never silently becomes
an import. Inductive, constructor, recursor and quotient admission are outside the base calculus.
Version 1 can import the first three kinds, but cannot import quotient members. Only definitions
provide imported values, opened only when a recorded delta row requires one. Other imported
bodies need not enter the local expression store. All slot types and every referenced rule field
are materialized; bound imported values are materialized too. Thus a selected declaration cannot
hide a literal or projection in an unfolded import body.

Scoped arena handles become local wire ids with one provider, tag zero, and contiguous sequence
numbers. Children in the same store precede their parents. Parameter positions are resolved per
field using the same source/target context function as recorder scope validation. Parameter-free
closed expressions and levels are shared across contexts; free variables retain their typed
handle identity. Snoc cells are interned by wire children, so constant nodes and rule fields
refer to exactly the same array ids. Attributes and axiom unions are computed while constructing
the stores. Axioms include the type's axioms and their own address; other admissions union type
and value axioms. All axiom sets are opened and canonicalized. Slot-root digest rows are added;
A4's per-node hash AIR layout remains open. Arena-retention stamps are checked again at
materialization, including when no subsequent admission occurs.

## Historical v1 full Init coverage scan

The following v1 scan, review and partial-repair sections record historical status.
The current outcome is in “Final Init coverage result” below.

```sh
cargo build --release -p vlean-trace --bin vlean-certify --example certificate-inspect
scripts/scan-init-certificates.py /root/vlean-ext/exports/init.ndjson target/init-certificates-v1 \
  --prims 0,0,0,0,0,0,0,0 --summary /tmp/init-certificate-scan.json
# With the four recorded part directories already present, reproduce only merge and readback:
scripts/scan-init-certificates.py /root/vlean-ext/exports/init.ndjson target/init-certificates-v1 \
  --merge-only --prims 0,0,0,0,0,0,0,0 --summary /tmp/init-certificate-scan.json
```

The input is the previously checked Init export (59,979 declarations), SHA-256
`93b61a432ed4241b1d2184de65354e0b98333bf4403a8d63922da18e10b430ba`.
Unlike selected multi-export batches, this coverage mode deliberately emits one **independent
conditional certificate per supported simple declaration**. Every other declaration is imported
for that certificate. Blocks are imported without claiming admission. Each declaration is
attempted, and the manifest records its output filename or the reason no certificate was emitted.
A dependency that cannot be represented as an eligible import causes failure to propagate.
An eligible import does not require that another scan certificate proves it; the scan is not a
closed proof of Init or an automatically linked collection. Module planning remains later work.

The recorded full scan uses a cap of 10,000 recorder rows per declaration. Hitting it is a
resource-limit result, not a claim that the declaration is outside the base calculus. The cap
bounds live recorder rows, not cumulative generation, total search work, oracle time, scope walks, materialized store size or added
digest rows. The default selected mode remains unbounded. An earlier unbounded diagnostic run
was stopped after reaching an expensive declaration; its partial outputs were discarded rather
than presented as complete coverage.

`--scan-shard INDEX/COUNT` optionally assigns declaration indices modulo COUNT (zero-based) to
independent processes. Every process still imports unselected declarations in source order.
The scan entry `index` gives the global flattened declaration position. The recorded run uses
four shards, each with the same 10,000-row cap. Tests compare shard certificates byte-for-byte
with the unpartitioned scan on Phase A. Concatenate completed manifests, sort by `index`, prefix
each filename by its shard directory, and assert every input index appears once before inspecting
the combined output. This partitioning does not change any certificate's assumptions or content.

The directory must be new. Completed output files are flushed before being recorded in the
manifest; failures abort the scan and leave a partial directory without a completed manifest.
Selected output is prepared in a new sibling temporary file, then renamed over the destination;
failed emission preserves any existing destination. The scan may roll back kernel scratch after
serializing each independent certificate. Selected multi-declaration batches retain arenas until
materialization. No recorder snapshots are cloned for selection or rollback.

The transport/schema inspection tool reads the manifest's completed binary/JSON files, checks
codecs and row/import shapes, and totals output sizes. It does not validate derivations,
axiom-set provenance, imported assumptions, statement soundness or rank sufficiency. The six
original materialization integration tests independently check ranked premise identities, store
attributes, constant-array identity, JSON/bincode round trips, determinism, frozen interfaces,
negative hidden-literal handling and CLI destination preservation. Additional tests check
arena rollback rejection, shard equivalence and failure/retry after the diagnostic row cap. These tests do not replace A3.


## Historical v1 completed Init result

All four partitions completed and cover indices 0 through 59,978 exactly once. The combined
manifest is `target/init-certificates-v1/manifest.json`, SHA-256
`5de2556762352f3668cbadcd43ef84a1ff936c0e2b62a91702904fd116b39d0e`.
The reproducible transport/schema inspection summary is checked in as
[init-certificate-scan.json](init-certificate-scan.json). Every emitted file was read back and
its rule/import field shapes checked. Results:

- 16,866 independent conditional certificates, 6,188,206,117 encoded bytes.
- 10,870,371 expression rows, 29,351,348 rule rows, 207,915 import openings across those files.
- 1,298 attempts hit the 10,000-recorded-row cap; these are resource-limited, not declared invalid.
- 2,037 block members have no base-calculus admission; 4 quotient declarations are also excluded.
- Other excluded paths include projection/literal typing (21,722), iota/quotient reduction (1,194),
  excluded local literal/projection nodes (215), quotient import interfaces (8), and LInst outside
  the base calculus (1).
- Completeness failures requiring investigation include level reconstruction (8,485), disagreement
  between recorded and kernel-inferred types (4,057), and structural instantiation outside the
  base calculus or out-of-range variables (4,092). These last error classes are not proof that a
  declaration requires a missing calculus rule. The manifest keeps the names for differential
  follow-up in the open A2 coverage item, before or alongside A3. Examples include `eq_of_heq` (level failure),
  `Subtype.val` (recorded type disagreement) and `Inhabited.default` (instantiation exclusion).

This completes materialization, fixture emission and a bounded full-export attempt. The original
Init inductive-free coverage target remains open in A2. No file
was emitted for the 43,113 failing/excluded/resource-limited declarations. The remaining coverage
work is explicit in ROADMAP; a closed or linked Init proof is not claimed. The checked-in positive
fixtures and the emitted cohort still need the independent A3 checker.

Validation at completion: 75 default tests and 77 tests with recorder metrics, formatting and
scoped Clippy. The positive fixture interpreter checks ranked premise identities on translated
wire ids; it does not validate every structural relation or derivation.


## Historical Opus review correction and open regressions

Review rejected closure of the original Init-coverage checkbox: `OrElse.recOn` and
`HAnd.noConfusionType` are base-calculus wrappers around imported recursors, yet the recorder's
inferred type disagrees with the kernel's. `Std.Rci.size.eq_1` and `compareLex.eq_1` fail level
reconstruction. These are not demonstrated extension requirements. An incorrect intermediate
type can indicate invalid witness rows even where a final result happens to agree; triage the
recorder/rule interaction before or alongside A3 rather than classifying this as coverage only.
The materializer itself had no soundness finding in this review.

`tests/lean/InitRecorderFailures.ndjson` exports those four declarations and their dependencies.
A default test checks ordinary port acceptance. Four explicitly ignored **success** tests fail
on the current recorder and are the open A2 acceptance criteria (not expected-error tests):

```sh
cargo test -p vlean-trace --test recorder_regressions -- --ignored
```

The command is expected to fail until A2 fixes the recorder. The target set of inductive-free
Init declarations still needs an independent classification; recorder error messages do not
provide it. No correction of the underlying recorder bugs is claimed in this follow-up.

The scan's row cap has a separate unit regression showing that a failed admission can retry
without stale witness state. The coverage scan itself does not retry capped declarations.
Its imported assumptions can refer to failed or unchecked declarations, and the manifest does
not yet annotate that status per import; linking must track provenance before closing a context.
Block-member addresses likewise remain conditional commitments, not content-derived addresses.

The follow-up adds corrupted block-member info hash tests and selected multi-export imported
value binding coverage. Root digest selection now builds a reverse lookup for the requested roots;
admission checks index new rows once and recheck distinct referenced slots, preserving mutation
detection while avoiding a full historical-row scan on every admission. Rechecking referenced
interfaces can still grow with the number of admissions. The unused Boundary::validate API was
removed; slot/materialization freezing remains enforced and tested.

Follow-up validation: 78 default tests and 80 tests with metrics pass, with the four open A2
success regressions explicitly ignored in each normal run. Running them explicitly reproduces
all four reported failures. Formatting and scoped Clippy pass. The checked-in scan script's
`--merge-only` path reproduces the recorded manifest SHA and inspection summary exactly.


## Historical partial sort self-check repair (2026-11-17)

The recorder's three inference/reduction hooks now return the port's result. Their
self-check uses catalogue `LvlLeq` in both directions for sort results, retaining the
port equality check for other results. This corrects a false rejection of literal nested
`imax` levels without accepting unequal levels or changing any trusted rule.
The construction remains deliberately naive: extra level-order witnesses are emitted
for nonidentical sort results; no level normalizer or rule is added.

`or_else_rec_on` and `h_and_no_confusion_type` now pass and are enabled without changing
their assertions. `inference_returns_port_type_but_records_literal_pi_universes` checks
pi-rule level fields, literal constructors and ranked premises, plus the exact port return
handle. `result_check_rejects_unequal_sorts_and_discards_partial_level_facts` checks that
unequal sorts fail in both orientations and failed comparisons discard partial providers.
The remaining two ignored success tests still reproduce `level inequality is false`.

An experimental equality-order reconstruction was removed because it failed existing
rule tests; it is not part of the delivered implementation. In that experiment
`compareLex.eq_1` emitted, but `Std.Rci.size.eq_1` reached substitution through a projection
node. That observation is not a demonstrated extension requirement: it remains necessary
to determine whether a kernel-aligned reconstruction avoids opening that term. No class
is labelled “needs transitivity” on this evidence.

This is a partial repair, not completion of the Init coverage item. The target set size
remains unmeasured; no v2 scan, manifest hash or after-scan counts exist. The original
23,327 kernel candidates and 16,860 candidate certificates (16,866 certificates overall)
are baseline numbers, not results after this repair. The six emitted certificates outside
the candidate cohort have not been audited here. Row-budget reconsideration and the
independent target/classification work remain open; existing boundary/node/import tests
have passed but have not been audited as sufficient for every clause of that item.

Disk inspection found 40 GB available. No full scan was started, and neither the previous
scan nor external exports were changed.

Rejoining the existing fragment report and v1 manifest by name reproduces this baseline:

| Candidate outcome in v1 | Count | Example |
|---|---:|---|
| Emitted | 16,860 | `NonemptyType` |
| Recorded/kernel type disagreement | 2,813 | `instHPow` |
| Level reconstruction error | 1,868 | `Classical.choose_spec` |
| Structural instantiation error | 797 | `Nat.le.intro` |
| 10,000 recorded-row limit | 713 | `Classical.em` |
| Hidden literal/projection node | 215 | `Int.subNatNat` |
| Iota/quotient reconstruction error | 52 | `noConfusion_of_Nat` |
| Unrepresentable quotient import | 8 | `Quot.sound` |
| Universe instantiation error | 1 | `_private.Init.Data.Int.Linear.0.Int.Internal.Linear.orOver_of_exists` |

These are recorder outcomes, **not independent target classifications**. The join also
confirms that all six emitted certificates outside the candidate cohort have kernel
projection observations (2 to 6 each). No explanation of their derivations is established
by that join alone.

### Recursive result comparison review repair

The result self-check now canonicalizes universe occurrences throughout both
expression DAGs by catalogue level equivalence before asking the port to compare
them. This includes sorts below binders and constant universe arguments. All
comparison transactions roll back on both success and failure; a false level
comparison therefore reports the hook's disagreement message and leaves no rows.
`nested_sort_under_binder` exercises the reported accepted term;
`result_check_compares_constant_arguments_and_always_rolls_back` checks constant
arguments, a negative sort comparison, and exact recorder-state restoration.

### Kernel decision order repair

Equality now reconstructs cheap beta/zeta on both sides, then proof irrelevance,
then delta steps selected by definitional hints, including an equal-head
congruence attempt before unfolding regular definitions. Each delta step lifts
through the application spine without fully normalizing the head first. Constant
and application congruence and eta follow delta. Failed premise errors propagate
from the selected branch rather than being replaced by a proof-irrelevance level
error. Stuck recursor applications no longer count as executed iota reductions.

`compare_lex_eq_1` now passes and is enabled. Two existing emission fixtures were
updated: the application-congruence fixture now has a function type (the old
fixture deliberately applied a non-function); proposition-valued functions now
expect proof irrelevance, as the kernel does before eta. Premise/rank validation
continues to run on those rows.

### Admission-only reconstruction

The old Phase A witness has 327 rows; at least 177 (54.1%) are outside the
explicit ranked admission-premise graph. On the first 300 emitted Init witnesses
in export order, 222,434 of 315,148 rows (70.6%) are outside that graph. This is a
conservative lower bound: rank collisions are followed to every provider.
Unranked structural facts have implicit uses and must not be removed merely
because they have no ranked-premise edge. The initial estimate followed ranks alone. The final `certificate-inspect`
measurement matches premise identities as well: 223,787 of the same 315,148
rows (71.0%) are unreachable because rank alone can match an unrelated provider. It records
`explicit_premise_unreachable_rows`, and separates unranked structural rows from
unused ranked rows; the refined counts are given below.

Admission now runs the pure kernel check with hooks detached, then reconstructs
only the admission derivation. Thus intermediate hook reconstruction failures no
longer reject declarations whose admission derivation succeeds. Standalone hook
APIs still self-check their results. Reconstruction uses a separate oracle with
its own caches and counters; pure kernel acceptance and fragment observations
cannot be changed by that oracle. This deliberately naive arrangement retains
all structural rows generated by admission recursion.

The remaining ignored Rci regression is a representability requirement:
`Std.Rci.size.eq_1` reaches `inst cannot carry Proj(61, 0, 4)` at expression 351,
cutoff zero, after the kernel-ordered equality repair. Its success assertion is
unchanged; the ignore annotation now records this classification.

### Independent target set and cohort iteration

`certificate::target_evidence` runs a fresh pure checker before recording. The
set consists of simple declarations that (a) are accepted without excluded
kernel observations, (b) have only base nodes in their own type/value, (c) have
only base nodes in every body delta-unfolded by the pure checker, and (d) have
eligible import interfaces transitively (base types, existing constants, no
quotient interfaces). Pure `Stats::unfolded_constants` supplies clause (c).
The scan stores the predicate, failed clause, unfolded names, classification,
reason and row budget separately from diagnostic error strings.

The first up-to-250 entries of each distinct old error cohort (1,978 total)
were scanned with `--scan-indices target/cohort-sample-indices.json`. There were
396 targets: 351 emitted, 45 resource limits, zero recorder defects. Among
non-target simple declarations, 1,131 failed clause (a), 49 clause (c), and 152
clause (d); the other 250 entries were inductive admissions. This sample used
169,389,840 bytes. Phase A now uses 176 rule rows rather than 327.

The row budget bounds live recorder rule events, including unranked structural
rows and speculative rows until rollback; it is not a wire-store byte bound or
an execution-time bound. The diagnostic v7 rescan used the explicit 10,000-event
budget to compare with v1; the larger-budget review repair below supersedes its caps. No cap failure is classified as a calculus extension.
Before the full scan, 42,524,233,728 bytes were free. The observed sample mean
(~480 KB per emitted certificate), even extrapolated to all 59,979 entries,
is below 29 GB, leaving over 5 GB free. The historical baseline v1 is retained;
superseded diagnostic and sample outputs were removed after the v8 audit.

### Final audit additions

`lazy_equal_heads_preserve_arguments_and_oracle_counters` checks the application
fields, optional premise omission and ranks, and zero kernel delta observations
for the lazy equal-head case. Equal-head universe arguments precede term
arguments, and term arguments are visited outside-in as in the port.
`target_evidence_checks_unfolded_bodies_independently_of_emission` proves that a
pure-kernel candidate with a hidden literal in `wrappedNat` is excluded by clause
(c), independently of its emission failure. The certificate audit now also
checks exact ranked premise identities against imported/admitted providers; it
still does not claim A3 derivation validation. Extension evidence names the
failing declaration, unfolded body or import interface.

### Iterator cohort and final reconstruction

The first complete diagnostic rescan found eleven target failures, all the
`Std.Iter.map`/`filterMap`/`filter` wrappers. A focused rerun showed the pure port
unfolded only `outParam`, whereas reconstruction unfolded `Pure.pure`, iterator
map and postcondition definitions, reaching projections. The extra search came
from literal universe trees in reconstructed types: expressions identical in
the port no longer had identical recorder handles. Catalogue sort/constant/app
congruence now aligns these literal universe differences before entering kernel
search. This is representation alignment, with real level-order premises, not
an oracle equality accepted without a derivation. All eleven emitted in
the focused iterator cohort (its temporary output was removed after the v8 audit). Full reduction also now runs cheap reduction on the
whole application before a single head-delta step, matching `whnf`.

Diagnostic v2/v4 outputs, the partial v3 attempt and smaller sample outputs
were removed after the complete v8 merge and audit. Those results are historical; the retained scans are now v1 and v9.

### Boundary and failure-propagation audit

| A2 clause | Evidence |
|---|---|
| Frozen interfaces, including conflicts at later admissions | `independent_batches_share_interfaces_and_reject_changed_definition_bodies`; `imports_freeze_and_requested_exports_never_fall_back`; `corrupt_block_member_info_is_rejected_against_frozen_hashes`; `Batch::admit` and `Materializer::slot` compare against the frozen addressed interface. Independently built batches use the same addressed export manifest. |
| Reachable expression kinds, including imported unfolded bodies | `hidden_literal_is_rejected_during_materialization`; `target_evidence_checks_unfolded_bodies_independently_of_emission`; every materialized expression is translated by the exhaustive eight-form match. |
| Exact admission providers or eligible explicit imports | `init_batch_has_explicit_block_member_imports`; `phase_a_materializes_with_exact_premises_and_roundtrips`; `admission_dependencies_use_provider_ranks_and_keep_theorems_and_opaque_values_opaque`; full-scan `certificate-inspect` audit resolves ranked facts against imports/admissions. |
| Failure propagation and output preservation | `cli_writes_binary_and_preserves_output_on_failed_selection`; `row_limit_failure_can_retry_without_stale_admission_or_witness`; shard script rejects any nonzero child before merging/auditing the manifest. |
| Budget and batch/shard consistency | `scan_shards_preserve_certificates_and_row_limits_are_explicit_failures` checks exact certificate equality across shards, target evidence and explicit resource classification. |
| Reconstruction rule identities and ranks | `lazy_equal_heads_preserve_arguments_and_oracle_counters`; `full_reduction_lifts_one_delta_through_the_complete_application`; existing exact-field/premise tests in `emission.rs` and `certificate.rs`. |

Validation commands run for this repair:

```
cargo test --workspace
cargo test --workspace --features vlean-trace/recorder-metrics
cargo test -p vlean-trace --test recorder_regressions
cargo fmt --check
cargo clippy -p vlean-trace --all-targets -- -D warnings -A clippy::needless_range_loop -A clippy::wrong_self_convention
cargo clippy -p vlean-trace --all-targets --features recorder-metrics -- -D warnings -A clippy::needless_range_loop -A clippy::wrong_self_convention
```

The explicit ignored Rci run still fails at the evidenced projection substitution;
its unchanged success assertion is retained for future extension work. No trusted
catalogue or certificate format was changed. No pinned dependency was upgraded.
The audit checks transport, field shapes and ranked premise identities/providers/ranks; it
has not validated every rule semantically or verified an AIR proof. Those remain
A3/A4 responsibilities.

### Final Init coverage result

The recorded result is `target/init-certificates-v9`, produced by a single uniform
full scan at commit `682d3feeda480854af8d07954c2b6d66eb6dbef7`. All 59,979 declarations
were attempted with the same explicit 1,048,576-live-row budget; no prior attempt
was retained or selectively rerun. The merged manifest uses the current
`outside_target_by_predicate` label directly and has SHA-256
`5af8ed36b563d6771a8015f6e6dff9caac2fa868c49954879c4374c38030bb74`. The checked-in summary is
`docs/reports/init-certificates-v9.json`.

There are 22,758 certificates (7,468,327,446 bytes), versus 16,866 in v1.
All 22,688 targets among 23,327 kernel candidates emit. Classifications are
22,758 `certificate_emitted`, 37,221 `outside_target_by_predicate`, zero
`resource_limit`, and zero `recorder_defect`. No target requires DefEq transitivity.
Every certificate passed transport, field-shape and exact ranked-premise
identity/provider/rank auditing; this is not semantic derivation replay.

The entry-by-entry comparison with v8 checked all 59,979 index/name pairs,
emission outcomes, independent target evidence and classifications (normalizing
v8's old `extension_requirement` label). The emitted declaration set is identical,
and direct file-byte comparisons found all 22,758 certificates byte-identical.
The comparison record is `target/init-certificates-v9/v8-comparison.json`.
All diagnostic strings also match. These are diagnostics, not classifications of causes.

The budget includes structural and speculative recorder rows until rollback;
it bounds neither wire-store bytes nor runtime. No entry reached the budget.
Emitted rule rows have nearest-rank median 631, p90 3,166, p99 14,448 and
maximum 261,853 (`Lean.Grind.Config.mk.injEq`). This distribution measures final
rows, while the budget bounds live recorder rows.

Before the scan, `df -h /` showed 29 GB free. Large outputs stayed under `target/`.
After merging, auditing and comparing v9, v7 and v8 and their log files were
removed. The retained full scans are v1 (historical baseline) and v9. Nothing
under `/root/vlean-ext` was changed.

The other 639 candidates fail target clause (c) (386) or (d) (253). Examples:
`Classical.choose_spec` unfolds projection-bearing `Subtype.val`;
`Std.Rci.size.eq_1` unfolds projection-bearing `Std.Rxi.HasSize.size`;
`Int.subNatNat` requires the non-base import interface `Int.negOfNat.match_1`.
The predicate is deliberately conservative: 28 of these excluded candidates
nevertheless emit alternate base derivations. The failed-clause evidence names
the extension needed to follow the kernel path; the emission classification
separately records successful alternate derivations. The same distinction
explains certificates outside the kernel candidate cohort.

| Historical candidate cohort | Count | Now emitted | Outside target by predicate | Resource limit |
|---|---:|---:|---:|---:|
| Emitted | 16,860 | 16,860 | 0 | 0 |
| Result comparison | 2,813 | 2,789 | 24 | 0 |
| Masked equality search | 1,868 | 1,583 | 285 | 0 |
| Substitution | 797 | 752 | 45 | 0 |
| Row cap | 713 | 658 | 55 | 0 |
| Hidden nodes | 215 | 43 | 172 | 0 |
| Iota/quotient | 52 | 30 | 22 | 0 |
| Quotient import | 8 | 0 | 8 | 0 |
| Level substitution | 1 | 1 | 0 | 0 |

Every historical candidate success remains a success. `Nat.le.intro` and the
single level-substitution example emit. The full historical row-cap cohort has
been fully accounted for after the larger-budget rerun. Candidate emissions total 22,716, of
which 22,688 are in the target.

The six historical successes with kernel projection observations all still emit:
`Std.PreorderPackage.ofLE`, `String.Slice.Pattern.BackwardSliceSearcher.endsWith`,
`_private.Init.Data.String.Basic.0.String.Pos.Raw.substrEq.loop._unary`,
`Std.Packages.LinearOrderOfLEArgs.casesOn`, `String.Slice.instInhabitedRevByteIterator`,
and `Std.Packages.LinearOrderOfLEArgs.recOn`. Their historical witnesses total
24,827 rows, have only base expression forms, and pass transport, field-shape and exact ranked-premise identity/provider/rank
auditing. Admission reconstruction avoids the projections observed during kernel
search: these are legitimate alternate conditional base derivations, not permission
to put projection nodes or projection rules into the witness. The final scan
emits 42 certificates outside the candidate cohort.

The exact Phase A explicit-premise graph has 183 of 327 rows outside it (56.0%),
including six ranked rows and 177 implicitly used structural rows. Admission-only
reconstruction reduces it to 176 rows, with 98 unranked structural rows and zero
unreachable ranked rows. On the first 300 v7 Init successes, the witness has
150,018 rows versus 315,148 in the historical sample; all 114,682 rows outside
the explicit-premise graph are unranked structural facts. Those facts are
required by implicit structural premises and are retained deliberately.

Reproduce the full uniform scan, merge, audit and baseline cohort summary in a new output directory with:

```
python3 scripts/scan-init-certificates.py /root/vlean-ext/exports/init.ndjson target/init-certificates-v9 --max-rows 1048576 --baseline-manifest target/init-certificates-v1/manifest.json --prims 0,0,0,0,0,0,0,0 --summary docs/reports/init-certificates-v9.json
```

Use `--merge-only` to repeat the merge and audit on completed shards. The
script preserves diagnostic strings in the on-disk manifest/audit and summarizes
coverage by structured classes and independent target predicates.

Across the complete final scan, 23,507,421 of 34,808,564 rule rows are unranked
structural facts. There are 75 additional ranked rows outside the explicit
admission-premise graph (0.00022% of rule rows), retained as a measured naive
reconstruction cost. The audit records both counts explicitly; unranked
structural facts have implicit uses and are retained deliberately.

The eta review regression uses functions returning `Type`, in both orientations
and with either subject setting the greater freshness bound. It checks eta's
`a`, `f`, `d`, fresh `z` level and swapped `defeq-symm` conclusion, while the
existing proposition-valued fixture retains its proof-irrelevance assertions.
Resource classification reads explicit recorder state that survives rollback;
a regression proves diagnostic text containing "row limit exceeded" alone
remains a recorder defect. Retrying with a new budget resets the flag.

After the successful transport, field-shape and ranked-premise identity/provider/rank
audit, removed diagnostic directories
`target/init-certificates-v2`, `-v3`, `-v4`, their `*-run.log` files, and the
smaller `init-cohort-sample-v2`, `iter-cohort-v4` through `-v7`,
`six-projection-certificates`, `reachability-before`, `reachability-after`
directories and their associated sample logs/index files. That historical cleanup kept v1, v7 and v8; after the v9 comparison only v1 and v9 remain. Nothing under `/root/vlean-ext` was modified.

### Audit corrections and verification

Closed against the operational target set of decision 44, a draft choice awaiting the owner's
confirmation. This target excludes 639 kernel candidates whose kernel path needs projection or
literal nodes that certificate v1 cannot carry (386 by unfolded body, 253 by import interface); 28
nevertheless emit. Three of the four named regressions are enabled; `Std.Rci.size.eq_1` remains an
ignored success test, reclassified as such an extension requirement and not fixed. The measurements
show full coverage of that predicate, not of every base-derivable declaration.

The 37,221 non-emitting entries are outside the target by predicate. Their failed
clause supplies the reason; `error` strings are diagnostics of attempted reconstruction,
not an independent classification of causes. V8's historical `extension_requirement`
label is normalized in the summary only. Both 42 non-candidates and 28 excluded
candidates emit, demonstrating why predicate exclusion does not establish failure.

The inspector checks transport, field shapes and exact ranked-premise identities,
providers and ranks. It does not replay structural relations, recompute store
attributes or hashes, or check freshness. The supplied audit mutation changing
`d` from 1 to 0 on an `exists_true_left` defeq-eta row is accepted by this limited
inspection; A3 must reject it. The roadmap includes that mutation explicitly.

The 75 unused ranked rows measure reachability, not repeated conclusions.
The auditor's separate 80-certificate sample found 82.7% repeated ranked conclusions;
`IsLongestMatchAt.sliceTo` has 42,811 ranked rows and 1,179 distinct conclusions.
These redundancy figures are supplied audit measurements, not remeasured here.
Judgment memoization and failure caching remain phase D work, as do unbounded
attempt/rollback search and the per-slot scan over all rule rows.

The fixture commands above were rerun with output paths under `/tmp/vlean-a2-audit`:
Phase A emitted 62 expressions / 176 rule rows; selected Init emitted 678 / 1,491.
A readback of the first 300 historical v1 certificates with `certificate-inspect`
reproduced 315,148 rule rows and 223,787 rows outside the exact premise graph.
The old 222,434-row estimate follows ranks alone; the exact graph additionally
identifies 1,353 unreachable ranked rows.

After operational-error propagation, two indexed samples cover 482 distinct Init
declarations spread over the manifest, including 70 of the 1,239 larger-budget
rerun entries. `vlean-certify --all-supported --scan-indices` used an explicit
1,048,576-row limit. All 304 emitted certificates are byte-identical to v8;
all success/failure outcomes match. Nine failed attempts have different diagnostic
strings (including changed arena handles and an earlier representability failure);
no certificate differs. This is a sample comparison, not a new full Init scan.

At that historical stage, the merge-only command regenerated the v8 summary and re-inspected every existing
v8 file. The manifest is byte-unchanged with SHA-256
`f726abb18bb97684eb82f3007c94ff9211d11d4436410205d46a8fc220eab84e`;
all existing numerical measurements remain unchanged. The summary adds nine grouped
non-target failure diagnostic-text categories and failed-clause reasons, separately
from classifications. Historical manifest labels remain intact.

Current repair verification runs `cargo test --workspace`, the same command with
`--features vlean-trace/recorder-metrics`, `cargo fmt --check`, and
`cargo clippy -p vlean-trace --all-targets -- -D warnings -A clippy::needless_range_loop -A clippy::wrong_self_convention`.
The operational-error tests exercise actual level-offset overflow and undeclared
scope errors inside alternatives, explicit cap-hit resource classification after
rollback, ordinary search fallback, and cap/scope propagation through canonical
level comparison. The interface-conflict test requires admission to succeed and
materialization to reject with `frozen dependency missing/changed for 3`.
Regression witnesses retain their export assertion and additionally check exact
ranked-premise identities/providers/ranks and all eight base expression forms.
The subsequent v9 review repair performs the full Init reconstruction scan described
above. Independent semantic replay and redundancy remeasurement remain outside
this repair; no trusted file or certificate format changed.

### Representability fallback repair

Unsupported representability steps now allow the next reconstruction alternative
(or canonical-level representative); returned directly, they keep their diagnostic.
Resource caps, overflow, scope and invariant failures still end the declaration.
The detailed error audit is in `crates/vlean-trace/PORT.md`. The new single-selection
`VectorAttach.ndjson` fixture exports `Vector.attach_mk`: its success test fails
with the old operational classification at `Proj(191, 0, 5)` and passes after the
repair. A rollback unit test checks an unsupported branch followed by a successful
rule. The full v9 comparison also restores `List.attach_toArray`,
`Vector.toList_attach` and `Vector.unattach_attach`, all byte-identical to v8.
`rci_size_eq_1` remains an ignored success test.

## Match-helper closure proofs, Lean 4.36.0

| Requested theorem | First failing dependency | Accepted Lean step | Recorded derivation |
|---|---|---|---|
| `Nat.add_comm` | `_private.Init.Data.Nat.Basic.0.Nat.add_comm.match_1_1` | `is_def_eq_offset` accepts the natural literal zero and `Nat.zero`. | `red-nat-zero` followed by `defeq-red`. |
| `Array.extract_append` | `Nat.mul.match_1` | The same comparison of literal zero with `Nat.zero`. | The same two rules. |
| `Sum.getLeft_inl` | `Sum.getLeft.match_1` | In the impossible right branch, the majors of `Nat.rec` are `Bool.ctorIdx Bool.true` and `Bool.ctorIdx Bool.false`. They reduce to literals 1 and 0. Lean exposes these as `Nat.succ` of literal 0 and `Nat.zero` to select the recursor equations. | `red-nat-succ` and `red-nat-zero` supply the major-premise reductions to `red-iota`. |

Both Nat helpers apply `Nat.casesOn x_1` to the base case `h_1 x`, whose type is `motive x 0`. The recursor expects `motive x Nat.zero`.

The original catalogue had no literal-to-constructor rule. Both new rules pin the constructor's
address. The successor witness uses the existing digit-addition relation to check the predecessor.
The Array closure also uses `Nat.ble` in `isValidChar_UInt32` to compare character bounds with
2³². Its certificate checks the ordered difference using the same relation. Reusing addend
reduction ranks lets the recorder derive the value of `Nat.pow 2 32` by unfolding and addition.

Run each theorem separately with the pinned exporter in the Lean environment.

```sh
cargo build --release -p vlean-circuit --example prove_closure
for name in Nat.add_comm Sum.getLeft_inl Nat.mul.match_1 Array.extract_append; do
    lean4export Init -- "$name" > "target/$name.ndjson"
    target/release/examples/prove_closure "target/$name.ndjson" "$name" "target/$name.proof" || exit 1
done
```

The prover admits every declaration in the export, requires an empty import list, and publishes
one theorem core. It replays the certificate and verifies the STARK and its public commitments,
including the singleton export root computed independently from the Lean input. The primitive
public value is eight zero limbs. The circuit pins the addresses used by the natural-number rules.

`Nat.add_comm`, `Sum.getLeft_inl`, and the intermediate `Nat.mul.match_1` verified with zero
imports from exports containing 52, 54, and 11 declarations respectively. The 1,834-declaration
`Array.extract_append` export next reached `Quot` and failed quotient admission.
One dependency path is `Array.extract_append → Classical.byContradiction →
Classical.propDecidable → Classical.propDecidable._proof_1 → Classical.em → funext → Quot`.
Quotient admission and reduction are deferred for separate verifier review. The Array
theorem's zero-import proof remains outstanding.
