# Port log: Lean v4.36.0 kernel to Rust

Source: `third_party/lean4-kernel/kernel` (Lean `611c117`, tag `v4.36.0`). The port follows the C++
function by function; each Rust function names its C++ original in a comment. Deviations are
listed here.

| C++ file | Rust module | Status |
|---|---|---|
| `level.cpp` | `level.rs` | ported |
| `expr.cpp`, `instantiate.cpp`, `abstract.cpp`, `replace_fn.cpp`, `for_each_fn.cpp` | `expr.rs` | ported (parts the kernel uses) |
| `local_ctx.cpp` | `expr.rs` (free variables), `tc.rs` (`mk_pi`, `mk_lambda`) | ported |
| `environment.cpp`, `declaration.cpp` | `env.rs`, `tc.rs` (`check_simple`) | ported (no unsafe or mutual unsafe definitions; the export has none) |
| `type_checker.cpp`, `inductive.h` (reduction parts) | `tc.rs` | ported |
| `quot.h` (`quot_reduce_rec`), `quot.cpp` (`add_quot`, `check_eq_type`) | `tc.rs`, `env.rs` | ported; see the quotient deviation below |
| `inductive.cpp`: `check_uniform_ind_occs`, `add_inductive_fn` | `inductive.rs` | ported; generated inductive, constructor, and recursor values are compared with the export |
| `inductive.cpp`: `elim_nested_inductive_fn` and restoring nested recursors | `inductive/nested.rs` | ported for native checking |

The nested port copies each specialized container's full mutual block and checks the
result in a temporary environment. It compares the restored public constructor and
recursor values with the export, then type-checks the container applications and
restored terms in the public environment. A full pinned `Init` run checked 57,942
declarations and 605 inductive blocks with no failures and opaque theorems.

## Results

- `Init` (v4.36.0): 57,942 declarations and 604 inductive blocks checked, 0 failures, with
  theorems opaque; 1 nested block unchecked. 74 s on one thread, 0.74 GB peak.
- `Lean` (with `Std` and `Init`, before inductive admission was ported): 164,648 declarations, 0
  failures with theorems opaque.

## Deviations

- Objects are hash-consed into arenas and identified by `u32`; structural equality (`operator==`)
  is identifier equality.
- Universe parameters are kept as name indices from the export. `normalize` sorts parameters by
  name index instead of by `name` order; the results of `is_equivalent` and `is_geq` do not depend
  on which total order is used.
- Metavariables do not exist (the export has none).
- The export lists the four quotient constants as separate records; `add_quot` builds them in one
  step. Each record must have the name, universe parameter names (`u`, and `v` for `Quot.lift`)
  and exactly the type that `add_quot` builds, after `check_eq_type`; `Quot` also requires the
  other three names to be free. Each is then type-checked as an axiom is, so the records must come
  in dependency order (`Quot`, `Quot.mk`, `Quot.lift`, `Quot.ind`, after `Eq`), which is the
  order Lean exports them in. Quotient reduction is enabled only while all four names hold
  quotient constants of their kinds, and a failed quotient record is not added.
- `mdata` nodes are erased at load. The loader records which constants have `mdata` in their
  exported type; the fixed-type comparisons for `Eq`, `Eq.refl` and the quotient constants reject
  those, as the kernel's expression equality would.
- The type checker's caches live for one declaration, as in C++, and every term built while checking
  a declaration is discarded afterwards (`Store::rollback`).
- `Options::unfold_theorems = false` makes theorems opaque (vlean's decision 6); the official kernel
  unfolds them. With it, a declaration that fails is retried with theorems unfoldable and, if it
  then passes, recorded as needing theorem unfolding.
- The elimination universe of a recursor is named after the exported recursor's first universe
  parameter instead of being generated fresh (`init_elim_level`), so that generated and exported
  recursors can be compared by identifier.
- Test-only lenient switches (`src/lenient/`, `DESIGN.md` section 11.14). `lenient::Check` names
  each acceptance check of inductive admission (`check_inductive_types`, `check_constructors`,
  `check_positivity`, `check_uniform_ind_occs`, `elim_only_at_universe_zero`, `init_K_target`,
  the port's `check_recursors` and comparison with the export, fresh names, closed nested
  parameters) and some recorder refusals (`Forge*`). A switch makes the port, or the recorder,
  carry on as if the check had passed, so that tests can build certificates for declarations the
  kernel rejects. When a switch is on, an invalid application of a block member is read as the
  member at its head (`get_I_indices`, `is_rec_argument`), the exported members replace the
  generated ones in the environment, and a nested block's scratch nodes are kept while the
  generated members are captured. The switches are set only by `lenient::with`, which exists only
  with the cargo feature `lenient-admission`; only the dev-dependencies of `vlean-refcheck` and
  `vlean-circuit` enable it, and no binary, example, or library entry point calls it
  (`tests/lenient_unreachable.rs`). Outside a lenient scope every query answers "check", and
  `get_I_indices` reports an invalid application as an error instead of panicking, which the
  validated callers never reach. The release binaries do not contain the feature; the pinned `Std`
  scan they emit is byte-identical to the one before the switches.

## Catalogue recording (A2, first emission item)

`TypeChecker::new_recording` opts into declaration-local rule events in `emission/`. The default
constructor retains the original port and its caches. In recording mode the port's inference,
equality, and reduction run first. Inference and reduction additionally check that the
reconstructed type or reduct is definitionally equal to the port's result; whnf_core forwards
its original cheap_rec/cheap_proj flags to the port. This is a naive witness reconstruction pass over the
successful operation, not an alternative acceptance oracle. Its recursive routines expand the
ported kernel's binder loops, multi-beta substitutions, cheap type beta reductions, and lazy delta
search into one catalogue rule at a time. Recorded types may use unsimplified `imax` nodes rather
than the port's normalized levels. The infer_type_core, whnf_core and whnf hooks return
the port's result to callers. Their self-check canonicalizes all universe occurrences, including sorts below binders
and constant arguments, by catalogue level ordering in both directions, then uses port equality.
Substitution rebuilds level nodes without simplification so
structural facts retain the catalogue's literal constructor shape.

- Inference/checking records the seven typing forms; infer-only mode uses the Infer forms.
- Reduction records beta, zeta, delta, application lifting, and transitive reduction chains.
- Equality records reductions with symmetry where needed, application/binder/constant/sort
  congruence, function eta (including the domain premise), and proof irrelevance. It introduces no
  general DefEq transitivity rule. The kernel's success cache is not treated as a witness.
- During checking, the reconstructed defeq-sort/defeq-const cases produce level certificates;
  the port's own direct calls to Levels remain uninstrumented. Standalone recording level
  comparisons retain the port's decision in `is_level_geq`/`is_level_equivalent`, then build
  the level-order certificates of decision 35 over the original levels, including substitution,
  zero/positive facts, offsets and parameter case splits. Standalone `Levels` remains the ordinary
  kernel API; the recording entry points live on TypeChecker.
- Instantiation, abstraction, and universe instantiation record recursive structural facts and
  array-lookup facts. The recorder owns prefix-sharing snoc arrays, while the kernel keeps its
  original vector level-list representation.

`recording()` exposes `RecordedRule` events; `take_recording()` moves them out. Their expression,
level, and constant fields are arena/name handles, not final certificate ids. Events retain the
parameter scopes needed to translate those handles. Every TypeChecker recording hook resolves
its scope from the current declaration context. Without a declaration context, it discovers the
parameters reachable from that operation and orders them by export name index, independently of
previous calls. New rows are checked against their target/source scopes. check_simple preserves
the declared order across its whole body, including unused parameters. See DESIGN section 11.3. All arena references
must be materialized before `Store::rollback`; extracting the vector alone does not preserve the
arena. The delivered certificate writer and batch/boundary materializer are described below.

Top-level recording calls, declaration checks, and helpers use witness checkpoints. Errors
(and false boolean alternatives) truncate row/array buffers and undo memo, fv-level, scope, and
constant-rank updates. Successful inner attempts retain their journal entries until the outer
attempt commits; outermost commits release the journal. Scope vectors are copied at checkpoints,
but existing witness rows, arrays and maps are not. Public low-level emission operations are
atomic on error; inner equality/level alternatives and sign tests explicitly checkpoint choices.
Only explicit rule-inapplicability errors allow fallback; cap, overflow, scope and
invariant errors propagate, including from canonical universe comparison.

The checkpoint mechanism leaves the port's arena allocations and caches live, because its caches
can still refer to scratch handles. Their existing per-declaration Store rollback is unchanged.
Internal source-scope annotations modify newly appended rows only. Memo insertions and fv-level
updates use journalled helpers; constant-rank updates use the private `set_constant_rank`. New interning
entries are removed by walking only the truncated snoc suffix, so retried branches can reuse ids
without stale index entries. There is no retained undo history after an outermost commit.
Recorder buffers and maps are private, with read-only accessors; supported writes use the
interning, scope, and journal-aware metadata methods. Successful child transactions keep their
scope, while rollback restores the previous one. The declaration-wide journal retains cloned
memo keys/scopes until declaration commit; its peak memory is part of the pre-Init measurement
item.

Typed fv-level mappings are implemented in `emission/fvars.rs`; admission ranks and a sequential
in-memory admission API are implemented in `emission/admission.rs`. Certificate store
materialization is delivered below. Unsupported projection/literal/iota/
quotient/theorem-unfolding steps return an emission error; the delivered fragment reporter
counts observed excluded kernel operations per declaration.

Structural relations and level-order facts are memoised by target scope, source scope where
applicable, and arguments. Their cache writes share the checkpoint journal so rollback cannot
retain an entry whose provider was discarded. Snoc arrays use hash indexes for interning;
free-variable bounds and level-sign/parameter searches visit shared DAG nodes once per traversal.
The depth-16 shared-expression regression requires fewer than 40 substitution rows. Init emission
measurements are recorded in the certificate-emission report; broader library
performance remains open.

## Typed free-variable mapping (A2)

The recorder stores `FreeVariable { level, ty }` for each witness kernel handle and exposes a
read-only `free_variables()` map. `open_binder` centralizes creation for check/infer lam/pi,
defeq-lam/pi and defeq-eta: one subject uses its exact fv-bound; two use their maximum. The type
must have no loose bound variables and may mention only mapped variables strictly below the
new variable's level. The descriptor is installed before any substitution sees the new handle.

The old fallback from unknown handles to local-context indices is removed. `fvb` now returns a
Result, follows carried types, and checks mapped type consistency, closedness, level bounds and
overflow. The ordinary port retains its original local-context representation. Its temporary
oracle locals do not need mappings; witness reconstruction creates its own locals. External
ambient locals require explicit registration through `register_recording_fvar` on TypeChecker
(or `register_fvar` on Recording), in dependency order. Re-registering an identical mapping is
allowed; changing a live mapping is rejected. Registration does not replace the typing premises
that establish the carried type is a type.

Kernel identity remains independent of fv-level during recording. Unused nested binders may
receive the same level and type and retain distinct kernel handles. Materialization may preserve
duplicate rows or deduplicate equal `fvar(d, A)` nodes, as allowed by DESIGN section 8.4.
Abstraction matches the resulting identifier, and a surviving variable at or above the closing
bound fails the caller's fv-bound check. Rolled-back mappings are removed even though kernel local ids are not
reused. See DESIGN section 11.4; the delivered full-certificate materializer assigns wire ids.

The pre-Init performance item includes repeated `fvb` traversals in recursive inference,
operation entry and row-scope validation. Although each traversal memoises DAG nodes, visiting
nested subterms repeatedly can cost size times depth, including the carried-type graphs.

## Judgment and admission ranks (A2)

Judgments use one plus the maximum of the actual ranked premises (zero for an empty maximum);
structural rows remain unranked. Admissions use one plus the maximum of their actual premises
and the previous admission rank, ensuring strict batch order even for independent declarations
with equal proof depth. The previous rank is an ordering bound, not an extra catalogue premise.
Both allocations check `u64` addition; circuit rank widths are still undecided.

`Recording::admit_declaration` moves the recording into a fresh TypeChecker, runs the port's
checks, reconstructs the admission row, and publishes the declaration into Env only on success.
The retained recording gets a read-only `AdmittedDeclaration` descriptor and constant-fact rank;
only definitions provide a value fact. Failed operations restore admission descriptors, ranks,
rows, memos and the last-admission bound. Environment publication is restricted to outermost
transactions. Subsequent uses check that the admitted declaration's interface is unchanged.
Existing environment declarations are imports at rank zero; `check_simple` alone does not admit.

The caller supplies an axiom-set handle for each admission. The delivered materializer computes and
A3 must check the contents, unions and digest bindings; this API supplies ranks and scoped
raw-handle rows, not complete certificates. Keep the kernel arena alive for the whole batch.
Search caches reset per declaration; witness memos and admission state persist. `check_all` and
the CLI continue using their existing paths. See DESIGN section 11.5.

After a successful admission the recording retains store/level-arena identity tokens, sizes,
and rollback revisions. A later admission checks this stamp before reading declaration terms;
rollback followed by regrowth cannot hide handle reuse. Store or level-arena replacement also
fails. Ordinary arena growth and no-op rollback remain allowed. This conservative guard does
not detect arbitrary edits to public arena contents; callers must still preserve live handles.
Imported (rank-zero) interfaces are frozen by the delivered boundary materializer,
with A3 still responsible for validating those bindings.

## Unsupported-step reporting (A2)

`fragment.rs` maps successful kernel-operation counters to structured `UnsupportedStep` counts.
Iota, quotient, theorem unfolding, structure eta, unit-like equality and Nat operations use the
existing counters. Projection inference and Nat/String literal typing, expansion and literal
comparison now have explicit counters. Constant/type references by themselves are not exclusions;
the port's let-local zeta representation is covered by the base catalogue's substitution rules.

`check_all_with_fragment_report` adds per-declaration observations; `check_all` leaves them disabled.
Each entry is `candidate` (accepted/no excluded steps observed), `unsupported` (accepted/excluded
steps), or `rejected` (kernel failure). No status
claims a certificate. Block members get an admission marker each, not invented counts for their
internal checking. Counts are executions in the selected checker run, including operations in
speculative branches and subject to caches, not minimal proof requirements. A successful theorem
retry supplies its own counters to both the report and aggregate Stats; if both attempts fail,
the first failure remains authoritative. Witness rollback does not erase these diagnostics.

Use `vlean-trace FILE --opaque-theorems --unsupported-report report.json` to save deterministic
version-0 JSON. A kernel rejection still writes the report and exits 1; fragment exclusions alone
do not change the existing exit status. This adds neither a certificate writer nor a fallback
proof path for excluded operations. Full certificate materialization is delivered below; A3 remains open.

Candidates can still carry literal/projection nodes that never execute a counted operation
(for example a literal under `f` exposed by delta then matched by pointer equality). Labels do
not propagate from unsupported, unchecked or rejected dependencies. Materialization must check
all reachable nodes and provide admitted facts or explicit eligible imports for dependencies.
The v1 materialization extension supplies explicit inductive/constructor/recursor imports;
observing no reduction alone did not make them encodable in the original v0 format.

CLI parsing now rejects unknown options and extra positional arguments with exit 2. The report
argument is a file path; `-` is rejected, and `./-` names that literal file. Output is opened
before loading/checking, with truncation deferred to writing the finished report. Report I/O
failures print a diagnostic and exit 2 instead of panicking after a completed kernel check.

## Recorder measurement (A2)

Enable `recorder-metrics` to count fvb/scope visits, validated row fields, journal entry/capacity/
payload peaks and transactional memo-insert key clone bytes/allocations. These thread-local
diagnostics are outside witness rollback and support one active recorder per thread; reset only outside transactions.
Lookup-key, row and checkpoint scope clones contribute to overall heap/allocation measurements
but are not separately attributed; fixtures use at most one parameter per scope. Wider scopes
and clone attribution remain follow-ups. Default builds omit the counters. Journal mutations
share one append helper for profiling; the transaction semantics are unchanged.

Run `cargo run --release -p vlean-trace --features recorder-metrics --example recorder-profile -- 3`
for JSONL covering shared DAGs, nested binders, carried types and retained admissions. The example
uses a counting System allocator and reports requested heap deltas, not RSS or allocator overhead.
See `docs/reports/recorder-profile.md` for the recorded results and accounting limits. Row counts
scale linearly on the synthetic DAG/binder families, but traversal visits grow faster; journals
clear per declaration while retained arenas/witnesses keep growing. Real library budgets remain
open, and instrumented timings must not be treated as production overhead estimates.

## Certificate materialization and emission (A2)

`certificate.rs` translates scoped events to v1 wire stores and boundary openings. The source/
target field-scope function is shared with recorder validation. Closed parameter-free terms
share ids across contexts, while fvars retain typed handle identity. Snoc interning preserves
exact ids between constant nodes and rule fields. Attribute/axiom unions and hashes are computed
at construction; every materialized slot must match its frozen interface and imported hashes.
Arena-retention guards also run before materialization. A3 still validates actual derivations.

`vlean-certify INPUT OUTPUT --export NAME ...` is strict: named exports must
be admitted and representable. Other declarations are explicit conditional imports. `--bincode`
chooses binary output. V1 adds import-only inductive/constructor/recursor openings, never value
facts for those kinds. Local literal/projection nodes and quotient imports are rejected. Only
imported definition values used by delta enter the local store.

`--all-supported` instead requires a new output directory and attempts independent certificates
per simple declaration, recording failures in a manifest. `--max-rows` is an optional diagnostic
recorder-row cap, with a distinct resource-limit error rather than a calculus exclusion.
`--scan-shard INDEX/COUNT` partitions global declaration indices modulo COUNT without changing
individual certificates. Selected batches remain unbounded by default. It imports all other declarations for
that certificate and releases scratch arenas after serialization; it does not prove or link the
imports. This coverage mode does not change selected-batch semantics or module planning. The
checked-in Lean/NDJSON fixtures cover Phase A, selected Init declarations and a negative hidden
literal. See `docs/reports/certificate-emission.md` for commands, output counts and limitations.

The earlier Opus review left Init coverage open in A2. At that point the recorder could
infer incorrect types for simple recursor wrappers and fail levels on native-accepted theorems;
the follow-up below repairs and classifies those cases. The separate materialization
and fixture-emission work is delivered. `recorder_regressions.rs` now enables three named success tests and retains
`Std.Rci.size.eq_1` as an ignored success test, reclassified as a projection/literal
representability extension requirement, not fixed. The ordinary-port check passes.


## Historical partial Init recorder repair (2026-11-17)

`OrElse.recOn` and `HAnd.noConfusionType` pass and are enabled in
`tests/recorder_regressions.rs`. `inference_returns_port_type_but_records_literal_pi_universes`
checks literal pi-rule fields, ranked premise identities and the returned port handle.
`result_check_rejects_unequal_sorts_and_discards_partial_level_facts` checks both orientations
of unequal levels and rollback. At this historical stage the other two success regressions remained ignored.
No lazy-equality repair, new scan, independent target definition or exhaustive classification
is delivered by this partial repair. Existing full-scan numbers are historical.


## Admission reconstruction and Init coverage follow-up

Admission now checks with the pure port, then reconstructs only the admission
premises. All reconstruction oracles own separate caches and counters; pure
Stats records the names of delta-unfolded constants for target-set clause (c).
Standalone hook self-checks compare universe occurrences throughout expression
DAGs, always rolling back their comparison facts. The port result remains the
return value. Equality reconstructs cheap reduction, proof irrelevance, lazy
delta by hints (universe and outside-in arguments for equal regular heads),
constant/application congruence and eta. Single delta steps lift through spines.
Stuck recursor applications are not classified as executed iota.

`compare_lex_eq_1` is enabled. The one remaining ignored success regression,
`rci_size_eq_1`, has projection representability evidence in the emission report.
`lazy_equal_heads_preserve_arguments_and_oracle_counters` checks exact premise
fields/ranks and oracle counter isolation. `certificate-inspect` now audits
ranked premise identities/providers, in addition to transport and field shapes;
full semantic replay remains A3. The scan's structured target predicate and
resource classifications are specified in DESIGN section 11.8.

## Reconstruction alternative error audit (2026-11-17)

Representability failures use `NotApplicable`: an alternative rolls back and tries
its next rule, and `canonical_level` tries its next representative. Outside a
search alternative the same error, including its `unsupported certificate step:`
message, propagates unchanged. This covers substitution/abstraction/level
substitution carrying projections or literals, typing and reduction of those
nodes, executed iota/quotient reduction, theorem unfolding, let-bound free
variables, admission outside the base calculus, and undecided level sign.
An unsupported step is a limitation of this derivation, not proof that every
base derivation is impossible. `VectorAttach.ndjson`, exported with just
`Vector.attach_mk` selected, reproduces one of the four lost Init certificates;
its enabled success test audits base nodes and ranked premises.

Audit of the other errors made operational by `fa594d1` (including callees of
search branches):

- Row cap and emission-rank, level-offset and free-variable-bound overflow stay
  operational: exhausting a resource or integer range must end the declaration.
- Duplicate/undeclared/unbound universe parameters, universe arity, missing source
  scope, open equality/declaration/inference subjects and loose bound variables
  stay operational: they violate scope or input preconditions.
- Unknown/unmapped/missing free variables or constants, cyclic or invalid carried
  types, types exceeding their level, immutable mapping conflicts, missing binder
  subjects, abstraction freshness, expected function/type/free-variable errors
  stay operational: these indicate inconsistent context or failed typing, not an
  alternative rule's shape mismatch.
- Missing reduction step/derivation or delta premise, invalid rule schema, absent
  admission provider, changed admitted interface/kind, duplicate admission,
  non-outermost publication and invalid retained arenas stay operational: they
  violate witness or transaction invariants.
- Pure checker errors reached through reconstruction oracles stay operational:
  invalid projections, ill-typed applications/lets/declarations, unsupported loose
  variables, and recorded type/reduction disagreement indicate failed typing or
  recorder invariants. Literal size, exponent and shift limits are resource/range
  failures. A false oracle equality result remains an ordinary search result.
- Missing constructor/recursor/primitive metadata (including Nat, String and Bool),
  and an exported recursor without its elimination universe stay operational:
  the imported environment is incomplete or inconsistent.
- Boundary lookup, materializer array handles, hash/schema validation and output
  I/O errors stay operational. Materialization/output run after reconstruction,
  outside search, and must never be retried as a different equality rule.
- False level inequalities, failed congruence/eta/equality shape conditions and
  exhausted base equality search remain `NotApplicable`, as before.

The audit also found invariant checks previously routed through `unsupported`:
open substitution arguments, malformed abstraction telescopes, free-variable
terms passed to level substitution, out-of-range substitution variables, and
expression/level array indices. These are operational; changing representability classification must not hide them.
No trusted catalogue, hash implementation or wire format changes are involved.

The recorded coverage result is now `target/init-certificates-v9`, with summary
`docs/reports/init-certificates-v9.json` and manifest SHA-256
`5af8ed36b563d6771a8015f6e6dff9caac2fa868c49954879c4374c38030bb74`. One full four-shard scan at commit
`682d3feeda480854af8d07954c2b6d66eb6dbef7` used 1,048,576 live rows for every
one of 59,979 declarations. It emits 22,758 certificates, including all 22,688
targets among 23,327 candidates. Classes are 22,758 emitted, 37,221 outside the
target by predicate, zero resource limits and zero recorder defects. All emitted
declarations and certificate bytes match v8 entry by entry. The merged v9 output
passed transport, field-shape and ranked-premise identity/provider/rank auditing;
semantic replay remains A3. After this audit and comparison, v7/v8 and their logs
were deleted; v1 and v9 remain. No data under `/root/vlean-ext` was changed.
