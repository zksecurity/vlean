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
| `quot.h` (`quot_reduce_rec`) | `tc.rs` | ported; quotient constants are checked like axioms (the C++ kernel adds them without checks) |
| `inductive.cpp`: `check_uniform_ind_occs`, `add_inductive_fn` | `inductive.rs` | ported; generated inductive, constructor, and recursor values are compared with the export |
| `inductive.cpp`: `elim_nested_inductive_fn` and restoring nested recursors | | not ported: nested blocks are added unchecked and counted |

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
- The type checker's caches live for one declaration, as in C++, and every term built while checking
  a declaration is discarded afterwards (`Store::rollback`).
- `Options::unfold_theorems = false` makes theorems opaque (vlean's decision 6); the official kernel
  unfolds them. With it, a declaration that fails is retried with theorems unfoldable and, if it
  then passes, recorded as needing theorem unfolding.
- The elimination universe of a recursor is named after the exported recursor's first universe
  parameter instead of being generated fresh (`init_elim_level`), so that generated and exported
  recursors can be compared by identifier.

## Catalogue recording (A2, first emission item)

`TypeChecker::new_recording` opts into declaration-local rule events in `emission/`. The default
constructor retains the original port and its caches. In recording mode the port's inference and
equality decide acceptance first; inference additionally checks that the reconstructed type is
definitionally equal to the port's result. This is a naive witness reconstruction pass over the
successful operation, not an alternative acceptance oracle. Its recursive routines expand the
ported kernel's binder loops, multi-beta substitutions, cheap type beta reductions, and lazy delta
search into one catalogue rule at a time. Returned types may use unsimplified `imax` nodes rather
than the port's normalized levels. Substitution rebuilds level nodes without simplification so
structural facts retain the catalogue's literal constructor shape.

- Inference/checking records the seven typing forms; infer-only mode uses the Infer forms.
- Reduction records beta, zeta, delta, application lifting, and transitive reduction chains.
- Equality records reductions with symmetry where needed, application/binder/constant/sort
  congruence, function eta (including the domain premise), and proof irrelevance. It introduces no
  general DefEq transitivity rule. The kernel's success cache is not treated as a witness.
- Level comparisons retain the port's decision in `is_level_geq`/`is_level_equivalent`, then build
  the level-order certificates of decision 35 over the original levels, including substitution,
  zero/positive facts, offsets and parameter case splits. Standalone `Levels` remains the ordinary
  kernel API; the recording entry points live on TypeChecker.
- Instantiation, abstraction, and universe instantiation record recursive structural facts and
  array-lookup facts. The recorder owns prefix-sharing snoc arrays, while the kernel keeps its
  original vector level-list representation.

`recording()` exposes `RecordedRule` events; `take_recording()` moves them out. Their expression,
level, and constant fields are arena/name handles, not final certificate ids. Events retain the
parameter scopes needed to translate those handles. See DESIGN section 11.3. All arena references
must be materialized before `Store::rollback`; extracting the vector alone does not preserve the
arena. No CLI certificate writer or batch/admission/boundary materialization is added by this item.

Top-level recording calls restore witness snapshots on error, and equality/level alternatives
restore failed witness attempts. This deliberately copies buffers; the separate rollback item
still needs a truncate-based implementation and full branch tests. Preliminary fv-level mappings
and ranks support these events; batch-wide admission ranks and certificate attributes remain the
following A2 items. Unsupported projection/literal/iota/quotient/theorem-unfolding steps return
an emission error; counting them per declaration remains the unsupported-reporting item.
