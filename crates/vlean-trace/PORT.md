# Port of the Lean v4.36.0 kernel to Rust

The reference is [Lean v4.36.0's C++ kernel](https://github.com/leanprover/lean4/tree/611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9/src/kernel).
Each ported Rust function names its C++ original in a comment. The table maps the files,
and the deviations are listed below.

| C++ file | Rust module |
|---|---|
| `level.cpp` | `level.rs` |
| `expr.cpp`, `instantiate.cpp`, `abstract.cpp`, `replace_fn.cpp`, `for_each_fn.cpp` (the parts the kernel uses) | `expr.rs` |
| `local_ctx.cpp` | `expr.rs` (free variables), `tc.rs` (`mk_pi`, `mk_lambda`) |
| `environment.cpp`, `declaration.cpp` | `env.rs`, `tc.rs` (`check_simple`) |
| `type_checker.cpp`, `inductive.h` (reduction parts) | `tc.rs` |
| `quot.h` (`quot_reduce_rec`), `quot.cpp` (`add_quot`, `check_eq_type`) | `tc.rs`, `env.rs` |
| `inductive.cpp`: `check_uniform_ind_occs`, `add_inductive_fn` | `inductive.rs` |
| `inductive.cpp`: `elim_nested_inductive_fn` and restoring nested recursors | `inductive/nested.rs` |

The rest of the crate is not a port. `emission/` records the rule applications of a successful
check (`TypeChecker::new_recording`): the port decides, and the recorder then reconstructs a
derivation of the port's result, checking that the reconstructed type or reduct is definitionally
equal to it. The kernel's caches, including its success cache, are never treated as witnesses.
`certificate.rs` turns recorded events into certificates, and `fragment.rs` reports kernel
operations outside the base catalogue.

The recorder can contract each argument while unfolding an applied definition.
It opens binders at the free-variable bound of their subjects and reuses
a witness only at the same type and level. Within one
certificate, consecutive simple admissions can also use an earlier completed
reduction with its provider rank. Inductive blocks and quotient declarations
clear this cache. Replay still checks the premises of the resulting witness.

The loader sizes some tables by the greatest export ID, so a sufficiently sparse ID can cause
allocation failure. The loader handles names and universe levels iteratively. The checker runs in
`vlean`'s producer commands on a 128 MiB stack. Genuine lean4export output for Init is far from the
allocation limit.

## Deviations

- Objects are hash-consed into arenas and identified by `u32`; structural equality (`operator==`)
  is identifier equality.
- When comparing matching binders, C++ creates a fresh local each time.
  `is_def_eq_binding` can reuse a local of exactly the required type if neither expression
  depends on it, including through local types and values, and no earlier binder of this
  comparison uses it. This keeps domain and body checks in order and lets repeated comparisons
  share cache entries. More cache hits can change which definitions need unfolding.
- Universe parameters are kept as name indices from the export. `normalize` sorts parameters by
  name index instead of by `name` order; the results of `is_equivalent` and `is_geq` do not depend
  on which total order is used.
- Metavariables do not exist (the export has none). The loader skips definitions whose safety is not `safe`,
  unsafe axioms and opaques, and whole unsafe inductive blocks.
- The export lists the four quotient constants as separate records; `add_quot` builds them in one
  step. Each record must have the name, universe parameter names (`u`, and `v` for `Quot.lift`)
  and exactly the type that `add_quot` builds, after `check_eq_type`; `Quot` also requires the
  other three names to be free. Each is then type-checked as an axiom is, so the records must come
  in dependency order (`Quot`, `Quot.mk`, `Quot.lift`, `Quot.ind`, after `Eq`), which is the
  order Lean exports them in. Quotient reduction is enabled only while all four names hold
  quotient constants of their kinds, and a failed quotient record is not added.
- The loader validates metadata positions before erasure under the shared export rule in
  `docs/hashing.md` section 4.
- The type checker's caches live for one declaration, as in C++, and every term built while checking
  a declaration is discarded afterwards (`Store::rollback`).
- When the recorder looks for a congruence derivation at a regular definition, its separate
  oracle remembers failed subcomparisons for that argument query only. The key preserves
  operand order and eager mode. A later success for the pair takes precedence. A missed
  shortcut can cause extra unfolding or a recording failure. Both paths still have to emit a
  derivation. The native admission checker never enables this cache.
- `Options::unfold_theorems = false` makes theorems opaque (vlean's decision 6); the official kernel
  unfolds them. With it, a declaration that fails is retried with theorems unfoldable and, if it
  then passes, recorded as needing theorem unfolding.
- Inductive blocks come from the export with their constructors and recursors. The port generates
  the members as the kernel does and requires the exported ones to be equal to them. A nested
  block is expanded and checked in scratch state that is discarded afterwards; the restored
  constructor and recursor values are compared with the export, and the container applications
  and restored terms are then type-checked in the public environment.
- The elimination universe of a recursor is named after the exported recursor's first universe
  parameter instead of being generated fresh (`init_elim_level`), so that generated and exported
  recursors can be compared by identifier.
- Test-only lenient switches (`src/lenient/`, `DESIGN.md` section 11.10). `lenient::Check` names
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
  validated callers never reach.
