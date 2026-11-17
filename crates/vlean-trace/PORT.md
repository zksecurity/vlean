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
