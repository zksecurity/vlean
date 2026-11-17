# Port log: Lean v4.36.0 kernel to Rust

Source: `third_party/lean4-kernel/kernel` (Lean `611c117`, tag `v4.36.0`). The port follows the C++
function by function; each Rust function names its C++ original in a comment. Deviations are
listed here.

| C++ file | Rust module | Status |
|---|---|---|
| `level.cpp` | `level.rs` | ported |
| `expr.cpp`, `instantiate.cpp`, `abstract.cpp`, `replace_fn.cpp`, `for_each_fn.cpp` | `expr.rs` | in progress |
| `local_ctx.cpp` | `expr.rs` (free variables) | in progress |
| `environment.cpp`, `declaration.cpp` | `env.rs` | in progress |
| `type_checker.cpp`, `inductive.h` (reduction parts) | `tc.rs` | in progress |
| `quot.cpp` | `tc.rs` | in progress |
| `inductive.cpp` (admission) | `inductive.rs` | not started |

## Deviations

- Objects are hash-consed into arenas and identified by `u32`; structural equality (`operator==`)
  is identifier equality.
- Universe parameters are kept as name indices from the export. `normalize` sorts parameters by
  name index instead of by `name` order; the results of `is_equivalent` and `is_geq` do not depend
  on which total order is used.
- Metavariables do not exist (the export has none).
