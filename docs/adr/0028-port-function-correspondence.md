# Each ported function keeps a recorded mapping to its C++ original

Status: Accepted

## Context
`vlean-trace` is a function-by-function port of the Lean v4.36.0 C++ kernel (`third_party/lean4-kernel`, decision 18). `crates/vlean-trace/PORT.md` maps C++ files to Rust modules. Many Rust functions keep the C++ name (`whnf_core`, `is_def_eq_core`, `infer_type_core`, ...). Others were renamed to fit Rust conventions or the arena representation, and those renames were documented only in doc comments next to each function.

## Decision
The port follows the C++ function by function. Where the Rust name differs from the C++ name, the correspondence is:

| Rust (`crates/vlean-trace/src/...`) | C++ original | Note |
|---|---|---|
| `env::compare_hints` | `compare(reducibility_hints, reducibility_hints)` | negative means unfold the first argument |
| `env::ConstInfo::hints` | `get_hints` | definitions carry hints; everything else is opaque |
| `env::ConstInfo::value` | `has_value()` as `is_delta` uses it | definitions and theorems |
| `env::ConstInfo::major_idx` | `recursor_val::get_major_idx` | |
| `env::Prims::quot_initialized` | `is_quot_initialized` | |
| `expr::LocalDecl` | `local_decl` | |
| `expr::Store::lbr` | `get_loose_bvar_range` | |
| `expr::Store::has_lparam` | `has_param_univ` | |
| `expr::Store::apps` | `mk_app(f, args)` | |
| `expr::Store::mk_fvar` | `mk_local_decl` | optional value for `let` |
| `expr::Store::app_fn` / `app_args` / `app_num_args` | `get_app_fn` / `get_app_args` / `get_app_num_args` | |
| `expr::Store::replace_subterms` | `replace_fn` | with an (expression, offset) cache |
| `expr::Store::lift_loose_bvars_from` / `lower_loose_bvars_from` | `lift_loose_bvars(e, s, d)` / `lower_loose_bvars(e, s, d)` | |
| `expr::Store::instantiate_from` | `instantiate(a, s, n, subst)` | bvar `s + j` becomes `subst[j]` for `j < n`; higher indices are lowered by `n` |
| `expr::Store::instantiate` / `instantiate1` | `instantiate(e, n, s)` / `instantiate(e, s)` | |
| `expr::Store::instantiate_rev` | `instantiate_rev(a, n, subst)` | bvar `j` becomes `subst[n - j - 1]` |
| `expr::Store::abstract_fvars` | `abstract(e, n, subst)` | fvar `subst[i]` becomes `bvar(offset + n - i - 1)` |
| `expr::Store::apply_beta` | `apply_beta(f, num_rev_args, rev_args, preserve_data = false, zeta = false)` | arguments in application order |
| `inductive::...::local_for` | `mk_local_decl_for` | |
| `inductive::...::is_valid_ind_app_i` | `is_valid_ind_app(t, i)` | |
| `inductive::...::init_k_target` | `init_K_target` | |
| `inductive::...::get_i_indices` | `get_I_indices` | |
| `inductive::...::mk_recursors` | `declare_recursors` and `mk_rec_rules` | |
| `level::Levels::to_offset` | `to_offset` | |
| `level::Levels::max` / `imax` | `mk_max` / `mk_imax` | |
| `level::Levels::max_list` | `mk_max(buffer)` | |
| `level::Levels::undef_param` | `get_undef_param` | |
| `tc::TypeChecker::ensure_sort` / `ensure_pi` | `ensure_sort_core` / `ensure_pi_core` | |
| `tc::TypeChecker::mk_pi` | `local_ctx::mk_binding` (`mk_pi` with `remove_dead_let`) | |
| `tc::TypeChecker::mk_lambda` | `local_ctx::mk_lambda` | no let-variables |
| `tc::TypeChecker::infer` | `infer_type` | |
| `tc::TypeChecker::major_induct` | `recursor_val::get_major_induct` | |
| `tc::TypeChecker::inductive_reduce_rec` | `inductive_reduce_rec` | `cheap` selects `whnf_core(cheap_rec, cheap_proj)` for the major |
| inline in `tc::TypeChecker::inductive_reduce_rec` | `get_rec_rule_for` | |
| `tc::TypeChecker::is_def_eq_levels` | `is_def_eq(levels, levels)` | |
| the `Sort 0` placeholder in `tc::TypeChecker::is_def_eq_binding` | `g_dont_care` | never substituted, since neither body uses the variable |
| `emission::guard` `literal_ext` | `is_nat_lit_ext` | a literal or `Nat.zero` |

`TypeChecker::to_cnstr_when_k` and `to_cnstr_when_structure` keep the kernel's names. They convert their argument, not `self`, which is why they carry `#[allow(clippy::wrong_self_convention)]`.

## Consequences
Reviewers diffing the port against the C++ kernel use this table instead of per-function comments. `PORT.md` says that "each Rust function names its C++ original in a comment". After the comment purge that sentence should point to this record. A renamed function must be added here.

## Code
- `crates/vlean-trace/src/env.rs` `compare_hints`, `ConstInfo::hints`, `ConstInfo::value`, `ConstInfo::major_idx`, `Prims::quot_initialized`
- `crates/vlean-trace/src/expr.rs` `LocalDecl`, `Store::{lbr, has_lparam, apps, mk_fvar, app_fn, app_args, app_num_args, replace_subterms, lift_loose_bvars_from, lower_loose_bvars_from, instantiate_from, instantiate, instantiate1, instantiate_rev, abstract_fvars, apply_beta}`
- `crates/vlean-trace/src/inductive.rs` `local_for`, `is_valid_ind_app_i`, `init_k_target`, `get_i_indices`, `mk_recursors`
- `crates/vlean-trace/src/level.rs` `to_offset`, `max`, `imax`, `max_list`, `undef_param`
- `crates/vlean-trace/src/tc.rs` `is_def_eq_binding`, `ensure_sort`, `ensure_pi`, `mk_pi`, `mk_lambda`, `infer`, `major_induct`, `inductive_reduce_rec`, `is_def_eq_levels`, `to_cnstr_when_k`, `to_cnstr_when_structure`
- `crates/vlean-trace/src/emission/guard.rs` `literal_ext`
