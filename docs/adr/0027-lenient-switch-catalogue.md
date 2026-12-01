# Each lenient switch names exactly one kernel check or one recorder refusal

Status: Accepted

## Context
DESIGN.md section 11.10 and `PORT.md` describe the test-only lenient switches that are used to build certificates for inductive declarations the kernel rejects. Which kernel check each `lenient::Check` variant skips was recorded only on the variants.

## Decision
Port switches (each one makes the port carry on as if the check had passed):

| Switch | Kernel check (`kernel/inductive.cpp` unless noted) |
|---|---|
| `TypeFormation` | `check_inductive_types`: each type is well formed and its telescope ends in a sort |
| `MutualUniverse` | `check_inductive_types`: every type of a mutual block lives in the same universe |
| `TypeParameters` | `check_inductive_types`: parameter telescopes agree, and every type has at least `num_params` binders |
| `ConstructorFormation` | `check_constructors`: a constructor is well typed and each field is a type |
| `ConstructorParameters` | `check_constructors`: a constructor's parameter binders agree with the block's |
| `FieldUniverse` | `check_constructors`: each field's universe is at most the result universe |
| `Positivity` | `check_positivity`: block occurrences in fields are strictly positive |
| `ConstructorResult` | `check_constructors`: the constructor result `is_valid_ind_app` of its own type |
| `UniformOccurrences` | `check_uniform_ind_occs`: every block occurrence uses the shared parameters |
| `ElimOnlyAtZero` | `elim_only_at_universe_zero`: the block then eliminates into every universe |
| `KTarget` | `init_K_target`: the K flag is set |
| `RecursorRules` | the port's `check_recursors` (type preservation of the generated rules) |
| `RestoredMembers` | `add_inductive` after `restore_nested`: re-checking restored constructor types, recursor types and rule right-hand sides |
| `ExportedMembers` | comparing generated (and, for nested blocks, restored) members with the export |
| `FreshNames` | `add_inductive`: member names are fresh and pairwise distinct |
| `NestedLooseBound` | `is_nested_inductive_app` / `replace_if_nested`: nested container parameters have no loose bound variable |
| `LevelEquivalence` | `quick_is_def_eq` (`type_checker.cpp`): any two sorts are accepted as equal, so the recorder attempts a definition the kernel rejects |

Recorder switches (`Forge*`). Where the recorder would refuse because a premise of its rows cannot hold, it writes the rows a malicious prover would write:

| Switch | Forged rows |
|---|---|
| `ForgePlainField` | a field with block occurrences presented as plain (`family-hyps-plain`) |
| `ForgeArgumentDomains` | a recursive field whose argument domains mention the block (`family-hyps-rec`) |
| `ForgeIndexOccurrence` | `IndArgs` with a block occurrence in an index (`ind-args-snoc`) |
| `ForgeApplication` | `IndApp` with parameters, universes or index count other than the block's |
| `ForgeLevelLeq` | rank 1 cited for a false universe inequality, and one side's normal form given as the common normal form of two inequivalent universes |
| `ForgeDefEq` | rank 1 cited for a false definitional equality of binder domains |
| `ForgeTypeOccurrence` | `adm-family-type` for a type that mentions its block |
| `ForgeSort` | a family member whose telescope does not end in a sort, at level zero |
| `ForgeRuleRhs` | the exported computation rule instead of the constructed one |
| `ForgeRestoredTerm` | the exported restored term instead of the restoration's result |
| `ForgeRecursorChecks` | rank 1 at `Sort 0` for a generated recursor type that does not check; each `recursor-rule` row whose computation check cannot be derived is rolled back and left out |

Case notes that constrain the catalogue in `lenient/cases.rs`:
- `field_universe_imax_parameter`: `imax (u+1) v` and `imax u v` are ordered for every assignment, but the kernel's `is_geq` on normal forms does not derive it, and Lean 4.36.0 rejects the block. Its control places the same field in `Sort (max 1 u v)`, which the kernel accepts.
- The nested loose-bound-variable case needs only a placeholder recursor for its control, because the port rejects the block before it reads the recursors. With the closedness check skipped, expansion does not terminate: every specialized `List.cons` field is a new site, because its loose variable is shifted. So the lenient port cannot generate that block.

## Consequences
Adding a switch means adding a row here and a case in `lenient/cases.rs`.

## Code
- `crates/vlean-trace/src/lenient/mod.rs` `Check`
- `crates/vlean-trace/src/lenient/cases.rs` `cases`, `forgeries`
- `crates/vlean-trace/src/emission/recursor.rs` `forgeable`, `check_recursor_type`
