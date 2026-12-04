/-
Usability smoke tests for the closed rules on concrete payloads and available declarations.
These examples make no circuit soundness claim. The binder example fixes the left-domain
fresh variable and both opened terms. Its domain comparison unfolds a definition and
its opened bodies differ by zeta. The two negative statements test substitution bounds
and the absence of a reduction starting at a sort.
Inspected at 389aed5b5bdb9a10866cd2b34c4df5e8040c3b5c: crates/vlean-circuit/src/rule.rs
Rule::{typing,reduction,equality,expr_substitution,ranked}, rule/order.rs Rule::level_normal.
The link to Rust is by inspection only. Assumptions and omitted catalog rows are in the
Spec.Rules headers. In particular these examples do not exercise substitution through
projections or imported judgments. Examples.env fixes the external ConstType and ConstValue
facts. fv/verify.sh runs the sandboxed comparator; .github/workflows/ci.yml invokes it.
-/

import Spec.Core.Examples

set_option autoImplicit false

namespace VLean.Core.Examples

theorem betaIdentity :
    Red env (.app identity propSort) propSort := by
  sorry

theorem deltaProp :
    Red env (.const 0 []) propSort := by
  sorry

theorem checkIdentity :
    Check env identity identityType := by
  sorry

theorem inferIdentityApp :
    Infer env (.app identity propSort) typeSort := by
  sorry

theorem deltaEquality :
    DefEq env (.const 0 []) propSort true := by
  sorry

theorem etaFunction :
    let f := Expr.fvar 0 identityType
    DefEq env (.lam typeSort (.app f (.bvar 0))) f true := by
  sorry

theorem binderEquality :
    let a := Expr.const 0 []
    let leftBody := Expr.letE a (.bvar 0) (.bvar 0)
    let z := Expr.fvar 0 a
    Inst leftBody [z] 0 (.letE a z (.bvar 0)) ∧
      Inst (.bvar 0) [z] 0 z ∧
      DefEq env (.lam a leftBody) (.lam propSort (.bvar 0)) true := by
  sorry

theorem proofIrrelevance :
    let p := Expr.fvar 0 propSort
    DefEq env (.fvar 1 p) (.fvar 2 p) true := by
  sorry

theorem normalizeIMax :
    LNorm (.imax .zero .zero) .zero := by
  sorry

theorem constantLevels :
    DefEq env (.const 1 [.imax .zero .zero]) (.const 1 [.zero]) true := by
  sorry

theorem noOutOfBounds :
    ¬ Inst (.bvar 1) [propSort] 0 propSort := by
  sorry

theorem noSortReduction :
    ¬ Red env propSort typeSort := by
  sorry

end VLean.Core.Examples
