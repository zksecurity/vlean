/-
Usability smoke tests for the core equality constructors. With explicit toy
interpretations of their input buses, one can compare two sorts, open an
identity lambda on both sides, and finish a reduction against a normal sort.
These closed examples witness inhabitants; they establish no kernel soundness.

Inspected at 389aed5b5bdb9a10866cd2b34c4df5e8040c3b5c.
crates/vlean-circuit/src/rule.rs: Rule::equality (sort, lam, red-ev),
fresh, inst, defeq_conclusion; rule/guard.rs: Rule::reduction_sides.
Assume the validated store of Spec.Rules.Term. Distinct identifiers may denote
the same term. Finite Lean derivations take the place of ranks.
The Rust link is by inspection only, with no CI link check. fv/verify.sh runs
the sandboxed comparator on challenges/defeq-core.json. Outside fv/ the CI
entry point is .github/workflows/ci.yml. The inspected Rust is named here
and in the headers of Spec.Rules.Term and Spec.Rules.DefEqCore.
-/

import Spec.Rules.DefEqCore

set_option autoImplicit false

namespace VLean

theorem sortExample :
    DefEq ⟨fun _ => false, fun _ => 0⟩
      (fun _ _ => False) (fun _ _ => False) (fun u n => u = n)
      (fun _ _ => False) (fun _ _ _ _ => False) (fun _ _ _ => False)
      (fun _ => False) (fun _ _ => False) (fun _ _ => False)
      (.sort .zero) (.sort .zero) true := by
  sorry

theorem lambdaExample :
    DefEq ⟨fun _ => false, fun _ => 0⟩
      (fun _ _ => False) (fun _ _ => False) (fun _ _ => False)
      (fun _ _ => False)
      (fun body args depth opened => body = .bvar 0 ∧ args = [opened] ∧ depth = 0)
      (fun _ _ _ => False) (fun _ => False) (fun _ _ => False) (fun _ _ => False)
      (.lam (.sort .zero) (.bvar 0)) (.lam (.sort .zero) (.bvar 0)) true := by
  sorry

theorem reductionExample :
    DefEq ⟨fun _ => false, fun _ => 0⟩
      (fun e r => e = .app (.lam (.sort .zero) (.bvar 0)) (.sort .zero) ∧ r = .sort .zero)
      (fun _ _ => False) (fun _ _ => False) (fun _ _ => False) (fun _ _ _ _ => False)
      (fun _ _ _ => False) (fun _ => False)
      (fun e k => e = .sort .zero ∧ k = 2) (fun _ _ => False)
      (.app (.lam (.sort .zero) (.bvar 0)) (.sort .zero)) (.sort .zero) false := by
  sorry

end VLean
