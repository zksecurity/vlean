import Spec.Rules.DefEqCore

set_option autoImplicit false

namespace VLean

theorem sortExample :
    DefEq ⟨fun _ => false, fun _ => 0⟩
      (fun _ _ => False) (fun _ _ => False) (fun u n => u = n)
      (fun _ _ => False) (fun _ _ _ _ => False) (fun _ _ _ => False)
      (fun _ => False) (fun _ _ => False) (fun _ _ => False)
      (.sort .zero) (.sort .zero) true := by
  apply DefEq.defeq_sort (n := .zero) (strict := true)
  · rfl
  · rfl
  · exact ⟨rfl, rfl, Or.inr rfl⟩

theorem lambdaExample :
    DefEq ⟨fun _ => false, fun _ => 0⟩
      (fun _ _ => False) (fun _ _ => False) (fun _ _ => False)
      (fun _ _ => False)
      (fun body args depth opened => body = .bvar 0 ∧ args = [opened] ∧ depth = 0)
      (fun _ _ _ => False) (fun _ => False) (fun _ _ => False) (fun _ _ => False)
      (.lam (.sort .zero) (.bvar 0)) (.lam (.sort .zero) (.bvar 0)) true := by
  let z := Expr.fvar 0 (.sort .zero)
  apply DefEq.defeq_lam (s' := z) (t' := z) (d := 0) (strict := true)
  · exact fun h => (h rfl).elim
  · decide
  · decide
  · exact ⟨rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl⟩
  · exact fun h => (h rfl).elim
  · exact ⟨rfl, rfl, Or.inr rfl⟩

theorem reductionExample :
    DefEq ⟨fun _ => false, fun _ => 0⟩
      (fun e r => e = .app (.lam (.sort .zero) (.bvar 0)) (.sort .zero) ∧ r = .sort .zero)
      (fun _ _ => False) (fun _ _ => False) (fun _ _ => False) (fun _ _ _ _ => False)
      (fun _ _ _ => False) (fun _ => False)
      (fun e k => e = .sort .zero ∧ k = 2) (fun _ _ => False)
      (.app (.lam (.sort .zero) (.bvar 0)) (.sort .zero)) (.sort .zero) false := by
  let b := Expr.sort .zero
  apply DefEq.defeq_red_ev (a' := b) (full := b) (safe := b) (p := b)
    (s := b) (sortL := b) (l := .zero) (strict := true) (proof := false) (present := false)
  · exact ⟨rfl, rfl⟩
  · simp
  · exact fun _ => rfl
  · simp [reductionSides, safePremise, primitiveClass, b]
  · exact ⟨rfl, rfl, Or.inl rfl⟩

end VLean
