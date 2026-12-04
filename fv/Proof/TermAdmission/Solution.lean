import Spec.TermAdmission.Semantics
import Proof.CoreSoundness.RecursorConversion
import ConLeche.SetTheory.Derive.Univ

set_option autoImplicit false
namespace VLean.TermAdmission
open Core Core.Admission CoreSoundness

theorem pointWitness (V : Type _) [ConLeche.SetTheory V] :
    let A : Point := ⟨0, .str .anonymous "A", 0, .sort (.succ .zero), .axiomDecl⟩
    let alias : Point := ⟨1, .str .anonymous "Alias", 0, A.type, .definition (.const 0 [])⟩
    ∃ (Γ : Families.Context) (h : Admitted Γ), h.declarations = [.point alias, .point A] ∧
      Realizers V h.declarations (fun _ _ => ConLeche.SetTheory.empty) ∧
      (∃ q, Γ.1.constType 0 0 A.type q) ∧ (∃ q, Γ.1.constType 1 0 alias.type q) ∧
      ∃ q, Γ.1.constValue 1 (.const 0 []) q := by
  let A : Point := ⟨0, .str .anonymous "A", 0, .sort (.succ .zero), .axiomDecl⟩
  let D : Point := ⟨1, .str .anonymous "Alias", 0, A.type, .definition (.const 0 [])⟩
  let Γ := publishPoint empty A
  have sort (s : Families.Context) : Families.HasSort s A.type (.succ (.succ .zero)) :=
    ⟨_, Recursive.baseFull (.check_sort _ ⟨rfl,rfl⟩), .inl rfl⟩
  have prev : Admits [.point A] Γ := by
    apply Admits.point .empty
    · simp [NewNames]
    · apply PointStep.admit (u := .succ (.succ .zero))
      · exact fun _ _ _ h => h.elim
      · exact fun h => (of_decide_eq_false (by dsimp only [A]; decide : decide (A.name ∈ Reserved.protectedNames) = false) h).elim
      · exact ⟨rfl,rfl,Nat.le_refl 0⟩
      · exact sort empty
      · intro _ h; contradiction
      · intro _ h; contradiction
  have typed : Γ.1.constType 0 0 A.type 0 := Or.inr ⟨rfl,rfl,rfl⟩
  have endStep : Admits [.point D, .point A] (publishPoint Γ D) := by
    apply Admits.point prev
    · intro c hc prev hp old ho
      obtain rfl : prev = .point A := List.mem_singleton.mp hp
      obtain rfl := List.mem_singleton.mp hc
      obtain rfl := List.mem_singleton.mp ho
      change ConLeche.Name.str .anonymous "Alias" ≠ .str .anonymous "A"
      decide
    · apply PointStep.admit (u := .succ (.succ .zero))
      · rintro u t q (h | ⟨he,_⟩)
        · exact h.elim
        · contradiction
      · exact fun h => (of_decide_eq_false (by dsimp only [D]; decide : decide (D.name ∈ Reserved.protectedNames) = false) h).elim
      · exact ⟨rfl,rfl,Nat.le_refl 0⟩
      · exact sort Γ
      · intro v h
        obtain rfl : v = Expr.const 0 [] := (Option.some.inj h).symm
        exact ⟨⟨rfl,rfl,by decide⟩,A.type,Recursive.baseFull
          (.check_const 0 0 0 [] _ _ rfl typed (.linsts_skip _ _ rfl rfl) ⟨rfl,rfl⟩),.inl rfl⟩
      · intro _ h; contradiction
  refine ⟨_,⟨_,endStep⟩,rfl,?_,⟨0,.inl typed⟩,⟨0,.inr ⟨rfl,rfl,rfl⟩⟩,⟨0,.inr ⟨rfl,rfl⟩⟩⟩
  intro later p prior layout ax n E m interp ps vs nd len arity
  have mem : Declaration.point p ∈ [Declaration.point D, Declaration.point A] :=
    by
      change [Declaration.point D, Declaration.point A] = _ at layout
      rw [layout]
      exact List.mem_append_right _ List.mem_cons_self
  simp at mem
  rcases mem with rfl | rfl
  · contradiction
  · exact ConLeche.SetTheory.empty_mem_univ _

end VLean.TermAdmission
