import Proof.TermAdmission.Enumeration
import Proof.TermAdmission.QuotientExample
import Proof.TermAdmission.HistoryInduction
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
      (∀ d ∈ h.declarations, ∃ p, d = .point p ∧ p.name ∉ Reserved.protectedNames) ∧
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
  refine ⟨_,⟨_,endStep⟩,rfl,?_,?_,⟨0,.inl typed⟩,⟨0,.inr ⟨rfl,rfl,rfl⟩⟩,⟨0,.inr ⟨rfl,rfl⟩⟩⟩
  · intro d hd
    change d ∈ [Declaration.point D, Declaration.point A] at hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hd
    rcases hd with rfl | rfl
    · exact ⟨D,rfl,by dsimp only [D]; decide⟩
    · exact ⟨A,rfl,by dsimp only [A]; decide⟩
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

theorem ordinarySoundness (V : Type _) [ConLeche.SetTheory V] (Γ : Families.Context) (h : Admitted Γ)
    (ordinary : ∀ d ∈ h.declarations, ∃ p, d = .point p ∧ p.name ∉ Reserved.protectedNames)
    (a : Nat → List Nat → V) (real : Realizers V h.declarations a) :
    ∃ (n : Names) (E : ConLeche.Env) (m : ConLeche.Model.EnvModel V E),
      Interprets V h.declarations n E m a ∧ PublishedTypes V Γ n E m ∧
      (∀ φ r, Recursive.FullClaims V Γ.1 Γ.2 n E m φ r) ∧
      ∀ e : Expr, e.fvb = 0 → ¬Checked.Check Γ.1 Γ.2 e (.pi (.sort .zero) (.bvar 0)) := ordinaryHistorySound h ordinary a real

theorem quotientWitness (V : Type _) [ConLeche.SetTheory V] :
    let decl (i : Nat) (k : AdmissionSoundness.QuotientPackage.Part) : QuotientEntry := ⟨i,k,0,1,2⟩
    let known (count i : Nat) := ([ConLeche.eqName,ConLeche.quotName,ConLeche.quotMkName,
      ConLeche.quotLiftName].take count)[i]?
    ∃ (g₀ g₁ g₂ g₃ g₄ : Families.Context) (n : Names) (E : ConLeche.Env) (m : ConLeche.Model.EnvModel V E),
      QuotientStep (known 1) g₀ (decl 1 .former) g₁ ∧ QuotientStep (known 2) g₁ (decl 2 .ctor) g₂ ∧
      QuotientStep (known 3) g₂ (decl 3 .lift) g₃ ∧ QuotientStep (known 4) g₃ (decl 4 .ind) g₄ ∧
      E.find? (n.constant 0) = some ConLeche.eqI ∧
      (∀ i k, (i,k) ∈ [(1,.former),(2,.ctor),(3,.lift),(4,.ind)] →
        E.find? (n.constant i) = some (ConLeche.quotPin (decl i k).quotKind)) ∧
      PublishedTypes V g₄ n E m ∧ ∀ φ r, Recursive.FullClaims V g₄.1 g₄.2 n E m φ r := QuotientExample.witness V

theorem familyWitness :
    ∃ (Γ : Families.Context) (h : Admitted Γ) (b : Families.Block) (m : Families.Member) (l r : Families.Constructor),
      h.declarations = [.family b] ∧ b.members = [m] ∧ m.ctors = [l,r] ∧ l.index ≠ r.index ∧
      Γ.2.recItem m.recursor.index 0 l.numFields l.index l.rhs ∧
      Γ.2.recItem m.recursor.index 1 r.numFields r.index r.rhs := Enumeration.witness

end VLean.TermAdmission
