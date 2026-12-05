import Proof.TermAdmission.ProtectedPoints
import Proof.TermAdmission.Enumeration
import Proof.TermAdmission.QuotientExample
import Proof.TermAdmission.Auxiliary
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

theorem pointSoundness (V : Type _) [ConLeche.SetTheory V] (Γ : Families.Context) (h : Admitted Γ)
    (points : ∀ d ∈ h.declarations, ∃ p, d = .point p ∧ (p.name ∈ Reserved.protectedNames →
      p.name ∈ [ConLeche.Name.str .anonymous "optParam", .str .anonymous "outParam",
        .str .anonymous "semiOutParam", ConLeche.eagerReduceName]))
    (a : Nat → List Nat → V) (real : Realizers V h.declarations a) :
    ∃ (n : Names) (E : ConLeche.Env) (m : ConLeche.Model.EnvModel V E),
      Interprets V h.declarations n E m a ∧ PublishedTypes V Γ n E m ∧
      (∀ φ r, Recursive.FullClaims V Γ.1 Γ.2 n E m φ r) ∧
      ∀ e : Expr, e.fvb = 0 → ¬Checked.Check Γ.1 Γ.2 e (.pi (.sort .zero) (.bvar 0)) := by
  apply (CanonicalAuxiliary.empty V).sound h real
  · intro p mem hp
    obtain ⟨q,eq,allowed⟩ := points _ mem
    obtain rfl := Declaration.point.inj eq
    apply Or.inl
    apply PointInstallName.wrapper
    rcases List.mem_cons.mp (allowed hp) with eq | tail
    · exact List.mem_cons.mpr (.inl eq)
    · exact .tail _ (.tail _ tail)
  · intro prior before after b suffix
    obtain ⟨later,eq⟩ := suffix
    obtain ⟨_,impossible,_⟩ := points (.family b) (eq ▸ List.mem_append_right _ (.head _))
    contradiction

theorem outParamWitness (V : Type _) [ConLeche.SetTheory V] :
    let A : Expr := .sort (.param 0)
    let w : Point := ⟨0,.str .anonymous "outParam",1,.pi A A,.definition (.lam A (.bvar 0))⟩
    let alias : Point := ⟨1,.str .anonymous "Alias",1,w.type,.definition (.const 0 [.param 0])⟩
    ∃ (Γ : Families.Context) (h : Admitted Γ), h.declarations = [.point alias,.point w] ∧
      canonical h.declarations 0 = some w.name ∧ Reserved.annotations (canonical h.declarations) 0 = some 1 ∧
      Realizers V h.declarations (fun _ _ => ConLeche.SetTheory.empty) ∧
      ∃ q, Γ.1.constValue 1 (.const 0 [.param 0]) q := by
  let A : Expr := .sort (.param 0)
  let w : Point := ⟨0,.str .anonymous "outParam",1,.pi A A,.definition (.lam A (.bvar 0))⟩
  let d : Point := ⟨1,.str .anonymous "Alias",1,w.type,.definition (.const 0 [.param 0])⟩
  let B := publishPoint empty w
  have sort (G : Families.Context) : Checked.Check G.1 G.2 A (.sort (.succ (.param 0))) :=
    Recursive.baseFull (.check_sort _ ⟨rfl,rfl⟩)
  have formation (G : Families.Context) : Families.HasSort G w.type (.succ (.param 0)) :=
    ⟨_,Recursive.baseFull (.check_pi A A A _ _ 0 _ _ _ (by decide)
      (.inst_skip _ _ _ rfl (by decide)) (sort G) (.inl rfl) (sort G) (.inl rfl)
      (.limax_same _) ⟨rfl,rfl⟩),.inl rfl⟩
  have first : Admits [.point w] B := by
    apply Admits.point .empty
    · simp [NewNames]
    apply PointStep.admit (u := .succ (.param 0))
    · exact fun _ _ _ h => h.elim
    · exact fun _ => rfl
    · exact ⟨rfl,rfl,by decide⟩
    · exact formation empty
    · intro v hv
      obtain rfl : v = .lam A (.bvar 0) := (Option.some.inj hv).symm
      refine ⟨⟨rfl,rfl,by decide⟩,w.type,Recursive.baseFull ?_,.inl rfl⟩
      exact .check_lam A (.bvar 0) (.fvar 0 A) A A _ 0 _ (by decide)
        (.inst_var 0 _ _ _ rfl (by decide) (by decide) (.get_last [] _ _ rfl))
        (sort empty) (.inl rfl) (Recursive.baseFull (.check_fvar _ _ ⟨rfl,rfl⟩))
        (.abs_skip _ _ _ _ (.snoc [] 0 A (.nil _)) (by decide)) (by decide) ⟨rfl,rfl⟩
    · intro _ h; contradiction
  have second : Admits [.point d,.point w] (publishPoint B d) := by
    apply Admits.point first
    · intro c hc prev hp old ho
      obtain rfl := List.mem_singleton.mp hp
      obtain rfl := List.mem_singleton.mp hc
      obtain rfl := List.mem_singleton.mp ho
      change ConLeche.Name.str .anonymous "Alias" ≠ .str .anonymous "outParam"
      decide
    apply PointStep.admit (u := .succ (.param 0))
    · rintro u t q (h | ⟨he,_⟩)
      · exact h.elim
      · contradiction
    · intro h
      exact (of_decide_eq_false (by dsimp only [d]; decide : decide (d.name ∈ Reserved.protectedNames) = false) h).elim
    · exact ⟨rfl,rfl,by decide⟩
    · exact formation B
    · intro v hv
      obtain rfl : v = .const 0 [.param 0] := (Option.some.inj hv).symm
      have inst : LInstS A [.param 0] A :=
        .linsts_sort _ _ _ rfl (.linstls_param _ _ _ (.lget_last [] _ _ rfl))
      exact ⟨⟨rfl,rfl,by decide⟩,w.type,Recursive.baseFull
        (.check_const 0 1 0 _ w.type _ rfl (.inr ⟨rfl,rfl,rfl⟩)
          (.linsts_pi _ _ _ _ _ rfl inst inst) ⟨rfl,rfl⟩),.inl rfl⟩
    · intro _ h; contradiction
  refine ⟨_,⟨_,second⟩,rfl,rfl,rfl,?_,0,.inr ⟨rfl,rfl⟩⟩
  intro later p prior layout ax
  have mem : Declaration.point p ∈ [Declaration.point d,Declaration.point w] := by
    change [Declaration.point d,Declaration.point w] = _ at layout
    rw [layout]
    exact List.mem_append_right _ (.head _)
  simp at mem
  rcases mem with rfl | rfl <;> contradiction

theorem protectedPointWitness (V : Type _) [ConLeche.SetTheory V] (k : ConLeche.Name)
    (supported : k ∈ [ConLeche.Name.str .anonymous "optParam", .str .anonymous "outParam",
      .str .anonymous "semiOutParam", ConLeche.eagerReduceName]) :
    ∃ (w : Point) (Γ : Families.Context) (h : Admitted Γ),
      let alias : Point := ⟨1,.str .anonymous "Alias",1,w.type,.definition (.const 0 [.param 0])⟩
      h.declarations = [.point alias,.point w] ∧ w.index = 0 ∧ w.name = k ∧ w.universes = 1 ∧
      canonical h.declarations 0 = some k ∧ Γ.1.eagerReduce 0 = decide (k = ConLeche.eagerReduceName) ∧
      Realizers V h.declarations (fun _ _ => ConLeche.SetTheory.empty) ∧
      ∃ q, Γ.1.constValue 1 (.const 0 [.param 0]) q := ProtectedPoints.witness V k supported

theorem quotientWitness (V : Type _) [ConLeche.SetTheory V] :
    let decl (i : Nat) (k : Core.Admission.QuotientPackage.Part) : QuotientEntry := ⟨i,k,0,1,2⟩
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
