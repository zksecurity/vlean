import Proof.Families.ExampleTyping
import Proof.Families.ExampleLevels
import Spec.TermAdmission.Semantics

set_option autoImplicit false
namespace VLean.TermAdmission.ProtectedPoints
open Core Core.Admission CoreSoundness
open Core.Families.Example (plug plugCorrect agrees bind bindCorrect piCheck)
open CoreSoundness.Recursive (baseFull)

private inductive Form where | unary | optional | eager
private def u := Level.param 0
private def A := Expr.sort u
private def αvar := Expr.fvar 0 A

private def signature : Form → Expr
  | .unary => .pi A A
  | .optional => .pi A (.pi (.bvar 0) A)
  | .eager => .pi A (.pi (.bvar 0) (.bvar 1))

private def body : Form → Expr
  | .unary => .lam A (.bvar 0)
  | .optional => .lam A (.lam (.bvar 0) (.bvar 1))
  | .eager => .lam A (.lam (.bvar 0) (.bvar 0))

private def formerLevel : Form → Level
  | .unary | .optional => .succ u
  | .eager => .imax (.succ u) u

private theorem formed (Γ : Families.Context) (f : Form) :
    Families.HasSort Γ (signature f) (formerLevel f) := by
  have sort : Checked.Check Γ.1 Γ.2 A (.sort (.succ u)) := baseFull (.check_sort _ ⟨rfl,rfl⟩)
  have var : Checked.Check Γ.1 Γ.2 αvar A := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
  refine ⟨_,?_,.inl rfl⟩
  cases f with
  | unary => exact piCheck (Γ := Γ) sort sort (.limax_same _) rfl
  | optional =>
    have off : LOffset u u 0 := .loffset_base _ (fun _ h => nomatch h)
    have inner : Checked.Check Γ.1 Γ.2 (.pi αvar A) (.sort (.succ u)) :=
      piCheck (Γ := Γ) var sort (.limax_pos _ _ _ rfl (.lmax_offset u (.succ u) u 0 1 off (.loffset_succ _ _ _ off))) rfl
    exact piCheck (Γ := Γ) sort inner (.limax_same _) rfl
  | eager =>
    have inner : Checked.Check Γ.1 Γ.2 (.pi αvar αvar) A := piCheck (Γ := Γ) var var (.limax_same _) rfl
    exact piCheck (Γ := Γ) sort inner (by familyImaxFact) rfl

private theorem lamCheck {Γ : Families.Context} {D b T : Expr} {d : Nat} {l : Level}
    (dom : Checked.Check Γ.1 Γ.2 D (.sort l))
    (opened : Checked.Check Γ.1 Γ.2 (plug [.fvar d D] 0 b) T)
    (fresh : (Expr.lam D b).fvb ≤ d) (closed : closedPair (.lam D b) (.pi D (bind d 0 T)))
    (scope : agrees d D T) (bound : (bind d 0 T).fvb ≤ d) :
    Checked.Check Γ.1 Γ.2 (.lam D b) (.pi D (bind d 0 T)) :=
  baseFull (.check_lam _ _ _ _ _ _ _ _ fresh (plugCorrect _ rfl _ _
    (by have h := closed.1; change max D.lbr (b.lbr-1) = 0 at h; simp; omega))
    dom (.inl rfl) opened (bindCorrect _ _ _ _ scope) bound closed)

private theorem checkedBody (Γ : Families.Context) (f : Form) :
    Checked.Check Γ.1 Γ.2 (body f) (signature f) := by
  have sort : Checked.Check Γ.1 Γ.2 A (.sort (.succ u)) := baseFull (.check_sort _ ⟨rfl,rfl⟩)
  have var : Checked.Check Γ.1 Γ.2 αvar A := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
  have arg : Checked.Check Γ.1 Γ.2 (.fvar 1 αvar) αvar := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
  cases f with
  | unary =>
    exact lamCheck (Γ := Γ) (D := A) (b := .bvar 0) (d := 0) sort var
      (by decide) ⟨rfl,rfl⟩ trivial (by decide)
  | optional =>
    have inner := lamCheck (Γ := Γ) (D := αvar) (b := αvar) (d := 1) var var
      (by decide) ⟨rfl,rfl⟩ trivial (by decide)
    exact lamCheck (Γ := Γ) (D := A) (b := .lam (.bvar 0) (.bvar 1)) (d := 0) sort inner
      (by decide) ⟨rfl,rfl⟩ ⟨fun _ => rfl,trivial⟩ (by decide)
  | eager =>
    have inner := lamCheck (Γ := Γ) (D := αvar) (b := .bvar 0) (d := 1) var arg
      (by decide) ⟨rfl,rfl⟩ (fun h => nomatch h) (by decide)
    exact lamCheck (Γ := Γ) (D := A) (b := .lam (.bvar 0) (.bvar 0)) (d := 0) sort inner
      (by decide) ⟨rfl,rfl⟩ ⟨fun _ => rfl,fun _ => rfl⟩ (by decide)

private def wrapper (k : ConLeche.Name) (f : Form) : Point :=
  ⟨0,k,1,signature f,.definition (body f)⟩

private theorem sameLevels (f : Form) : LInstS (signature f) [u] (signature f) := by
  have sort : LInstS A [u] A :=
    .linsts_sort _ _ _ rfl (.linstls_param _ _ _ (.lget_last [] _ _ rfl))
  cases f with
  | unary => exact .linsts_pi _ _ _ _ _ rfl sort sort
  | optional => exact .linsts_pi _ _ _ _ _ rfl sort (.linsts_pi _ _ _ _ _ rfl (.linsts_skip _ _ rfl rfl) sort)
  | eager => exact .linsts_pi _ _ _ _ _ rfl sort (.linsts_skip _ _ rfl rfl)

theorem witness (V : Type _) [ConLeche.SetTheory V] (k : ConLeche.Name)
    (supported : k ∈ [ConLeche.Name.str .anonymous "optParam", .str .anonymous "outParam",
      .str .anonymous "semiOutParam", ConLeche.eagerReduceName]) :
    ∃ (w : Point) (Γ : Families.Context) (h : Admitted Γ),
      let alias : Point := ⟨1,.str .anonymous "Alias",1,w.type,.definition (.const 0 [.param 0])⟩
      h.declarations = [.point alias,.point w] ∧ w.index = 0 ∧ w.name = k ∧ w.universes = 1 ∧
      canonical h.declarations 0 = some k ∧ Γ.1.eagerReduce 0 = decide (k = ConLeche.eagerReduceName) ∧
      Realizers V h.declarations (fun _ _ => ConLeche.SetTheory.empty) ∧
      ∃ q, Γ.1.constValue 1 (.const 0 [.param 0]) q := by
  obtain ⟨f,matchKey,distinct⟩ : ∃ f : Form,
      Reserved.pointMatches (canonical []) (wrapper k f) = true ∧ ConLeche.Name.str .anonymous "Alias" ≠ k := by
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at supported
    rcases supported with rfl | rfl | rfl | rfl
    · exact ⟨.optional,rfl,by decide⟩
    · exact ⟨.unary,rfl,by decide⟩
    · exact ⟨.unary,rfl,by decide⟩
    · exact ⟨.eager,rfl,by decide⟩
  let w := wrapper k f
  let d : Point := ⟨1,.str .anonymous "Alias",1,w.type,.definition (.const 0 [u])⟩
  let B := publishPoint empty w
  have typeClosed : Families.Closed 1 (signature f) := by cases f <;> exact ⟨rfl,rfl,by decide⟩
  have first : Admits [.point w] B := by
    apply Admits.point .empty
    · simp [NewNames]
    apply PointStep.admit (u := formerLevel f)
    · exact fun _ _ _ h => h.elim
    · exact fun _ => matchKey
    · exact typeClosed
    · exact formed empty f
    · intro v hv
      obtain rfl : v = body f := (Option.some.inj hv).symm
      exact ⟨by change Families.Closed 1 (body f); cases f <;> exact ⟨rfl,rfl,by decide⟩,_,checkedBody empty f,.inl rfl⟩
    · intro _ h; contradiction
  have second : Admits [.point d,.point w] (publishPoint B d) := by
    apply Admits.point first
    · simpa [NewNames,Declaration.constants,d,w,wrapper] using distinct
    apply PointStep.admit (u := formerLevel f)
    · rintro _ _ _ (h | ⟨he,_⟩)
      · exact h.elim
      · contradiction
    · exact fun h => (of_decide_eq_false (by decide : decide (.str .anonymous "Alias" ∈ Reserved.protectedNames) = false) h).elim
    · exact typeClosed
    · exact formed B f
    · intro v hv
      obtain rfl : v = Expr.const 0 [u] := (Option.some.inj hv).symm
      exact ⟨⟨rfl,rfl,(by decide : exprLpb (.const 0 [u]) ≤ 1)⟩,w.type,baseFull (.check_const 0 1 0 _ w.type _ rfl
        (.inr ⟨rfl,rfl,rfl⟩) (sameLevels f) ⟨rfl,typeClosed.2.1⟩),.inl rfl⟩
    · intro _ h; contradiction
  refine ⟨w,_,⟨_,second⟩,rfl,rfl,rfl,rfl,?_,?_,?_,0,.inr ⟨rfl,rfl⟩⟩
  · change (if Reserved.pointMatches (canonical []) w then some k else none) = some k
    simp [show Reserved.pointMatches (canonical []) w = true from matchKey]
  · change (k == ConLeche.eagerReduceName) = decide (k = ConLeche.eagerReduceName)
    by_cases h : k = ConLeche.eagerReduceName <;> simp [h]
  intro later p prior layout ax
  have mem : Declaration.point p ∈ [Declaration.point d,Declaration.point w] := by
    change [Declaration.point d,Declaration.point w] = _ at layout
    rw [layout]
    exact List.mem_append_right _ (.head _)
  simp at mem
  rcases mem with rfl | rfl <;> contradiction

end VLean.TermAdmission.ProtectedPoints
