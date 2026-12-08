/- `outParam` at slot 81: the transparent definition `fun α => α` over `Sort u`. -/
import Proof.TermAdmission.NatLtWitness

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace VLean.TermAdmission.NatWitnessOutParam
open Core Core.Admission Core.Families CoreSoundness
open Core.Recursive (baseFull)
open Core.Families.Example (plug plugCorrect appCheck piCheck bind agrees)
open EqualityElimination (lamCheck)

def opName : ConLeche.Name := .str .anonymous "outParam"
private abbrev u : Level := .param 0
def opType : Expr := .pi (.sort u) (.sort u)
def opValue : Expr := .lam (.sort u) (.bvar 0)
def opPoint : Point := ⟨81,opName,1,opType,.definition opValue⟩

theorem formed {G : Context} : HasSort G opType (.succ u) := by
  have s : Core.Check G.1 G.2 (.sort u) (.sort (.succ u)) := baseFull (.check_sort _ ⟨rfl,rfl⟩)
  exact ⟨_,piCheck (Γ := G) (A := .sort u) (B := .sort u) s s (by familyImaxFact) rfl,.inl rfl⟩


theorem checked {G : Context} : Core.Check G.1 G.2 opValue opType :=
  lamCheck (Γ := G) (D := .sort u) (b := .bvar 0) (T := .sort u) (d := 0) (l := .succ u)
    (baseFull (.check_sort _ ⟨rfl,rfl⟩)) (baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)) (by decide) ⟨rfl,rfl⟩
    (by simp [agrees,Example.bind]) (by decide)

theorem step {G : Context} {auth : Point → Prop} (fresh : Fresh G 81) (matched : auth opPoint) :
    PointStep auth G opPoint (publishPoint G opPoint) := by
  refine .admit fresh matched ⟨rfl,rfl,by decide⟩ _ formed ?_ (fun _ h => nomatch h)
  intro body h
  obtain rfl := Option.some.inj h
  exact ⟨⟨rfl,rfl,by decide⟩,opType,checked,.inl rfl⟩


/-- The wrapper `outParam.{w+2} (Type w)` that the heterogeneous classes put on their result. -/
def outP (w : Level) : Expr := .app (.const 81 [.succ (.succ w)]) (.sort (.succ w))

/-- What the wrapper reads from the history. -/
structure Slots (G : Context) : Prop where
  type : G.1.constType 81 1 opType 0
  value : G.1.constValue 81 opValue 0
  cls : G.1.natOpClass 81 = 0
  elim : G.1.eliminator 81 = false

theorem publishedSlots (G : Context) : Slots (publishPoint G opPoint) :=
  ⟨.inr ⟨rfl,rfl,rfl⟩,.inr ⟨rfl,rfl⟩,rfl,rfl⟩

private theorem opLevels (w : Level) :
    LInstS opValue [.succ (.succ w)] (.lam (.sort (.succ (.succ w))) (.bvar 0)) := by
  repeat' first
  | exact .linsts_skip _ _ rfl rfl
  | exact .lget_last [] _ _ rfl
  | apply LInstS.linsts_lam <;> try rfl
  | apply LInstS.linsts_sort <;> try rfl
  | apply LInstLS.linstls_param

theorem outRed {G : Context} (s : Slots G) (w : Level) :
    Core.Red G.1 G.2 (outP w) (.sort (.succ w)) := by
  have delta : Core.Red G.1 G.2 (.const 81 [.succ (.succ w)]) (.lam (.sort (.succ (.succ w))) (.bvar 0)) :=
    baseFull (.red_delta 81 1 0 _ _ _ _ rfl s.cls s.elim s.value s.type (opLevels w) ⟨rfl,rfl⟩)
  have appl := baseFull (.red_app _ _ (.sort (.succ w)) delta ⟨rfl,rfl⟩)
  have beta : Core.Red G.1 G.2 (.app (.lam (.sort (.succ (.succ w))) (.bvar 0)) (.sort (.succ w))) (.sort (.succ w)) :=
    Recursive.betaChainRow (k := 0) rfl rfl
  exact baseFull (.red_trans _ _ _ appl beta ⟨rfl,rfl⟩)

/-- The stripped parameter type and the wrapped one convert, in both directions. -/
theorem outConv {G : Context} (s : Slots G) (w : Level) :
    Core.DefEq G.1 G.2 (.sort (.succ w)) (outP w) true :=
  baseFull (.defeq_symm _ _ true true
    (baseFull (.defeq_red _ _ _ true true false (outRed s w) (fun h => nomatch h) (fun _ => rfl)
      (fun _ => .shape_other _ _ [] (.spine_head _ (fun _ _ h => nomatch h)) trivial)
      ⟨rfl,rfl,.inr rfl⟩)) ⟨rfl,rfl,.inr rfl⟩)

theorem outConv' {G : Context} (s : Slots G) (w : Level) :
    Core.DefEq G.1 G.2 (outP w) (.sort (.succ w)) false :=
  baseFull (.defeq_red _ _ _ true false false (outRed s w) (fun h => nomatch h) (fun _ => rfl)
    (fun _ => .shape_other _ _ [] (.spine_head _ (fun _ _ h => nomatch h)) trivial)
    ⟨rfl,rfl,.inl rfl⟩)


private theorem opTypeLevels (w : Level) :
    LInstS opType [.succ (.succ w)] (.pi (.sort (.succ (.succ w))) (.sort (.succ (.succ w)))) := by
  repeat' first
  | exact .linsts_skip _ _ rfl rfl
  | exact .lget_last [] _ _ rfl
  | apply LInstS.linsts_pi <;> try rfl
  | apply LInstS.linsts_sort <;> try rfl
  | apply LInstLS.linstls_param

/-- The wrapped sort is a type. -/
theorem outChecked {G : Context} (s : Slots G) (w : Level) :
    Core.Check G.1 G.2 (outP w) (.sort (.succ (.succ w))) := by
  have hc : Core.Check G.1 G.2 (.const 81 [.succ (.succ w)])
      (.pi (.sort (.succ (.succ w))) (.sort (.succ (.succ w)))) :=
    baseFull (.check_const _ _ 0 _ _ _ rfl s.type (opTypeLevels w) ⟨rfl,rfl⟩)
  exact appCheck (Γ := G) (A := .sort (.succ (.succ w))) (B := .sort (.succ (.succ w))) hc
    (baseFull (.check_sort _ ⟨rfl,rfl⟩)) rfl (by simp [Expr.lbr]) ⟨rfl,rfl⟩


theorem Slots.point {G : Context} (s : Slots G) {p : Point} (off : p.index ≠ 81) :
    Slots (publishPoint G p) := by
  refine ⟨.inl s.type,.inl s.value,?_,?_⟩
  · simp only [publishPoint,publish]
    rw [if_neg (Ne.symm off)]
    exact s.cls
  · simp only [publishPoint,publish]
    rw [if_neg (Ne.symm off)]
    exact s.elim

end VLean.TermAdmission.NatWitnessOutParam
