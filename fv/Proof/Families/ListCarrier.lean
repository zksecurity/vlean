import Proof.Families.ListExample
import Proof.Families.RecursiveFieldAccess
import Proof.Families.SingleBlock

set_option autoImplicit false
namespace VLean.Core.Families.Example.ListFamily
open CoreSoundness ConLeche.Model ConLeche.Sem ConLeche.SetModel ConLeche.SetTheory ConLeche.SetTheory.Tower

/-- The parameterized List datum uses its declared Pi former. -/
def shape : ConLeche.BlockShape := singleBlock block member names
  (member.former.translate names (familyFormals 1)).type (.succ (.param (.num .anonymous 0)))

private def parameterHole : ConLeche.Expr := .fvar 0 (.sort .zero)
private def familyHole : ConLeche.Expr := .fvar 1 (.sort .zero)

theorem nilCrest : blkCrest shape 0 0 = familyHole := by rfl

theorem consCrest : blkCrest shape 0 1 =
    .forallE parameterHole (.forallE familyHole familyHole) := by rfl

theorem resultIndices (j : Fin 2) : blkIdxArgs shape 0 j = [] := by
  rcases j with ⟨j,hj⟩
  have cases : j = 0 ∨ j = 1 := by omega
  rcases cases with rfl | rfl <;> rfl

variable {V : Type _} [ConLeche.SetTheory V]

private noncomputable def consView (A : V) : FibreTele V 2 :=
  .ordinary A (fun _ => .recursive 0 (unitAt 0) fun _ => .nil)

theorem fieldsAtNil (M : ConLeche.Name → List Nat → V) (φ : ConLeche.Name → Nat) (ps : List V) (X : Nat → V) :
    (BlockData.ofRun M shape [[]]).fields φ 0 0 ps
      ((BlockData.ofRun M shape [[]]).toLfp.holes φ ps X) = TeleS.nil := rfl

theorem fieldsAtCons (M : ConLeche.Name → List Nat → V) (φ : ConLeche.Name → Nat) (A : V) (X : Nat → V) :
    (BlockData.ofRun M shape [[]]).fields φ 0 1 [A]
      ((BlockData.ofRun M shape [[]]).toLfp.holes φ [A] X) = (consView A).realize X := by
  change evalTele M φ (crestVal [A] ((BlockData.ofRun M shape [[]]).toLfp.holes φ [A] X)) 2 ConLeche.ρ₀
    (blkCrest shape 0 1) = _
  rw [consCrest]
  simp only [parameterHole,familyHole,evalTele,eval_fvar]
  have head : crestVal [A] ((BlockData.ofRun M shape [[]]).toLfp.holes φ [A] X) 0 = A := rfl
  have recursive : crestVal [A] ((BlockData.ofRun M shape [[]]).toLfp.holes φ [A] X) 1 = app (X 0) (unitAt 0) := by
    change (BlockData.ofRun M shape [[]]).toLfp.holeVal φ [A] X 0 = _
    rfl
  rw [head,recursive]
  rfl

private noncomputable def views (M : ConLeche.Name → List Nat → V) (A : V) (c j : Nat) :
    FibreTele V ((BlockData.ofRun M shape [[]]).nF c j) := by
  cases c with
  | zero =>
    cases j with
    | zero => exact .nil
    | succ j =>
      cases j with
      | zero => exact consView A
      | succ j => exact .nil
  | succ c => exact .nil

/-- The List operator needs only the recursive tail of a cons node.
The ordinary head can depend on the chosen parameter type. -/
theorem accessible (M : ConLeche.Name → List Nat → V) (φ : ConLeche.Name → Nat) (A : V) :
    let D := (BlockData.ofRun M shape [[]]).toLfp
    ∃ B, (D.w φ ≠ 0 → B ∈ˢ (tg (D.w φ) : V)) ∧ D.FitAcc φ [A] B := by
  let d := BlockData.ofRun M shape [[]]
  apply firstOrderFitAcc d.toLfp φ [A] (views M A)
  · intro X sized c hc j hj
    have zero : c = 0 := by change c < 1 at hc; omega
    subst c
    have ctors : j = 0 ∨ j = 1 := by change j < 2 at hj; omega
    rcases ctors with rfl | rfl
    · trivial
    · change ∀ x, x ∈ˢ A → _
      intro x _
      refine ⟨Nat.zero_lt_succ _,?_,fun _ _ => trivial⟩
      change (unitAt 0 : V) ∈ˢ towerSet 0 TeleS.nil
      rw [towerSet_nil]
      exact unitAt_mem_unitSetAt _
  · intro X sized c hc j hj xs
    have zero : c = 0 := by change c < 1 at hc; omega
    subst c
    have ctors : j = 0 ∨ j = 1 := by change j < 2 at hj; omega
    rcases ctors with rfl | rfl
    · rfl
    · change FitsS ((BlockData.ofRun M shape [[]]).fields φ 0 1 [A]
        ((BlockData.ofRun M shape [[]]).toLfp.holes φ [A] X)) xs ↔
        FitsS ((consView A).realize X) xs
      rw [fieldsAtCons]
      rfl
  · intro X Y _ _ c hc j hj xs
    have zero : c = 0 := by change c < 1 at hc; omega
    subst c
    have ctors : j = 0 ∨ j = 1 := by change j < 2 at hj; omega
    rcases ctors with rfl | rfl <;> rfl

theorem fieldsSmall (M : ConLeche.Name → List Nat → V) (φ : ConLeche.Name → Nat) (A : V)
    (param : FitsS ((BlockData.ofRun M shape [[]]).params φ) [A]) :
    let d := BlockData.ofRun M shape [[]]
    ∀ X, InTupleSpace (d.w φ) d.toLfp.N (d.toLfp.idx φ [A]) X →
      ∀ c, c < d.k → ∀ j, j < d.nctors c → TeleIn (d.w φ) (d.fields φ c j [A] (d.toLfp.holes φ [A] X)) := by
  intro d X sized c hc j hj
  have zero : c = 0 := by change c < 1 at hc; omega
  subst c
  have ctors : j = 0 ∨ j = 1 := by change j < 2 at hj; omega
  rcases ctors with rfl | rfl
  · trivial
  · change TeleIn (d.w φ) ((BlockData.ofRun M shape [[]]).fields φ 0 1 [A]
      ((BlockData.ofRun M shape [[]]).toLfp.holes φ [A] X))
    rw [fieldsAtCons]
    change A ∈ˢ univ (d.w φ) ∧ ∀ x, x ∈ˢ A →
      app (X 0) (unitAt 0) ∈ˢ univ (d.w φ) ∧ ∀ y : V, y ∈ˢ app (X 0) (unitAt 0) → True
    refine ⟨param.1,fun _ _ => ⟨?_,fun _ _ => trivial⟩⟩
    apply famSpace_app_univ (sized 0 (Nat.zero_lt_succ _))
    change (unitAt 0 : V) ∈ˢ towerSet 0 TeleS.nil
    rw [towerSet_nil]
    exact unitAt_mem_unitSetAt _

/-- The accessibility and field bounds justify the actual List constructor
injections in the least fixed point. -/
theorem injectionMember (M : ConLeche.Name → List Nat → V) (φ : ConLeche.Name → Nat) (A : V)
    (param : FitsS ((BlockData.ofRun M shape [[]]).params φ) [A]) {j : Nat} {fs : List V}
    (fit : let D := (BlockData.ofRun M shape [[]]).toLfp
      D.HFits φ [A] (D.carrier φ [A]) (unitAt 0) 0 j fs) :
    let d := BlockData.ofRun M shape [[]]
    blockInj (d.w φ) j fs ∈ˢ app (d.toLfp.carrier φ [A] 0) (unitAt 0) := by
  let d := BlockData.ofRun M shape [[]]
  apply d.carrier_inj_mem ?_ ?_ param (Nat.zero_lt_succ _) ?_ fit
  · intro ψ ps hp
    have len : ps.length = 1 := hp.length_eq
    obtain ⟨B,rfl⟩ : ∃ B, ps = [B] := by
      cases ps with
      | nil => contradiction
      | cons B rest =>
        have empty : rest = [] := List.length_eq_zero_iff.mp (by simpa using len)
        exact ⟨B,by rw [empty]⟩
    exact accessible M ψ B
  · intro ψ ps hp _ X hX c hc j hj
    have len : ps.length = 1 := hp.length_eq
    obtain ⟨B,rfl⟩ : ∃ B, ps = [B] := by
      cases ps with
      | nil => contradiction
      | cons B rest =>
        have empty : rest = [] := List.length_eq_zero_iff.mp (by simpa using len)
        exact ⟨B,by rw [empty]⟩
    exact fieldsSmall M ψ B hp X hX c hc j hj
  · change (unitAt 0 : V) ∈ˢ towerSet 0 TeleS.nil
    rw [towerSet_nil]
    exact unitAt_mem_unitSetAt _

end VLean.Core.Families.Example.ListFamily
