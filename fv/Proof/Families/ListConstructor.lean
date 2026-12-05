import Proof.Families.ListCarrier
import Proof.Families.DatumLevels

set_option autoImplicit false
namespace VLean.Core.Families.Example.ListFamily
open CoreSoundness ConLeche.Model ConLeche.Sem ConLeche.SetModel ConLeche.SetTheory ConLeche.SetTheory.Tower

variable {V : Type _} [ConLeche.SetTheory V]

private theorem parametersSingleton {M : ConLeche.Name → List Nat → V} {φ : ConLeche.Name → Nat} {ps : List V}
    (fit : FitsS ((BlockData.ofRun M shape [[]]).params φ) ps) : ∃ A, ps = [A] := by
  have len : ps.length = 1 := fit.length_eq
  cases ps with
  | nil => contradiction
  | cons A rest =>
    have empty : rest = [] := List.length_eq_zero_iff.mp (by simpa using len)
    exact ⟨A,by rw [empty]⟩

/-- The two constructor leaves inhabit their semantic declaration types
using List's actual accessibility proof and its checked field bounds. -/
theorem constructorLeaf (M : ConLeche.Name → List Nat → V) (j : Fin 2) (vs : List Nat) :
    let d := BlockData.ofRun M shape [[]]
    let φ := ConLeche.Level.assign d.lps vs
    d.ctorLeaf 0 j vs ∈ˢ piTele (d.params φ) fun ps =>
      piTele (d.fields φ 0 j ps (d.toLfp.holes φ ps (d.toLfp.carrier φ ps))) fun fs =>
        app (d.toLfp.carrier φ ps 0) (ptAt (d.u 0 φ)
          (mkTower (d.resIdx φ 0 j ps (d.toLfp.holes φ ps (d.toLfp.carrier φ ps)) fs))) := by
  let d := BlockData.ofRun M shape [[]]
  apply ofStored_ctorLeaf_mem (d := d) (Nat.zero_lt_succ _) j.isLt
  · intro φ ps _ c hc
    have zero : c = 0 := by change c < 1 at hc; omega
    subst c
    trivial
  · intro φ ps fit
    obtain ⟨A,rfl⟩ := parametersSingleton fit
    exact accessible M φ A
  · intro φ ps _ c hc k hk fs _
    have zero : c = 0 := by change c < 1 at hc; omega
    subst c
    have yes : k < 2 := hk
    have empty := resultIndices ⟨k,yes⟩
    change FitsS TeleS.nil ((blkIdxArgs shape 0 k).map _)
    rw [empty]
    trivial
  · intro φ ps fit _ X sized c hc k hk
    obtain ⟨A,rfl⟩ := parametersSingleton fit
    exact fieldsSmall M φ A fit X sized c hc k hk

theorem localLevels (M : ConLeche.Name → List Nat → V) : (BlockData.ofRun M shape [[]]).LvLocal := by
  apply VLean.TermAdmission.blockDatumLevels M shape [[]]
  · intro c hc
    have zero : c = 0 := by change c < 1 at hc; omega
    subst c
    decide
  · intro c hc j hj
    have zero : c = 0 := by change c < 1 at hc; omega
    subst c
    have cases : j = 0 ∨ j = 1 := by change j < 2 at hj; omega
    rcases cases with rfl | rfl <;> decide
  · decide

theorem constructorTypeValue {E : ConLeche.Env} (M M' : ConLeche.Name → List Nat → V)
    (agree : AgreeOff E shape.memberNames M M')
    (former : M' ConLeche.listName = (BlockData.ofRun M shape [[]]).formerLeaf 0)
    (j : Fin 2) (φ : ConLeche.Name → Nat) :
    let d := BlockData.ofRun M shape [[]]
    evalS M' φ (blkCtor shape 0 j).1.type =
      piTele (d.params φ) fun ps =>
        piTele (d.fields φ 0 j ps (d.toLfp.holes φ ps (d.toLfp.carrier φ ps))) fun fs =>
          app (d.toLfp.carrier φ ps 0) (ptAt (d.u 0 φ)
            (mkTower (d.resIdx φ 0 j ps (d.toLfp.holes φ ps (d.toLfp.carrier φ ps)) fs))) := by
  let d := BlockData.ofRun M shape [[]]
  apply ofStored_ctorType_eval (M₀ := M) (M := M') (names := shape.memberNames)
    (lps := shape.lps) (k := shape.k) (nP := shape.nP) (resSort := shape.resSort)
    (nIdx := fun c => (blkMem shape c).nIdx) (formerTy := fun c => (blkMem shape c).cvT.type)
    (u := fun c ψ => idxUniv (restrictLv shape.lps ψ) ([[]].getD c []))
    (nctors := fun c => (blkMem shape c).ctors.length) (ctorName := fun c j => (blkCtor shape c j).1.name)
    (nF := fun c j => (blkCtor shape c j).2) (crest := blkCrest shape) (idxArgs := blkIdxArgs shape)
    agree (localLevels M) rfl (fun c hc => by
      have zero : c = 0 := by change c < 1 at hc; omega
      subst c
      exact congrFun former _) (Nat.zero_lt_succ _) (c := 0) (j := j)
  all_goals try
    (rcases j with ⟨j,hj⟩
     have split : j = 0 ∨ j = 1 := by omega
     rcases split with rfl | rfl
     all_goals first | rfl | exact TeleEq.refl _ | simp [resultIndices])
  all_goals try
    (intro a ha
     change a ∈ ([] : List ConLeche.Expr) at ha
     contradiction)
  all_goals
    intro ps _ fs _
    change FitsS TeleS.nil []
    trivial


theorem constructorTyped {E : ConLeche.Env} (M M' : ConLeche.Name → List Nat → V)
    (agree : AgreeOff E shape.memberNames M M')
    (former : M' ConLeche.listName = (BlockData.ofRun M shape [[]]).formerLeaf 0)
    (j : Fin 2) (vs : List Nat) :
    let d := BlockData.ofRun M shape [[]]
    d.ctorLeaf 0 j vs ∈ˢ evalS M' (ConLeche.Level.assign d.lps vs) (blkCtor shape 0 j).1.type := by
  dsimp only
  rw [constructorTypeValue M M' agree former j]
  exact constructorLeaf M j vs

end VLean.Core.Families.Example.ListFamily
