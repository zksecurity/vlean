import ConLeche.Model.Inductives.BlockCtors

set_option autoImplicit false
namespace VLean.TermAdmission
open ConLeche.Model ConLeche.Sem

theorem blockDatumLevels {V : Type _} [ConLeche.SetTheory V] (M : ConLeche.Name → List Nat → V)
    (p : ConLeche.BlockShape) (isorts : List (List ConLeche.Level))
    (formed : ∀ c, c < p.k → (blkMem p c).cvT.type.allLevelParamsDefined p.lps = true)
    (constructors : ∀ c, c < p.k → ∀ j, j < (blkMem p c).ctors.length →
      (blkCtor p c j).1.type.allLevelParamsDefined p.lps = true)
    (res : p.resSort.allParamsDefined p.lps = true) :
    (BlockData.ofRun M p isorts).LvLocal := by
  have crests (c j : Nat) : (blkCrest p c j).allLevelParamsDefined p.lps = true := by
    have raw : (blkCtor p c j).1.type.allLevelParamsDefined p.lps = true := by
      by_cases h : c < p.k ∧ j < (blkMem p c).ctors.length
      · exact constructors c h.1 j h.2
      · rw [blkCtor_out h]; rfl
    unfold blkCrest
    cases h : ConLeche.nestCanonCrest .. with
    | none => rfl
    | some a => exact nestCanonCrest_allLevelParamsDefined raw h
  refine ofStored_lvLocal (fun _ _ h => ConLeche.Level.eval_ext res h) (ofRun_u_local p isorts) ?_ crests ?_
  · intro c
    by_cases hc : c < p.k
    · exact formed c hc
    · unfold blkMem
      rw [List.getD_eq_getElem?_getD,List.getElem?_eq_none (Nat.le_of_not_lt hc)]; rfl
  · intro c j a ha
    exact ConLeche.allLevelParamsDefined_getAppArgs (piBody_allLevelParamsDefined _ (crests c j)) a ha

end VLean.TermAdmission
