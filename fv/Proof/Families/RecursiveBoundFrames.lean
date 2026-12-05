import ConLeche.Model.Inductives.NestPosAcc

set_option autoImplicit false
namespace VLean.Core.Families
open ConLeche.Model ConLeche.Sem ConLeche.SetModel ConLeche.SetTheory ConLeche.SetTheory.Tower

/-- Bounds may read every level except member holes and recursive
preceding fields. Unfilled positions agree automatically at blockFrame. -/
def RecursiveBoundLevels (numParams holes : Nat) (ordinary : Nat → Bool) (position level : Nat) : Prop :=
  ¬ (numParams ≤ level ∧ level < numParams+holes) ∧
    ∀ i, i < position → ordinary i = false → level ≠ numParams+holes+i

variable {V : Type _} [ConLeche.SetTheory V]

/-- Unlike a global scoping restriction, this agreement also allows reads
of unfilled frame positions: they have the same empty value on both sides. -/
theorem recursiveBoundAgree {numParams holes : Nat} {ordinary : Nat → Bool} {position : Nat}
    {reading : (Nat → V) → V}
    (invariant : InvOnF (RecursiveBoundLevels numParams holes ordinary position) reading)
    (params prior prior' hs hs' : List V) (count : prior.length = position)
    (same : TAgr ordinary prior prior') :
    reading (blockFrame numParams holes params hs prior) =
      reading (blockFrame numParams holes params hs' prior') := by
  apply invariant
  intro i allowed
  unfold blockFrame
  by_cases parameter : i < numParams
  · simp only [parameter,ite_true]
  · have noHole : ¬ i < numParams+holes := fun h => allowed.1 ⟨by omega,h⟩
    simp only [parameter,noHole,ite_false]
    by_cases earlier : i-(numParams+holes) < position
    · have ordinaryAt : ordinary (i-(numParams+holes)) = true := by
        cases bit : ordinary (i-(numParams+holes)) with
        | true => rfl
        | false => exact False.elim (allowed.2 _ earlier bit (by omega))
      exact same.2 _ (by omega) ordinaryAt
    · have later : prior'.length = position := same.1.symm.trans count
      rw [List.getD_eq_getElem?_getD,List.getD_eq_getElem?_getD,
        List.getElem?_eq_none (by omega),List.getElem?_eq_none (by omega)]

/-- The accessibility producer needs only agreement on filled frame
positions. Recursive separation supplies this weaker invariant directly,
without a separate scope theorem for every selected reduct. -/
theorem fitAccOfRecursiveFrames (D : LfpDatum V) {φ : ConLeche.Name → Nat} {params : List V}
    (members : D.k ≤ D.N)
    (Dom : Nat → Nat → Nat → (Nat → V) → V)
    (read : ∀ c, c < D.N → ∀ j, j < D.nctors c → ∀ X,
      InTupleSpace (D.w φ) D.N (D.idx φ params) X →
      TeleEq (D.fields φ c j params (D.holes φ params X))
        (teleOfDom (fun l prior hs => Dom c j l (blockFrame D.nP D.k params hs prior))
          (D.holes φ params X) 0 (D.nF c j) []))
    (ordinary : Nat → Nat → Nat → Bool) (bound : Nat → Nat → Nat → (Nat → V) → V)
    (boundInvariant : ∀ c, c < D.N → ∀ j, j < D.nctors c → ∀ l,
      InvOnF (RecursiveBoundLevels D.nP D.k (ordinary c j) l) (bound c j l))
    (domainInvariant : ∀ c, c < D.N → ∀ j, j < D.nctors c → ∀ l, ordinary c j l = true →
      InvOnF (RecursiveBoundLevels D.nP D.k (ordinary c j) l) (Dom c j l))
    {Q : Nat → Nat → Prop}
    (targets : ∀ i n, Q i n → D.nP ≤ i ∧ i < D.nP+D.k ∧ D.MemberQ (i-D.nP) n)
    (fields : ∀ c, c < D.N → ∀ j, j < D.nctors c →
      TeleAccF (D.w φ) (bound c j) Q (Dom c j) (D.nP+D.k) 0 (D.nF c j)
        (liftRel D.nP D.k params [] (D.accRel φ params)))
    (result : ∀ c, c < D.N → ∀ j, j < D.nctors c → ∀ X Y,
      InTupleSpace (D.w φ) D.N (D.idx φ params) X →
      InTupleSpace (D.w φ) D.N (D.idx φ params) Y → ∀ fs,
      FitsS (D.fields φ c j params (D.holes φ params X)) fs →
      FitsS (D.fields φ c j params (D.holes φ params Y)) fs →
      D.resIdx φ c j params (D.holes φ params X) fs = D.resIdx φ c j params (D.holes φ params Y) fs) :
    ∃ B, SmallAt (D.w φ) B ∧ D.FitAcc φ params B := by
  apply D.fitAcc_holes members
    (fun c j l prior hs => Dom c j l (blockFrame D.nP D.k params hs prior)) read ordinary
    (fun c j l prior hs => bound c j l (blockFrame D.nP D.k params hs prior))
  · intro c hc j hj l prior prior' hs hs' count same
    exact recursiveBoundAgree (boundInvariant c hc j hj l) params prior prior' hs hs' count same
  · intro c hc j hj l ordinaryAt prior prior' hs hs' count same
    exact recursiveBoundAgree (domainInvariant c hc j hj l ordinaryAt) params prior prior' hs hs' count same
  · intro c hc j hj
    exact teleAccS_of_teleAccF targets 0 (D.nF c j) [] _ rfl (fields c hc j hj)
  · exact result

end VLean.Core.Families
