import Proof.Families.ListCarrier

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

end VLean.Core.Families.Example.ListFamily
