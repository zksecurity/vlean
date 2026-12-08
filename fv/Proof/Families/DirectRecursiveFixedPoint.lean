import Proof.Families.DirectRecursiveRows

set_option autoImplicit false
namespace VLean.Core.Families
open CoreSoundness ConLeche.Model ConLeche.Sem ConLeche.SetModel ConLeche.SetTheory ConLeche.SetTheory.Tower

variable {V : Type _} [ConLeche.SetTheory V]

/-- Every part of the direct carrier clause follows from the singleton
index space and the constructor readouts. In particular, the domain
bound and accessibility hold at each candidate, not just at the lfp. -/
theorem directFixedPointInputs {b : Block} {member : Member} (n : Names) (l : Level)
    (np : b.numParams = 0) (ni : member.numIndices = 0)
    {EF : ConLeche.Env} (M₀ MF : ConLeche.Name → List Nat → V)
    (flags : Nat → Bool)
    (rows : ∀ j : Fin member.ctors.length, DirectRecursiveRow (directBlock b member n l) j EF M₀ MF (flags j)) :
    let p := directBlock b member n l
    let d := BlockData.ofRun M₀ p [[]]
    let D := d.toLfp
    (∀ φ ps, FitsS (D.params φ) ps → ∀ c, c < D.k → TeleIn (D.u c φ) (D.ids c φ ps)) ∧
    (∀ φ ps, FitsS (D.params φ) ps → ∃ A, (D.w φ ≠ 0 → A ∈ˢ (tg (D.w φ) : V)) ∧ D.FitAcc φ ps A) ∧
    (∀ φ ps, FitsS (D.params φ) ps → ∀ c, c < D.k → ∀ j, j < D.nctors c → ∀ hs fs,
        FitsS (D.ids c φ ps) (D.resIdx φ c j ps hs fs)) ∧
    ∀ φ ps, FitsS (D.params φ) ps → D.w φ ≠ 0 → ∀ X, InTupleSpace (D.w φ) D.N (D.idx φ ps) X →
      ∀ c, c < D.k → ∀ j, j < D.nctors c → TeleIn (D.w φ) (D.fields φ c j ps (D.holes φ ps X)) := by
  intro p d D
  have one : D.k = 1 := rfl
  have none : D.nIdx 0 = 0 := ni
  have noParams : D.nP = 0 := np
  have ctors : D.nctors 0 = member.ctors.length := by
    change (blkMem p 0).ctors.length = _
    simp [p,directBlock,singleBlock,blkMem,List.getD]
  have atZero (c : Nat) (hc : c < D.k) : c = 0 := by omega
  have result (φ ps hs fs) (j : Fin member.ctors.length) : D.resIdx φ 0 j ps hs fs = [] := by
    change (blkIdxArgs p 0 j).map _ = _
    rw [(rows j).res]; rfl
  have noDom (φ ps) : TeleIn (D.u 0 φ) (D.ids 0 φ ps) := by
    suffices ∀ (k : Nat) (T : TeleS V k), k = 0 → TeleIn (D.u 0 φ) T from this _ _ none
    intro k T h
    subst k
    rw [TeleS.eq_nil T]
    trivial
  refine ⟨?_,?_,?_,?_⟩
  · intro φ ps _ c hc
    obtain rfl := atZero c hc
    exact noDom φ ps
  · intro φ ps hp
    obtain rfl := List.length_eq_zero_iff.mp (hp.length_eq.trans noParams)
    let view (j : Nat) := if hj : j < member.ctors.length then (rows ⟨j,hj⟩).view φ else .nullary
    let root : V := unitAt (D.u 0 φ)
    have rootIn : root ∈ˢ D.idx φ [] 0 := (directEmptyIndex D φ [] (D.carrier φ []) none).1
    obtain ⟨A,bound,acc⟩ := directFitAccessible D φ [] rfl none root rootIn view (by
      intro X _ j hj fs
      have valid : j < member.ctors.length := ctors ▸ hj
      rw [show view j = (rows ⟨j,valid⟩).view φ from dif_pos valid]
      exact (rows ⟨j,valid⟩).fit φ X fs) (by
        intro X _ j hj fs
        have eq := result φ [] (D.holes φ [] X) fs ⟨j,ctors ▸ hj⟩
        rw [eq]; rfl)
    exact ⟨A,fun _ => bound,acc⟩
  · intro φ ps _ c hc j hj hs fs
    obtain rfl := atZero c hc
    rw [result φ ps hs fs ⟨j,ctors ▸ hj⟩]
    exact FitsS_nil_of_len_zero _ none
  · intro φ ps hp nz X hx c hc j hj
    obtain rfl := atZero c hc
    obtain rfl := List.length_eq_zero_iff.mp (hp.length_eq.trans noParams)
    exact (rows ⟨j,ctors ▸ hj⟩).small φ nz X hx

end VLean.Core.Families
