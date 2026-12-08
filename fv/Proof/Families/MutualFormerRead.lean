import Proof.Families.MutualNormalization

set_option autoImplicit false
namespace VLean.Core.Families
open CoreSoundness Locality VLean.TermAdmission ConLeche.Model ConLeche.Sem
open ConLeche.SetModel ConLeche.SetTheory ConLeche.SetTheory.Tower

variable {V : Type _} [ConLeche.SetTheory V]

/-- Read a normalized former in the datum built from a block shape. -/
theorem ofRunFormerRead (M : ConLeche.Name → List Nat → V) (p : ConLeche.BlockShape)
    (isorts : List (List ConLeche.Level)) (c : Nat) (u : ConLeche.Level)
    (strip : ((blkMem p c).cvT.type.stripPis (p.nP + (blkMem p c).nIdx)).isSome = true)
    (body : piBody (p.nP + (blkMem p c).nIdx) (blkMem p c).cvT.type = .sort u)
    (same : ∀ φ, u.eval φ = p.resSort.eval φ) (φ : ConLeche.Name → Nat) :
    let d := BlockData.ofRun M p isorts
    evalS M φ (blkMem p c).cvT.type =
      piTele (d.pars c φ) (fun ps => piTele (d.ids c φ ps) (fun _ => univ (d.w φ))) := by
  exact ofStored_former_eval (M₀ := M) (names := p.memberNames) (lps := p.lps) (k := p.k)
    (nP := p.nP) (resSort := p.resSort) (nIdx := fun j => (blkMem p j).nIdx)
    (formerTy := fun j => (blkMem p j).cvT.type)
    (u := fun j ψ => idxUniv (restrictLv p.lps ψ) (isorts.getD j []))
    (nctors := fun j => (blkMem p j).ctors.length) (ctorName := fun j k => (blkCtor p j k).1.name)
    (nF := fun j k => (blkCtor p j k).2) (crest := blkCrest p) (idxArgs := blkIdxArgs p)
    strip body same φ

/-- Every declared mutual former reads the parameters, its own indices,
and the common result universe of the one block datum. -/
theorem MutualFamily.formerRead {roles ann Γ b L} (family : MutualFamily roles ann Γ b L)
    (fixed : withColumns Γ b roles = Γ)
    (closed : ∀ member ∈ b.members, Closed b.numUniverses member.former.type)
    {n E} (model : EnvModel V E)
    (ag : CoreSoundness.Agreements Γ.1 Γ.2 n E) (owners : OwnersTyped Γ)
    (scope : Locality.Closed Γ.1 Γ.2 (fun i => (E.find? (n.constant i)).isSome = true))
    (fresh : ∀ e ∈ b.entries, E.find? (n.constant e.constant.index) = none)
    (ordinary : ∀ e ∈ b.entries, roles b e.position = none)
    (isorts : List (List ConLeche.Level)) (i : Fin b.members.length) (φ : ConLeche.Name → Nat) :
    let d := BlockData.ofRun model.M (family.shape n) isorts
    evalS model.M φ (b.members[i].former.translate n (familyFormals b.numUniverses)).type =
      piTele (d.pars i φ) (fun ps => piTele (d.ids i φ ps) (fun _ => univ (d.w φ))) := by
  intro d
  obtain ⟨ds,strip,read,_⟩ := family.normalize fixed closed model ag owners scope fresh ordinary i
  rw [read φ]
  have memberAt := mutualBlock_memberAt b n (family.normalized n) (family.shape n).resSort i
  change blkMem (family.shape n) i = _ at memberAt
  have st : ((blkMem (family.shape n) i).cvT.type.stripPis
      ((family.shape n).nP + (blkMem (family.shape n) i).nIdx)).isSome = true := by
    rw [memberAt]
    change ((family.normalized n i).stripPis (b.numParams + b.members[i].numIndices)).isSome = true
    rw [strip]
    rfl
  have body : piBody ((family.shape n).nP + (blkMem (family.shape n) i).nIdx)
      (blkMem (family.shape n) i).cvT.type = .sort (preparedLevel b n (family.memberLayout i).result) := by
    rw [memberAt]
    exact (stripPis_snd_eq_piBody _ strip).symm
  have result := ofRunFormerRead model.M (family.shape n) isorts i _ st body (family.resultLevel n i) φ
  rw [memberAt] at result
  exact result

end VLean.Core.Families
