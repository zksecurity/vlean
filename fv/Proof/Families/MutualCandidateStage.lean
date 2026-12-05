import Proof.Families.MutualFormerStage

set_option autoImplicit false
namespace VLean.Core.Families
open CoreSoundness VLean.TermAdmission ConLeche.Model ConLeche.Sem ConLeche.SetModel
open ConLeche.SetTheory ConLeche.SetTheory.Tower

variable {V : Type _} [ConLeche.SetTheory V]

/-- Stage all formers at one sized candidate. Every member reads its own
candidate fibre; the model does not assert that the candidate is closed. -/
theorem stageSelectedMutualFormers {Γ : Context} {b : Block} {roles : Roles} (n : Names)
    (normalized : Nat → ConLeche.Expr) (result : ConLeche.Level) (isorts : List (List ConLeche.Level))
    (formed : ∀ member ∈ b.members, ∃ u, HasSort Γ member.former.type u)
    (closed : ∀ member ∈ b.members, Closed b.numUniverses member.former.type)
    {E : ConLeche.Env} (m : EnvModel V E)
    (reads : let d := BlockData.ofRun m.M (mutualBlock b n normalized result) isorts
      ∀ (i : Nat) (hi : i < b.members.length) φ,
        evalS m.M φ (b.members[i].former.translate n (familyFormals b.numUniverses)).type =
          piTele (d.pars i φ) (fun ps => piTele (d.ids i φ ps) (fun _ => univ (d.w φ))))
    (ag : CoreSoundness.Agreements Γ.1 Γ.2 n E) (owners : OwnersTyped Γ)
    (freshIndices : ∀ e ∈ b.entries, Admission.Fresh Γ e.constant.index)
    (noRole : ∀ e ∈ b.entries, roles b e.position = none)
    (distinct : (b.members.map fun member => n.constant member.former.index).Nodup)
    (fresh : ∀ member ∈ b.members, E.find? (n.constant member.former.index) = none)
    (ordinary : ∀ member ∈ b.members,
      ConLeche.reservedBasisNames.contains (n.constant member.former.index) = false)
    (literal : ∀ member ∈ b.members,
      ConLeche.litGuardNames.contains (n.constant member.former.index) = false)
    (operation : ∀ member ∈ b.members, ConLeche.natOpName (n.constant member.former.index) = false)
    (off : OffBase E m.M) (cover : LfpCover m []) :
    let p := mutualBlock b n normalized result
    let d := BlockData.ofRun m.M p isorts
    let EF := ConLeche.consBlockInds p b.recursive (mutualDeclared b n) 0 E
    let ΓF := withTypes Γ b roles b.formers
    ∀ vs ps X, let φ := ConLeche.Level.assign d.lps vs
      InTupleSpace (d.w φ) d.toLfp.N (d.toLfp.idx φ ps) X →
      ∃ mF : EnvModel V EF, AgreeOn E m.M mF.M ∧ mF.lfpBlocks = m.lfpBlocks ∧ OffBase EF mF.M ∧
        LfpCover mF p.memberNames ∧ CoreSoundness.Agreements ΓF.1 ΓF.2 n EF ∧
        ∀ (i : Nat) (hi : i < b.members.length),
          EF.find? (n.constant b.members[i].former.index) =
            some (.indInfo (b.members[i].former.translate n (familyFormals b.numUniverses))
              (ConLeche.blockCapsAt p i b.recursive)) ∧
          (FitsS (d.pars i φ) ps →
            appList (mF.M (n.constant b.members[i].former.index) vs) ps = d.toLfp.holeVal φ ps X i) := by
  intro p d EF ΓF vs ps X φ sized
  let leaves := fun i => candidateFormer d i (selectedCandidate d φ ps X)
  have inhabits (i : Nat) (hi : i < b.members.length) (ws : List Nat) (_len : ws.length = b.numUniverses) :
      leaves i ws ∈ˢ evalS m.M (ConLeche.Level.assign (familyFormals b.numUniverses) ws)
        (b.members[i].former.translate n (familyFormals b.numUniverses)).type := by
    rw [reads i hi]
    have lps : d.lps = familyFormals b.numUniverses := by
      change p.lps = _
      unfold ConLeche.BlockShape.lps
      simp only [p,mutualBlock]
      cases hs : b.members with
      | nil => simp [hs] at hi
      | cons member rest => rfl
    have value := candidateFormerMember (by change i < p.k; simpa [p,mutualBlock,ConLeche.BlockShape.k] using hi)
      _ (fun ψ qs _ => selectedCandidateSized d φ ps X sized ψ qs) ws
    simpa only [lps] using value
  obtain ⟨mF,agree,blocks,offF,coverF,stageF,atMember⟩ := installMutualFormers n normalized result formed
    closed m ag owners freshIndices noRole distinct fresh ordinary literal operation off cover leaves inhabits
  refine ⟨mF,agree,blocks,offF,coverF,stageF,?_⟩
  intro i hi
  obtain ⟨found,value⟩ := atMember i hi
  refine ⟨found,fun fit => ?_⟩
  rw [value]
  exact selectedCandidateAt d vs ps X i fit

end VLean.Core.Families
