import Proof.Families.CandidateFormer
import Proof.Families.NormalizedFormer
import Proof.Families.StageAgreements

set_option autoImplicit false
namespace VLean.Core.Families
open CoreSoundness VLean.TermAdmission ConLeche.Model ConLeche.Sem ConLeche.SetModel
open ConLeche.SetTheory ConLeche.SetTheory.Tower

variable {V : Type _} [ConLeche.SetTheory V]

/-- At the chosen pair of arguments read the candidate. At every other
pair, use the carrier, which belongs to the tuple space without closure. -/
noncomputable def selectedCandidate (d : BlockData V) (φ : ConLeche.Name → Nat) (ps : List V)
    (X : Nat → V) (ψ : ConLeche.Name → Nat) (qs : List V) : Nat → V :=
  open Classical in
  if (ψ,qs) = (φ,ps) then X else d.toLfp.carrier ψ qs

theorem selectedCandidateSized (d : BlockData V) (φ : ConLeche.Name → Nat) (ps : List V)
    (X : Nat → V) (hX : InTupleSpace (d.w φ) d.toLfp.N (d.toLfp.idx φ ps) X) :
    ∀ ψ qs, InTupleSpace (d.w ψ) d.toLfp.N (d.toLfp.idx ψ qs) (selectedCandidate d φ ps X ψ qs) := by
  intro ψ qs
  unfold selectedCandidate
  split
  next h =>
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    exact hX
  next _ => exact lfpTuple_mem _ _ _ _

theorem selectedCandidateAt (d : BlockData V) (vs : List Nat) (ps : List V) (X : Nat → V)
    (c : Nat) (fit : FitsS (d.pars c (ConLeche.Level.assign d.lps vs)) ps) :
    let φ := ConLeche.Level.assign d.lps vs
    appList (candidateFormer d c (selectedCandidate d φ ps X) vs) ps =
      d.toLfp.holeVal φ ps X c := by
  intro φ
  rw [candidateFormerApp _ _ fit]
  simp [selectedCandidate,φ]

/-- Replay the constructor stage with the former read at a selected
candidate. The environment and its published type agree with the actual
former stage, but the model does not assert closure for the candidate. -/
theorem stageSelectedFormer {Γ : Context} {b : Block} {member : Member}
    {roles : Roles} (single : b.members = [member])
    (formed : ∃ u, HasSort Γ member.former.type u) (closed : Closed b.numUniverses member.former.type)
    (normal : ConLeche.Expr) (result : ConLeche.Level) (isorts : List (List ConLeche.Level))
    (domains : List ConLeche.Expr)
    (reads : normal.stripPis (b.numParams + member.numIndices) = some (domains,.sort result))
    (n : Names) {E : ConLeche.Env} (m : EnvModel V E)
    (eq : ∀ φ, evalS m.M φ (member.former.translate n (familyFormals b.numUniverses)).type =
      evalS m.M φ normal)
    (ag : CoreSoundness.Agreements Γ.1 Γ.2 n E) (owners : OwnersTyped Γ)
    (freshIndices : ∀ e ∈ b.entries, Admission.Fresh Γ e.constant.index)
    (noRole : ∀ e ∈ b.entries, roles b e.position = none)
    (fresh : E.find? (n.constant member.former.index) = none)
    (ordinary : ConLeche.reservedBasisNames.contains (n.constant member.former.index) = false)
    (literal : ConLeche.litGuardNames.contains (n.constant member.former.index) = false)
    (operation : ConLeche.natOpName (n.constant member.former.index) = false)
    (off : OffBase E m.M) (cover : LfpCover m []) :
    let p := singleBlock b member n normal result
    let d := BlockData.ofRun m.M p isorts
    let cv := member.former.translate n (familyFormals b.numUniverses)
    let EF := E.consC (.indInfo cv (ConLeche.blockCapsAt p 0 b.recursive))
    let ΓF := withTypes Γ b roles b.formers
    ∀ vs ps X, let φ := ConLeche.Level.assign d.lps vs
      FitsS (d.pars 0 φ) ps →
      InTupleSpace (d.w φ) d.toLfp.N (d.toLfp.idx φ ps) X →
      ∃ mF : EnvModel V EF, AgreeOn E m.M mF.M ∧ OffBase EF mF.M ∧
        CoreSoundness.Agreements ΓF.1 ΓF.2 n EF ∧
        appList (mF.M cv.name vs) ps = d.toLfp.holeVal φ ps X 0 := by
  intro p d cv EF ΓF vs ps X φ fits sized
  let L := candidateFormer d 0 (selectedCandidate d φ ps X)
  have inhabits (ws : List Nat) (_len : ws.length = p.lps.length) :
      L ws ∈ˢ evalS m.M (ConLeche.Level.assign p.lps ws) cv.type := by
    let ψ := ConLeche.Level.assign p.lps ws
    have read := ofStored_former_eval (V := V) (M₀ := m.M) (names := p.memberNames)
      (lps := p.lps) (k := p.k) (nP := p.nP) (resSort := p.resSort)
      (nIdx := fun j => (blkMem p j).nIdx) (formerTy := fun j => (blkMem p j).cvT.type)
      (u := fun j χ => idxUniv (restrictLv p.lps χ) (isorts.getD j []))
      (nctors := fun j => (blkMem p j).ctors.length) (ctorName := fun j k => (blkCtor p j k).1.name)
      (nF := fun j k => (blkCtor p j k).2) (crest := blkCrest p) (idxArgs := blkIdxArgs p)
      (mm := 0) (by change (normal.stripPis (b.numParams + member.numIndices)).isSome = true; rw [reads]; rfl)
      (stripPis_snd_eq_piBody _ reads).symm (fun _ => rfl) ψ
    rw [eq ψ,show evalS m.M ψ normal = piTele (d.pars 0 ψ)
      (fun qs => piTele (d.ids 0 ψ qs) fun _ => univ (d.w ψ)) from read]
    exact candidateFormerMember (Nat.zero_lt_succ 0) _ (fun χ qs _ => selectedCandidateSized d φ ps X sized χ qs) ws
  obtain ⟨mF,agree,offF,_cov,value,look,_blocks⟩ := installFormerValue formed closed p n cv rfl
    (by change (familyFormals _).length = _; simp [familyFormals]) rfl m L inhabits
    (agreementsAtFormals (Γ := Γ) ag p.lps) fresh ordinary literal
    (ConLeche.not_mem_natOpNames_of operation).1 (ConLeche.not_mem_natOpNames_of operation).2 off cover
  have previous := transportCons (ci := .indInfo cv (ConLeche.blockCapsAt p 0 b.recursive)) ag owners fresh
  refine ⟨mF,agree,offF,?_,?_⟩
  · have oneFormer : b.formers = [⟨member.former,.former 0,b.numUniverses⟩] := by simp [Block.formers,single]
    apply stagedAgreements previous owners (fun e he => List.mem_append_left _ (List.mem_append_left _ he))
      freshIndices noRole
    intro e he
    rw [oneFormer,List.mem_singleton] at he
    subst e
    exact ⟨.indInfo cv (ConLeche.blockCapsAt p 0 b.recursive),look,
      by simp [cv,Constant.translate,familyFormals,ConLeche.ConstantInfo.toConstantVal],familyFormalsDistinct _,rfl⟩
  · rw [value]
    exact selectedCandidateAt d vs ps X 0 fits

end VLean.Core.Families
