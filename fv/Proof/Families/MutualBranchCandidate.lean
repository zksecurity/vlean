import Proof.Families.MutualBranchData
import Proof.Families.MutualPrepared
import Proof.Families.MutualFixedPointFields
import Proof.Families.MutualParameterEquality
import Proof.Families.MutualUniverseLocality

set_option autoImplicit false
namespace VLean.Core.Families
open CoreSoundness VLean.TermAdmission ConLeche.Model ConLeche.Sem ConLeche.SetModel
open ConLeche.SetTheory ConLeche.SetTheory.Tower
variable {V : Type _} [ConLeche.SetTheory V]

/-- Re-read constructor `j` of member `i` at any index sorts, any universe
assignment and any sized candidate. All formers are staged at the selected
candidate; universe locality moves the selection back to `φ`. -/
theorem MutualBranchReadout.candidate {roles ann Γ b L} {family : MutualFamily roles ann Γ b L}
    {n : Names} {i : Fin b.members.length} {j : Fin b.members[i].ctors.length}
    (branch : MutualBranchReadout family n i j)
    (fixed : withColumns Γ b roles = Γ)
    (closed : ∀ member ∈ b.members, Closed b.numUniverses member.former.type)
    (ctorClosed : ∀ member ∈ b.members, ∀ c ∈ member.ctors, Closed b.numUniverses c.type)
    (injective : Function.Injective n.constant)
    (isorts : List (List ConLeche.Level)) {E : ConLeche.Env} (m : EnvModel V E)
    (ag : CoreSoundness.Agreements Γ.1 Γ.2 n E) (owners : OwnersTyped Γ)
    (scope : Locality.Closed Γ.1 Γ.2 (fun i => (E.find? (n.constant i)).isSome = true))
    (fresh : ∀ e ∈ b.entries, E.find? (n.constant e.constant.index) = none)
    (freshIndices : ∀ e ∈ b.entries, Admission.Fresh Γ e.constant.index)
    (noRole : ∀ e ∈ b.entries, roles b e.position = none)
    (indexNames : (b.entries.map (·.constant.index)).Nodup)
    (ordinary : ∀ member ∈ b.members,
      ConLeche.reservedBasisNames.contains (n.constant member.former.index) = false ∧
      ConLeche.litGuardNames.contains (n.constant member.former.index) = false ∧
      ConLeche.natOpName (n.constant member.former.index) = false)
    (off : OffBase E m.M) (cover : LfpCover m [])
    (φ : ConLeche.Name → Nat) (ps : List V) (X : Nat → V)
    (fit : let d := BlockData.ofRun m.M (family.shape n) isorts; FitsS (d.params φ) ps)
    (sized : let d := BlockData.ofRun m.M (family.shape n) isorts
      InTupleSpace (d.w φ) d.toLfp.N (d.toLfp.idx φ ps) X) :
    Nonempty (MutualCandidateReading branch.readout.toMutualOpening m.M (family.normalized n)
      (family.shape n).resSort isorts φ ps X) := by
  let p := family.shape n
  let d := BlockData.ofRun m.M p isorts
  let vs := d.lps.map φ
  let ψ := ConLeche.Level.assign d.lps vs
  obtain ⟨gradeEq,paramsEq,_,indicesEq,sortsEq,_,_⟩ := (family.datumLevels ctorClosed n m.M isorts).at φ
  have indexEq : d.toLfp.idx ψ ps = d.toLfp.idx φ ps := by
    funext c
    change towerSet (d.u c ψ) (d.ids c ψ ps) = towerSet (d.u c φ) (d.ids c φ ps)
    rw [sortsEq c,indicesEq c]
  have headEq (k : Nat) : d.toLfp.holeVal ψ ps X k = d.toLfp.holeVal φ ps X k := by
    change lamTele (d.ids k ψ ps) (fun is => app (X k) (ptAt (d.u k ψ) (mkTower is))) = _
    rw [indicesEq k,sortsEq k]
    rfl
  have sizes : InTupleSpace (d.w ψ) d.toLfp.N (d.toLfp.idx ψ ps) X := by
    rw [gradeEq,indexEq]; exact sized
  have vacant (member) (mem : member ∈ b.members) : E.find? (n.constant member.former.index) = none := by
    obtain ⟨k,hk⟩ := List.getElem?_of_mem mem
    obtain ⟨lt,rfl⟩ := List.getElem?_eq_some_iff.mp hk
    exact fresh _ (b.formerEntryAt ⟨k,lt⟩)
  have keeps := mutualFormerKeeps b n (family.normalized n) p.resSort E vacant
  have old := earlierAgreements ag owners keeps.1 keeps.2
  obtain ⟨mF,agree,_,offF,_,stageF,atMember⟩ := stageSelectedMutualFormers n
    (family.normalized n) p.resSort isorts family.formed closed m
    (fun k hk χ => by simpa only [Fin.getElem_fin,p,MutualFamily.shape,mutualBlock] using
      family.formerRead fixed closed m ag owners scope fresh noRole isorts ⟨k,hk⟩ χ)
    ag owners freshIndices noRole (b.formerNamesDistinct n injective indexNames) vacant
    (fun mm hm => (ordinary mm hm).1) (fun mm hm => (ordinary mm hm).2.1)
    (fun mm hm => (ordinary mm hm).2.2) off cover vs ps X sizes
  have away := agreeOutsideMutualFormers b n (family.normalized n) p.resSort agree off offF
  have literals := mutualFormerLiterals b n (family.normalized n) p.resSort m
    (fun mm hm => (ordinary mm hm).2.1) mF agree off offF
  have lps : d.lps = familyFormals b.numUniverses := family.shape_lps n
  have mapped : (familyFormals b.numUniverses).map φ = vs := by
    change _ = d.lps.map φ
    rw [lps]
  have paramsψ : FitsS (d.params ψ) ps := by rw [paramsEq]; exact fit
  let first : Fin b.members.length := ⟨0,by have := family.several; omega⟩
  have check := (family.memberAt first).former
  have firstFormed := formedShift (closed _ (List.getElem_mem first.isLt))
    (family.formed _ (List.getElem_mem first.isLt)) check.shift n mF old φ
  have firstOpening : Opens ann (withTypes Γ b roles b.formers) false 0
      (family.memberLayout first).shifted (L.params ++ (family.memberLayout first).indices)
      ((family.memberLayout first).paramDomains ++ (family.memberLayout first).indexDomains)
      (family.memberLayout first).terminal := by simpa [first] using check.telescope
  have shared := (firstOpening.sharedLocals mF
    (agreementsAtFormals (Γ := withTypes Γ b roles b.formers) stageF b.recFormals) firstFormed).take L.params.length
  rw [List.take_append_length] at shared
  have bounds := family.fixedPointFields fixed closed ctorClosed m mF ag owners scope fresh noRole
    old stageF agree literals isorts i j φ
  refine ⟨⟨_,mF,stageF,formedShift (ctorClosed _ (List.getElem_mem i.isLt) _ (List.getElem_mem j.isLt))
    branch.certificate.formed branch.readout.shift n mF stageF φ,shared,away,literals,?_,?_,?_⟩⟩
  · intro k hk
    have kp : k < d.k := by change k < p.k; rw [family.shape_k]; exact hk
    have parsFit : FitsS (d.pars k ψ) ps :=
      (family.parsFit fixed closed m ag owners scope fresh noRole isorts k kp ψ ps).mpr paramsψ
    rw [mapped]
    exact ((atMember k hk).2 parsFit).trans (headEq k)
  · have out := bounds.1.fitsS_iff.mpr fit
    rwa [family.paramsCount]
  · dsimp only
    intro positive
    rw [family.paramsCount]
    exact bounds.2 ps fit positive

end VLean.Core.Families
