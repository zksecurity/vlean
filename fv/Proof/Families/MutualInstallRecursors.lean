import Proof.Families.MutualRuleLaws
import Proof.Families.MutualRecursorStage

set_option autoImplicit false
namespace VLean.Core.Families
open CoreSoundness VLean.TermAdmission ConLeche.Model ConLeche.Sem ConLeche.SetModel ConLeche.SetTheory
open ConLeche.SetTheory.Tower
variable {V : Type _} [ConLeche.SetTheory V]

/-- Install every member's recursor of a mutual family at once, over the
model containing its formers and constructors and recording its fixed
point. The semantic split and every rule's iota law, extra laws and fit
are derived from the certificate. -/
theorem MutualFamily.installRecursorsActual {roles ann Γ b L} (family : MutualFamily roles ann Γ b L)
    (fixed : withColumns Γ b roles = Γ)
    (closed : ∀ member ∈ b.members, Closed b.numUniverses member.former.type)
    (ctorClosed : ∀ member ∈ b.members, ∀ c ∈ member.ctors, Closed b.numUniverses c.type)
    (rc : ∀ k : Fin b.members.length, Closed (b.numUniverses+b.large.toNat) b.members[k].recursor.type)
    (rr : ∀ member ∈ b.members, ∀ c ∈ member.ctors, Closed (b.numUniverses+b.large.toNat) c.rhs)
    (n : Names) (injective : Function.Injective n.constant)
    (indexNames : (b.entries.map (·.constant.index)).Nodup)
    (branches : ∀ (i : Fin b.members.length) (j : Fin b.members[i].ctors.length), MutualBranchReadout family n i j)
    {E C : ConLeche.Env} (m₀ : EnvModel V E) (m : EnvModel V C) (isorts : List (List ConLeche.Level))
    (initial : Agreements Γ.1 Γ.2 n E) (old : Agreements Γ.1 Γ.2 n C)
    (formers : let G := withTypes Γ b roles b.formers; Agreements G.1 G.2 n C)
    (ctors : let G := withTypes Γ b roles (b.formers ++ b.constructors); Agreements G.1 G.2 n C)
    (formed : ∀ t : Fin b.members.length, let G := withTypes Γ b roles (b.formers ++ b.constructors)
      ∃ u, Core.Check G.1 G.2 b.members[t].recursor.type (.sort u))
    (recorded : (BlockData.ofRun m₀.M (family.shape n) isorts).toLfp ∈ m.lfpBlocks)
    (own : LfpOwn C (BlockData.ofRun m₀.M (family.shape n) isorts).toLfp)
    (cover : LfpCover m [])
    (foundFormers : ∀ k : Fin b.members.length, C.find? (n.constant b.members[k].former.index) = some
      (.indInfo (b.members[k].former.translate n (familyFormals b.numUniverses))
        (ConLeche.blockCapsAt (family.shape n) k b.recursive)))
    (foundCtors : ∀ (i : Fin b.members.length) (j : Fin b.members[i].ctors.length),
      C.find? (n.constant b.members[i].ctors[j].index) =
        some (.ctorInfo (b.members[i].ctors[j].toConstant.translate n (familyFormals b.numUniverses))
          b.numParams b.members[i].ctors[j].numFields (n.constant b.members[i].former.index)))
    (owners : OwnersTyped Γ)
    (closure : Locality.Closed Γ.1 Γ.2 (fun c => (E.find? (n.constant c)).isSome = true))
    (fresh : ∀ e ∈ b.entries, E.find? (n.constant e.constant.index) = none)
    (freshIndices : ∀ e ∈ b.entries, Admission.Fresh Γ e.constant.index)
    (noRole : ∀ e ∈ b.entries, roles b e.position = none)
    (ordinary : ∀ member ∈ b.members,
      ConLeche.reservedBasisNames.contains (n.constant member.former.index) = false ∧
      ConLeche.litGuardNames.contains (n.constant member.former.index) = false ∧
      ConLeche.natOpName (n.constant member.former.index) = false)
    (base : OffBase E m₀.M) (coverBase : LfpCover m₀ [])
    (basePresent : ∀ k, (E.find? k).isSome = true → (C.find? k).isSome = true)
    (agreeBase : AgreeOn E m₀.M m.M) (literals : ∀ c ∈ ConLeche.litGuardNames, m₀.M c = m.M c)
    (vacant : ∀ member ∈ b.members, C.find? (n.constant member.recursor.index) = none)
    (distinct : (b.members.map (fun member => n.constant member.recursor.index)).Nodup)
    (reserved : ∀ member ∈ b.members, ConLeche.reservedRecName (n.constant member.recursor.index) = false ∧
      ConLeche.reservedBasisNames.contains (n.constant member.recursor.index) = false) :
    let split := fun ψ => family.semanticSplit fixed closed ctorClosed rc n injective indexNames branches m₀ m
      initial old formers ctors formed isorts recorded foundFormers foundCtors owners closure fresh freshIndices
      noRole ordinary base coverBase agreeBase literals ψ
    ∃ out : EnvModel V (mutualRecursorEnv C b n),
      out.M = mutualRecursorModel m b n _ recorded (mutualRecursorTypes b n) (b.motiveUniverse n)
        (fun ψ => mutualBranchCalls branches m₀.M ψ) split ∧
      AgreeOn C m.M out.M ∧ out.lfpBlocks = m.lfpBlocks ∧ LfpCover out [] := by
  intro split
  let F := mutualRecursorEnv C b n
  let M' := mutualRecursorModel m b n _ recorded (mutualRecursorTypes b n) (b.motiveUniverse n)
    (fun ψ => mutualBranchCalls branches m₀.M ψ) split
  have typesAt (t : Fin b.members.length) :
      mutualRecursorTypes b n t = (b.members[t].recursor.translate n b.recFormals).type := by
    simp [mutualRecursorTypes,t.isLt]
  have agree : AgreeOn C m.M M' := mutualRecursorModel_agree m vacant
  have recNames (k : ConLeche.Name) (lit : k ∈ ConLeche.litGuardNames) :
      k ∉ b.members.map (fun member => n.constant member.recursor.index) := by
    intro mem
    obtain ⟨member,hm,rfl⟩ := List.mem_map.mp mem
    have h := (reserved member hm).1
    simp only [ConLeche.reservedRecName,Bool.or_eq_false_iff] at h
    have yes := List.contains_iff_mem.mpr lit
    rw [h.1.1.1.1.1] at yes
    contradiction
  have literalsM : ∀ c ∈ ConLeche.litGuardNames, m₀.M c = M' c := by
    intro c hc
    refine (literals c hc).trans ?_
    unfold M' mutualRecursorModel genRecM
    rw [recConsM_of_notin (recNames c hc)]
  have agreeBase' : AgreeOn E m₀.M M' := fun k h => (agreeBase k h).trans (agree k (basePresent k h))
  have leaf : ∀ (t : Nat) (ht : t < b.members.length) (vals : List Nat),
      let ψ := ConLeche.Level.assign b.recFormals vals
      M' (n.constant b.members[t].recursor.index) vals =
        ((mutualRecursorFamily m _ recorded ψ (mutualRecursorTypes b n) (b.motiveUniverse n ψ)
          (mutualBranchCalls branches m₀.M ψ)).fam (split ψ)).leaf t := by
    intro t ht vals
    have h := mutualRecursorModel_leaf m (b := b) (n := n) (recorded := recorded) (types := mutualRecursorTypes b n)
      (ℓ := b.motiveUniverse n) (calls := fun ψ => mutualBranchCalls branches m₀.M ψ) (split := split) distinct ⟨t,ht⟩ vals
    simpa only [Fin.getElem_fin] using h
  have rcM : ∀ member ∈ b.members, Closed (b.numUniverses+b.large.toNat) member.recursor.type := by
    intro member hm
    obtain ⟨k,hk,rfl⟩ := List.getElem_of_mem hm
    exact rc ⟨k,hk⟩
  have refsM : ∀ member ∈ b.members, (member.recursor.translate n b.recFormals).type.constsResolve C = true := by
    intro member hm
    obtain ⟨k,hk,rfl⟩ := List.getElem_of_mem hm
    exact (family.recursorGraded n m ctors formed rc ⟨k,hk⟩).1
  have lit : ∀ member ∈ b.members, ConLeche.litGuardNames.contains (n.constant member.recursor.index) = false := by
    intro member hm
    have h := (reserved member hm).1
    simp only [ConLeche.reservedRecName,Bool.or_eq_false_iff] at h
    exact h.1.1.1.1.1
  have wf : ConLeche.EnvWF F := family.recordsWF n branches rcM rr m.wf distinct lit refsM
  have ext : EnvExtS C F := mutualRecursorEnv_ext m.wf b n vacant
  have graded (k : Fin b.members.length) (ψ : ConLeche.Name → Nat) :
      WellDenoted m.M ψ ConLeche.σ₀ ConLeche.ρ₀ (b.members[k].recursor.translate n b.recFormals).type :=
    ((family.recursorGraded n m ctors formed rc k).2 ψ).1
  have stored : ∀ member ∈ b.members, ∀ c ∈ member.ctors,
      ∃ cv nP nF T, C.find? (n.constant c.index) = some (.ctorInfo cv nP nF T) := by
    intro member hm c hc
    obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem hm
    obtain ⟨j,hj,rfl⟩ := List.getElem_of_mem hc
    exact ⟨_,_,_,_,by simpa only [Fin.getElem_fin] using foundCtors ⟨i,hi⟩ ⟨j,hj⟩⟩
  apply family.installRecursors n branches m recorded cover ctors formed rc rr vacant distinct reserved stored
    typesAt split
  intro φ t j
  exact family.ruleFacts n injective branches t j closed
    (ctorClosed _ (List.getElem_mem t.isLt) _ (List.getElem_mem j.isLt)) fixed ctorClosed rc
    (rr _ (List.getElem_mem t.isLt) _ (List.getElem_mem j.isLt)) m₀ m isorts initial old formers owners closure
    noRole fresh freshIndices indexNames ordinary base coverBase recorded foundFormers own split ext agree
    agreeBase' literalsM leaf (foundCtors t j) (family.recursorGraded n m ctors formed rc t).1 graded wf φ

end VLean.Core.Families
