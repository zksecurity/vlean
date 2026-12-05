import Proof.Families.MutualIota
import Proof.Families.MutualCallsCompute
import Proof.Families.MutualCallSpines
import Proof.Families.MutualSemanticSplit
import Proof.Families.RecursiveRevalue

set_option autoImplicit false
namespace VLean.Core.Families
open CoreSoundness VLean.TermAdmission ConLeche.Model ConLeche.Sem ConLeche.SetModel ConLeche.SetTheory
open ConLeche.SetTheory.Tower
variable {V : Type _} [ConLeche.SetTheory V]

/-- The actual closed calls of a mutual certificate give the iota law of
constructor `j` of member `i` at the selected recursor values. Each
recursive call computes through its own target member's recursor leaf. -/
theorem MutualFamily.iota {ann Γ b L roles} (family : MutualFamily roles ann Γ b L)
    (n : Names) (injective : Function.Injective n.constant)
    (branches : ∀ (i : Fin b.members.length) (j : Fin b.members[i].ctors.length), MutualBranchReadout family n i j)
    (i : Fin b.members.length) (j : Fin b.members[i].ctors.length)
    (fc : ∀ member ∈ b.members, Closed b.numUniverses member.former.type)
    (cc : Closed b.numUniverses b.members[i].ctors[j].type)
    (fixed : withColumns Γ b roles = Γ)
    (ctorClosed : ∀ member ∈ b.members, ∀ c ∈ member.ctors, Closed b.numUniverses c.type)
    (rc : ∀ k : Fin b.members.length, Closed (b.numUniverses+b.large.toNat) b.members[k].recursor.type)
    (rhsClosed : Closed (b.numUniverses+b.large.toNat) b.members[i].ctors[j].rhs)
    {E C F : ConLeche.Env} (m₀ : EnvModel V E) (m : EnvModel V C) (isorts : List (List ConLeche.Level))
    (initial : Agreements Γ.1 Γ.2 n E) (old : Agreements Γ.1 Γ.2 n C)
    (formers : let G := withTypes Γ b roles b.formers; Agreements G.1 G.2 n C)
    (owners : OwnersTyped Γ)
    (closure : Locality.Closed Γ.1 Γ.2 (fun c => (E.find? (n.constant c)).isSome = true))
    (noRole : ∀ e ∈ b.entries, roles b e.position = none)
    (fresh : ∀ e ∈ b.entries, E.find? (n.constant e.constant.index) = none)
    (freshIndices : ∀ e ∈ b.entries, Admission.Fresh Γ e.constant.index)
    (indexNames : (b.entries.map (·.constant.index)).Nodup)
    (ordinary : ∀ member ∈ b.members,
      ConLeche.reservedBasisNames.contains (n.constant member.former.index) = false ∧
      ConLeche.litGuardNames.contains (n.constant member.former.index) = false ∧
      ConLeche.natOpName (n.constant member.former.index) = false)
    (base : OffBase E m₀.M) (cover : LfpCover m₀ [])
    (recorded : (BlockData.ofRun m₀.M (family.shape n) isorts).toLfp ∈ m.lfpBlocks)
    (foundFormers : ∀ k : Fin b.members.length, C.find? (n.constant b.members[k].former.index) = some
      (.indInfo (b.members[k].former.translate n (familyFormals b.numUniverses))
        (ConLeche.blockCapsAt (family.shape n) k b.recursive)))
    (own : LfpOwn C (BlockData.ofRun m₀.M (family.shape n) isorts).toLfp)
    (split : ∀ ψ, (mutualRecursorFamily m _ recorded ψ (mutualRecursorTypes b n) (b.motiveUniverse n ψ)
      (mutualBranchCalls branches m₀.M ψ)).Split)
    (extended : EnvExtS C F) {M : ConLeche.Name → List Nat → V} (agree : AgreeOn C m.M M)
    (agreeBase : AgreeOn E m₀.M M) (literals : ∀ c ∈ ConLeche.litGuardNames, m₀.M c = M c)
    (leaf : ∀ (t : Nat) (ht : t < b.members.length) (vals : List Nat), let ψ := ConLeche.Level.assign b.recFormals vals
      M (n.constant b.members[t].recursor.index) vals =
        ((mutualRecursorFamily m _ recorded ψ (mutualRecursorTypes b n) (b.motiveUniverse n ψ)
          (mutualBranchCalls branches m₀.M ψ)).fam (split ψ)).leaf t)
    (stored : C.find? (n.constant b.members[i].ctors[j].index) = some (.ctorInfo
      (b.members[i].ctors[j].toConstant.translate n (familyFormals b.numUniverses)) b.numParams
      b.members[i].ctors[j].numFields (n.constant b.members[i].former.index)))
    (resolved : (b.members[i].recursor.translate n b.recFormals).type.constsResolve C = true)
    (graded : ∀ (k : Fin b.members.length) ψ,
      WellDenoted m.M ψ ConLeche.σ₀ ConLeche.ρ₀ (b.members[k].recursor.translate n b.recFormals).type)
    (φ : ConLeche.Name → Nat) :
    GenIotaLaw F M φ (n.constant b.members[i].recursor.index) (b.members[i].recursor.translate n b.recFormals)
      (b.recPrefix+b.members[i].numIndices) b.recPrefix (blockRule b n b.members[i].ctors[j]) := by
  let D := (BlockData.ofRun m₀.M (family.shape n) isorts).toLfp
  let cv := b.members[i].recursor.translate n b.recFormals
  let G := fun ψ => mutualRecursorFamily m D recorded ψ (mutualRecursorTypes b n) (b.motiveUniverse n ψ)
    (mutualBranchCalls branches m₀.M ψ)
  let valueModel := revalueModel m M agree
  have typeAt : mutualRecursorTypes b n i = cv.type := by simp [mutualRecursorTypes,i.isLt,cv]
  have minorAt : L.prefixVars[mutualMinorOffset D i + j]? = some (family.constructorLayout i j).minor := by
    have off := mutualBlock_minorOffset b n (family.normalized n) (family.shape n).resSort m₀.M isorts i
      (Nat.le_of_lt i.isLt)
    change mutualMinorOffset D i = _ at off
    rw [off]
    exact family.minorAt i j
  have replayed := family.replayed fixed fc m₀ initial owners closure fresh noRole
  have typesAt (k : Fin b.members.length) :
      mutualRecursorTypes b n k = (b.members[k].recursor.translate n b.recFormals).type := by
    simp [mutualRecursorTypes,k.isLt]
  have prefixD : mutualRecursorPrefix D = L.prefixVars.length :=
    (mutualBlock_prefix b n (family.normalized n) (family.shape n).resSort m₀.M isorts).trans
      family.prefixLength.symm
  apply family.iotaOfComputation n i j branches (mutualRecursorTypes b n) typeAt cc (rc i) rhsClosed m m₀.M isorts
    formers recorded own split extended agree (leaf i i.isLt) ?_ ?_ stored resolved (graded i) φ
  rotate_left
  · intro vals length ψ D' G' front ix fs fitPrefix params indices fields
    have crest := family.callCrest n branches fixed fc ctorClosed injective isorts m₀ initial owners closure
      fresh freshIndices noRole indexNames ordinary base cover ψ front
    have atIndex : ptAt (D.u i ψ) (mkTower ix) ∈ˢ D.idx ψ (front.take b.numParams) i := by
      let C₀ := (G ψ).C
      exact TgtCls.idx_of_mem_Is (C₀.tupOf_mem_Is (c := i) ⟨trivial,params⟩ indices)
    exact family.callFits fc replayed n rc branches m₀ m isorts initial old recorded foundFormers
      (mutualRecursorTypes b n) typesAt ψ (fun k => graded k ψ) (b.motiveUniverse n ψ) i front _ j fs
      (by rw [prefixD]; exact fitPrefix) params crest atIndex fields
  intro vals length ψ familyG front fs fitPrefix fitCtor
  have ctorRefs := (m.wf.consts _ (ConLeche.Env.find?_mem stored)).2.2.1
  change (b.members[i].ctors[j].toConstant.translate n (familyFormals b.numUniverses)).type.constsResolve C = true
    at ctorRefs
  have fitPrefixM : FitsS (teleS M ψ L.prefixVars.length cv.type) front := by
    unfold teleS
    rw [← evalTele_congr_M agree _ ConLeche.ρ₀ resolved]
    exact fitPrefix
  have fitCtorM : FitsS (teleS M ψ (b.numParams+b.members[i].ctors[j].numFields)
      (b.members[i].ctors[j].toConstant.translate n (familyFormals b.numUniverses)).type)
      (front.take b.numParams ++ fs) := by
    unfold teleS
    rw [← evalTele_congr_M agree _ ConLeche.ρ₀ ctorRefs]
    exact fitCtor
  have transfer := (branches i j).transfer fc cc initial owners closure noRole m₀.M M agreeBase literals ψ
  have read : ∀ t (ht : t < b.members.length),
      valueModel.M (n.constant b.members[t].recursor.index) (b.recFormals.map ψ) =
        ((G ψ).fam (split ψ)).leaf t := by
    intro t ht
    have mapped := assign_map_param b.recDistinct length
    simp only [List.map_map,Function.comp_def,ConLeche.Level.eval] at mapped
    change b.recFormals.map ψ = vals at mapped
    change M _ (b.recFormals.map ψ) = _
    rw [mapped]
    exact leaf t ht vals
  exact (branches i j).computeCalls injective fc cc (rc i) rhsClosed valueModel old formers ψ front fs
    ((WD_congr_M agree ConLeche.ρ₀ resolved).mp (graded i ψ)) fitPrefixM fitCtorM m₀.M transfer
    (fun t => ((G ψ).fam (split ψ)).leaf t) read minorAt

end VLean.Core.Families
