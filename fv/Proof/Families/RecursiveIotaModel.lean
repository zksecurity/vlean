import Proof.Families.RecursiveIota
import Proof.Families.RecursiveCallSpines
import Proof.Families.RecursiveCallsCompute
import Proof.Families.RecursiveSupport
import Proof.Families.RecursiveRevalue

set_option autoImplicit false
namespace VLean.Core.Families
open CoreSoundness VLean.TermAdmission ConLeche.Model ConLeche.Sem ConLeche.SetModel ConLeche.SetTheory
open ConLeche.SetTheory.Tower
variable {V : Type _} [ConLeche.SetTheory V]

/-- The actual closed calls of the certificate give the recursive iota
law at the selected recursor value. Every semantic call spine fits. -/
theorem RecursiveFrame.iota {ann Γ b member roles} (o : RecursiveFrame roles ann Γ b member)
    (family : RecursiveMember roles ann Γ b member) (n : Names) (injective : Function.Injective n.constant)
    (branches : ∀ j : Fin member.ctors.length, RecursiveBranchReadout o n j) (j : Fin member.ctors.length)
    (openFormer : Opens ann Γ false 0 o.shifted (o.params ++ o.indices) (o.paramDomains ++ o.indexDomains) o.terminal)
    (endFormer : Reduces Γ o.terminal (.sort o.result))
    (fc : Closed b.numUniverses member.former.type) (cc : ∀ c ∈ member.ctors, Closed b.numUniverses c.type)
    (rc : Closed (b.numUniverses+b.large.toNat) member.recursor.type)
    (rhsClosed : Closed (b.numUniverses+b.large.toNat) member.ctors[j].rhs)
    {E C F : ConLeche.Env} (m₀ : EnvModel V E) (m : EnvModel V C) (isorts : List (List ConLeche.Level))
    (initial : Agreements Γ.1 Γ.2 n E) (old : Agreements Γ.1 Γ.2 n C)
    (formers : let G := withTypes Γ b roles b.formers; Agreements G.1 G.2 n C)
    (owners : OwnersTyped Γ)
    (closure : Locality.Closed Γ.1 Γ.2 (fun c => (E.find? (n.constant c)).isSome = true))
    (freshIndices : ∀ e ∈ b.entries, Admission.Fresh Γ e.constant.index)
    (noRole : ∀ e ∈ b.entries, roles b e.position = none)
    (fresh : E.find? (n.constant member.former.index) = none)
    (ordinary : let name := n.constant member.former.index
      ConLeche.reservedBasisNames.contains name = false ∧ ConLeche.litGuardNames.contains name = false ∧
        ConLeche.natOpName name = false)
    (base : OffBase E m₀.M) (cover : LfpCover m₀ [])
    (recorded : (BlockData.ofRun m₀.M (o.shape n) isorts).toLfp ∈ m.lfpBlocks)
    (own : LfpOwn C (BlockData.ofRun m₀.M (o.shape n) isorts).toLfp)
    (foundFormer : C.find? (n.constant member.former.index) = some
      (.indInfo (member.former.translate n (familyFormals b.numUniverses)) (ConLeche.blockCapsAt (o.shape n) 0 b.recursive)))
    (split : ∀ ψ, (recursiveRecursorFamily m _ recorded (Nat.zero_lt_succ _) ψ
      (member.recursor.translate n b.recFormals).type (b.motiveUniverse n ψ)
        (recursiveBranchCalls branches m₀.M ψ)).Split)
    (extended : EnvExtS C F) {M : ConLeche.Name → List Nat → V} (agree : AgreeOn C m.M M)
    (agreeBase : AgreeOn E m₀.M M) (literals : ∀ c ∈ ConLeche.litGuardNames, m₀.M c = M c)
    (leaf : ∀ vals : List Nat, let ψ := ConLeche.Level.assign b.recFormals vals
      M (n.constant member.recursor.index) vals =
        ((recursiveRecursorFamily m _ recorded (Nat.zero_lt_succ _) ψ
          (member.recursor.translate n b.recFormals).type (b.motiveUniverse n ψ)
            (recursiveBranchCalls branches m₀.M ψ)).fam (split ψ)).leaf 0)
    (stored : C.find? (n.constant member.ctors[j].index) = some (.ctorInfo
      (member.ctors[j].translate n (familyFormals b.numUniverses)) b.numParams member.ctors[j].numFields
      (n.constant member.former.index)))
    (resolved : (member.recursor.translate n b.recFormals).type.constsResolve C = true)
    (graded : ∀ ψ, WellDenoted m.M ψ ConLeche.σ₀ ConLeche.ρ₀ (member.recursor.translate n b.recFormals).type)
    (φ : ConLeche.Name → Nat) :
    GenIotaLaw F M φ (n.constant member.recursor.index) (member.recursor.translate n b.recFormals)
      (b.recPrefix+member.numIndices) b.recPrefix (blockRule b n member.ctors[j]) := by
  let D := (BlockData.ofRun m₀.M (o.shape n) isorts).toLfp
  let cv := member.recursor.translate n b.recFormals
  let G := fun ψ => recursiveRecursorFamily m D recorded (Nat.zero_lt_succ _) ψ cv.type
    (b.motiveUniverse n ψ) (recursiveBranchCalls branches m₀.M ψ)
  let valueModel := revalueModel m M agree
  have arity : D.nctors 0 = member.ctors.length := by change (member.ctors.map _).length = _; simp
  have prefixSize : o.prefixVars.length = D.nP+1+D.nctors 0 := by
    rw [o.prefixLength family.single,arity]
    simp [Block.recPrefix,Block.constructors,family.single,List.zipIdx]; rfl
  have crest (ψ front) := o.callCrest n branches family openFormer endFormer fc cc isorts m₀ injective
    initial owners closure freshIndices noRole fresh ordinary base cover ψ front
  apply o.iotaOfComputation family n j branches (cc _ (List.getElem_mem ..)) rc rhsClosed m m₀.M isorts formers
    recorded own split extended agree leaf ?_ ?_ stored resolved graded φ
  · intro vals length ψ familyG front fs fitPrefix fitCtor
    have ctorRefs := (m.wf.consts _ (ConLeche.Env.find?_mem stored)).2.2.1
    change (member.ctors[j].translate n (familyFormals b.numUniverses)).type.constsResolve C = true at ctorRefs
    have fitPrefixM : FitsS (teleS M ψ o.prefixVars.length cv.type) front := by
      unfold teleS
      rw [← evalTele_congr_M agree _ ConLeche.ρ₀ resolved]
      exact fitPrefix
    have fitCtorM : FitsS (teleS M ψ (b.numParams+member.ctors[j].numFields)
        (member.ctors[j].translate n (familyFormals b.numUniverses)).type) (front.take b.numParams ++ fs) := by
      unfold teleS
      rw [← evalTele_congr_M agree _ ConLeche.ρ₀ ctorRefs]
      exact fitCtor
    have transfer := (branches j).transfer family fc (cc _ (List.getElem_mem ..)) initial owners closure noRole
      m₀.M M agreeBase literals ψ
    have recRead : M (n.constant member.recursor.index) (b.recFormals.map ψ) = ((G ψ).fam (split ψ)).leaf 0 := by
      have mapped := assign_map_param b.recDistinct length
      simp only [List.map_map,Function.comp_def,ConLeche.Level.eval] at mapped
      change b.recFormals.map ψ = vals at mapped
      rw [mapped]
      exact leaf vals
    have computes := (branches j).computeCalls family openFormer injective fc (cc _ (List.getElem_mem ..)) rc rhsClosed
      valueModel old formers resolved ψ front fs ((WD_congr_M agree ConLeche.ρ₀ resolved).mp (graded ψ))
      fitPrefixM fitCtorM m₀.M transfer (((G ψ).fam (split ψ)).leaf 0) recRead
    have targets : ∀ q ∈ (branches j).generated m₀.M ψ (front.take b.numParams) fs, q.t = 0 := by
      intro q mem
      obtain ⟨info,inside,rfl⟩ := List.mem_map.mp mem
      rfl
    have same := List.map_congr_left (l := (branches j).generated m₀.M ψ (front.take b.numParams) fs)
      (fun q mem => congrArg (fun t => lamTele q.tele (fun bs =>
        appList (((G ψ).fam (split ψ)).leaf t) (front ++ q.is bs ++ [q.x bs]))) (targets q mem).symm)
    rw [same] at computes
    exact computes
  · intro vals length ψ datum familyG front ix fs fitPrefix params indices fields
    have atIndex : ptAt (D.u 0 ψ) (mkTower ix) ∈ˢ D.idx ψ (front.take b.numParams) 0 := by
      let C₀ := (G ψ).C
      exact TgtCls.idx_of_mem_Is (C₀.tupOf_mem_Is (c := 0) ⟨trivial,params⟩ indices)
    apply o.callFits family openFormer endFormer fc rc n branches m₀ m isorts initial old recorded foundFormer
      ψ (graded ψ) (b.motiveUniverse n ψ) front _ j fs ?_ params (crest ψ front) atIndex fields
    rw [← prefixSize]
    exact fitPrefix

end VLean.Core.Families
