import Proof.Families.RecursiveFit
import Proof.Families.RecursiveIotaModel
import Proof.Families.RecursiveRecursorRecord
import Proof.Families.RecursiveSemanticSplit

set_option autoImplicit false
namespace VLean.Core.Families
open CoreSoundness VLean.TermAdmission ConLeche.Model ConLeche.Sem ConLeche.SetModel
open ConLeche.SetTheory ConLeche.SetTheory.Tower

/-- Install the checked recursor at its graph-recursive value in a model
that already contains the former, its constructors and their fixed point.
The full-equation denotation is supplied separately from the iota computation. -/
theorem RecursiveFrame.installRecursorOfDenoted {ann Γ b member roles} (o : RecursiveFrame roles ann Γ b member)
    (family : RecursiveMember roles ann Γ b member)
    (openFormer : Opens ann Γ false 0 o.shifted (o.params ++ o.indices) (o.paramDomains ++ o.indexDomains) o.terminal)
    (endFormer : Reduces Γ o.terminal (.sort o.result))
    (n : Names) (inj : Function.Injective n.constant)
    (branches : ∀ j : Fin member.ctors.length, RecursiveBranchReadout o n j)
    (fc : Closed b.numUniverses member.former.type) (cc : ∀ c ∈ member.ctors, Closed b.numUniverses c.type)
    (rc : Closed (b.numUniverses+b.large.toNat) member.recursor.type)
    (rr : ∀ c ∈ member.ctors, Closed (b.numUniverses+b.large.toNat) c.rhs)
    {V : Type _} [ConLeche.SetTheory V] {E E₀ : ConLeche.Env} (m : EnvModel V E) (m₀ : EnvModel V E₀)
    (initial : Agreements Γ.1 Γ.2 n E₀) (isorts : List (List ConLeche.Level))
    (old : CoreSoundness.Agreements Γ.1 Γ.2 n E)
    (formers : let G := withTypes Γ b roles b.formers; CoreSoundness.Agreements G.1 G.2 n E)
    (ctors : let G := withTypes Γ b roles (b.formers ++ b.constructors); CoreSoundness.Agreements G.1 G.2 n E)
    (formed : let G := withTypes Γ b roles (b.formers ++ b.constructors)
      ∃ u, Core.Check G.1 G.2 member.recursor.type (.sort u))
    (recorded : (BlockData.ofRun m₀.M (o.shape n) isorts).toLfp ∈ m.lfpBlocks)
    (cover : LfpCover m [])
    (foundFormer : E.find? (n.constant member.former.index) = some
      (.indInfo (member.former.translate n (familyFormals b.numUniverses))
        (ConLeche.blockCapsAt (o.shape n) 0 b.recursive)))
    (stored : ∀ j : Fin member.ctors.length, E.find? (n.constant member.ctors[j].index) = some (.ctorInfo
      (member.ctors[j].translate n (familyFormals b.numUniverses)) b.numParams member.ctors[j].numFields
      (n.constant member.former.index)))
    (vacant : E.find? (n.constant member.recursor.index) = none)
    (ordinary : let name := n.constant member.recursor.index
      ConLeche.reservedBasisNames.contains name = false ∧ ConLeche.litGuardNames.contains name = false ∧
        ConLeche.natOpName name = false)
    (owners : OwnersTyped Γ)
    (closure : Locality.Closed Γ.1 Γ.2 (fun c => (E₀.find? (n.constant c)).isSome = true))
    (freshIndices : ∀ e ∈ b.entries, Admission.Fresh Γ e.constant.index)
    (noRole : ∀ e ∈ b.entries, roles b e.position = none)
    (freshFormer : E₀.find? (n.constant member.former.index) = none)
    (formerOrdinary : let name := n.constant member.former.index
      ConLeche.reservedBasisNames.contains name = false ∧ ConLeche.litGuardNames.contains name = false ∧
        ConLeche.natOpName name = false)
    (base : OffBase E₀ m₀.M) (coverBase : LfpCover m₀ [])
    (basePresent : ∀ k, (E₀.find? k).isSome = true → (E.find? k).isSome = true)
    (agreeBase : AgreeOn E₀ m₀.M m.M) (literals : ∀ c ∈ ConLeche.litGuardNames, m₀.M c = m.M c)
    (denoted : ∀ (M : ConLeche.Name → List Nat → V), AgreeOn E m.M M →
      (∀ vals : List Nat, let ψ := ConLeche.Level.assign b.recFormals vals
        M (n.constant member.recursor.index) vals =
          ((recursiveRecursorFamily m _ recorded (Nat.zero_lt_succ _) ψ
            (member.recursor.translate n b.recFormals).type (b.motiveUniverse n ψ)
              (recursiveBranchCalls branches m₀.M ψ)).fam
            (o.semanticSplit family openFormer endFormer fc cc rc n inj branches m₀ m initial old formers ctors formed
              isorts recorded foundFormer stored owners closure freshIndices noRole freshFormer formerOrdinary
              base coverBase agreeBase literals ψ)).leaf 0) →
      ∀ ψ (j : Fin member.ctors.length), WellDenoted M ψ ConLeche.σ₀ ConLeche.ρ₀ (blockRule b n member.ctors[j]).rhs) :
    ∃ out : EnvModel V (E.consC (recursiveRecursorInfo b member n)),
      AgreeOn E m.M out.M ∧ out.lfpBlocks = m.lfpBlocks ∧ LfpCover out [] := by
  let D := (BlockData.ofRun m₀.M (o.shape n) isorts).toLfp
  let cv := member.recursor.translate n b.recFormals
  let ci := recursiveRecursorInfo b member n
  let F := E.consC ci
  let ΓC := withTypes Γ b roles (b.formers ++ b.constructors)
  have present : 0 < D.k := Nat.zero_lt_succ _
  have split := o.semanticSplit family openFormer endFormer fc cc rc n inj branches m₀ m initial old formers ctors formed
    isorts recorded foundFormer stored owners closure freshIndices noRole freshFormer formerOrdinary
    base coverBase agreeBase literals
  let G := fun ψ => recursiveRecursorFamily m D recorded present ψ cv.type (b.motiveUniverse n ψ) (recursiveBranchCalls branches m₀.M ψ)
  let L := fun vs => let ψ := ConLeche.Level.assign cv.levelParams vs; ((G ψ).fam (split ψ)).leaf 0
  let M := MWith m.M ci.name L
  have fresh : E.find? ci.name = none := vacant
  have agree : AgreeOn E m.M M := agreeOn_MWith L fresh
  have leaf (vs : List Nat) : M cv.name vs = L vs := congrFun (MWith_self ..) vs
  have ag := agreementsAtFormals (Γ := ΓC) ctors b.recFormals
  obtain ⟨u,ck⟩ := formed
  have check : HasSort ΓC member.recursor.type u := ⟨_,ck,Or.inl rfl⟩
  have graded := check.closedDenotation m ag rc
  have refs : cv.type.constsResolve E = true := closedCheckResolves m ag.environment ck rc.1
  have wf := o.recordWF n branches family.single rc rr m.wf ordinary.2.1 refs
  have ext : EnvExtS E F := .consC m.wf fresh
  have count : D.nctors 0 = member.ctors.length := by change (member.ctors.map _).length = _; simp
  have size : b.recPrefix = D.nP+1+D.nctors 0 := by
    rw [count]; simp [Block.recPrefix,Block.constructors,family.single,List.zipIdx]; rfl
  have defLv : cv.type.allLevelParamsDefined cv.levelParams = true :=
    templateLevels n b.recFormals member.recursor.type (b.recArity ▸ rc.2.2)
  obtain ⟨ds,result⟩ := o.resultType family.single n
  have idx : member.numIndices = D.nIdx 0 := rfl
  rw [size,idx] at result
  have typed : ConstTy M ci := constTyS_of_rows m fresh refs fun vals _ =>
    ⟨graded _,recursiveRecursorTyped m D recorded present _ _ _ _ (split _) result⟩
  have lps (q) (hq : q ∈ D.lps) : q ∈ cv.levelParams := by
    change q ∈ familyFormals b.numUniverses at hq
    change q ∈ b.recFormals; unfold Block.recFormals; split <;> simp [hq]
  have kShape (hk : member.isK = true) : D.nctors 0 ≤ 1 ∧ ∀ j, j < D.nctors 0 → D.nF 0 j = 0 := by
    rw [o.eliminates.isK] at hk
    simp only [Bool.and_eq_true,beq_iff_eq,List.all_eq_true] at hk
    refine ⟨count ▸ Nat.le_of_eq hk.1.2,?_⟩
    intro i hi
    have bound : i < member.ctors.length := count ▸ hi
    exact (congrArg Prod.snd (o.ctorAt n ⟨i,bound⟩)).trans (hk.2 _ (List.getElem_mem bound))
  have laws (φ) (j : Fin member.ctors.length) :
      RecRuleLaw F M φ cv.name cv (b.recPrefix+member.numIndices) b.recPrefix member.isK (blockRule b n member.ctors[j]) := by
    let rl := blockRule b n member.ctors[j]
    have ctorClosed := cc member.ctors[j] (List.getElem_mem j.isLt)
    have rclosed := rr member.ctors[j] (List.getElem_mem j.isLt)
    have own := cover.own D recorded
    have agreeWhole : AgreeOn E₀ m₀.M M := fun k h => (agreeBase k h).trans (agree k (by
      exact basePresent k h))
    have literalsWhole : ∀ k ∈ ConLeche.litGuardNames, m₀.M k = M k := by
      intro k hk
      apply (literals k hk).trans
      have different : ci.name ≠ k := by
        intro eq
        have yes := List.contains_iff_mem.mpr hk
        rw [← eq,show ConLeche.litGuardNames.contains ci.name = false from ordinary.2.1] at yes
        contradiction
      exact (MWith_ne m.M L different.symm).symm
    have iota := o.iota family n inj branches j openFormer endFormer fc cc rc rclosed m₀ m isorts initial old formers
      owners closure freshIndices noRole freshFormer formerOrdinary base coverBase recorded own foundFormer split
      ext agree agreeWhole literalsWhole leaf (stored j) refs (fun ψ => (graded ψ).1) φ
    have fit := o.ruleFit family n j openFormer endFormer fc ctorClosed rc m₀ m isorts initial old formers recorded own
      (recursiveBranchCalls branches m₀.M) split (stored j) foundFormer refs defLv (fun ψ => (graded ψ).1) ext agree φ
    have ct := o.ctorAt n j
    have extra := recursiveRuleExtra m D recorded present cv (b.motiveUniverse n) (recursiveBranchCalls branches m₀.M) ext wf agree own
      refs defLv result split φ (j := j.val) (by rw [count]; exact j.isLt) (rl := rl) (congrArg (·.1.name) ct).symm
      (congrArg Prod.snd ct).symm rfl lps kShape (by
        change GenIota F M φ cv.name cv (D.nP+1+D.nctors 0+D.nIdx 0) (D.nP+1+D.nctors 0) rl
        rw [← size,← idx]; exact iota)
    apply recRuleLawS_of (Nat.le_add_right ..) _ iota _ fit
    · intro us len
      refine ⟨?_,fun _ _ nested => nomatch nested⟩
      have defined : rl.rhs.allLevelParamsDefined cv.levelParams = true :=
        templateLevels n _ _ (b.recArity ▸ rclosed.2.2)
      apply (WD_instLevels_assign len defined ConLeche.ρ₀).mpr
      exact denoted M agree leaf _ j
    · rw [size,idx]; exact extra
  have nonreserved {k : ConLeche.Name} (atPin : ConLeche.reservedBasisNames.contains k = true) : ci.name ≠ k := by
    intro same; rw [← same] at atPin; exact Bool.noConfusion (ordinary.1.symm.trans atPin)
  obtain ⟨out,model,blocks⟩ := m.basisCons_exists consTransport (c₀ := ci) L fresh wf ordinary.2.2
    (fun _ _ _ e => nomatch e) (Or.inl (fun _ e => nomatch e))
    (fun v i p k rs same rule mem => by
      change ConLeche.ConstantInfo.recInfo _ _ _ _ _ = .recInfo v i p k rs at same
      obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := ConLeche.ConstantInfo.recInfo.inj same
      obtain ⟨j,rfl⟩ := ruleAtOrdinal mem
      exact ⟨_,_,_,_,stored j⟩)
    (fun pinned => False.elim (Bool.noConfusion (ordinary.1.symm.trans pinned)))
    typed (CtorArity.of_not_ctor (fun _ _ _ _ e => nomatch e))
    (natHeadsS_cons_offNat m.laws.nat_heads agree (nonreserved (by decide)) (nonreserved (by decide)) (nonreserved (by decide)))
    (eqLawS_cons_fresh m.laws.eq_law agree (nonreserved (by decide)))
    (recRulesS_cons consTransport m fresh wf agree fun φ v i p k rs same rule mem => by
      change ConLeche.ConstantInfo.recInfo _ _ _ _ _ = .recInfo v i p k rs at same
      obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := ConLeche.ConstantInfo.recInfo.inj same
      obtain ⟨j,rfl⟩ := ruleAtOrdinal mem
      exact laws φ j)
  exact ⟨out,model ▸ agree,blocks,cover.consValue fresh blocks (fun _ _ e => nomatch e) (fun _ _ _ _ e => nomatch e)⟩

end VLean.Core.Families
