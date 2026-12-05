import Proof.Families.RecursorIota
import Proof.Families.RecursorRecord
import Proof.Families.RecursorSplit

set_option autoImplicit false
namespace VLean.Core.Families
open CoreSoundness VLean.TermAdmission ConLeche.Model ConLeche.Sem ConLeche.SetModel
open ConLeche.SetTheory ConLeche.SetTheory.Tower

/-- Install the checked recursor at its graph-recursive value in a model
that already contains the former, its constructors and their fixed point. -/
theorem RecursorOpening.Checked.installRecursor {ann Γ b member roles} {o : FormerOpening ann Γ b member}
    {r : RecursorOpening o} (h : r.Checked roles) (family : PlainMember roles ann Γ b member)
    (n : Names) (inj : Function.Injective n.constant)
    (fc : Closed b.numUniverses member.former.type) (cc : ∀ c ∈ member.ctors, Closed b.numUniverses c.type)
    (rc : Closed (b.numUniverses+b.large.toNat) member.recursor.type)
    (rr : ∀ c ∈ member.ctors, Closed (b.numUniverses+b.large.toNat) c.rhs)
    {V : Type _} [ConLeche.SetTheory V] {E : ConLeche.Env} (m : EnvModel V E)
    (M₀ : ConLeche.Name → List Nat → V)
    (old : CoreSoundness.Agreements Γ.1 Γ.2 n E)
    (formers : let G := withTypes Γ b roles b.formers; CoreSoundness.Agreements G.1 G.2 n E)
    (ctors : let G := withTypes Γ b roles (b.formers ++ b.constructors); CoreSoundness.Agreements G.1 G.2 n E)
    (formed : let G := withTypes Γ b roles (b.formers ++ b.constructors)
      ∃ u, Core.Check G.1 G.2 member.recursor.type (.sort u))
    (recorded : (BlockData.ofRun M₀ (o.blockShape n) [[]]).toLfp ∈ m.lfpBlocks)
    (cover : LfpCover m []) (read : ∀ j : Fin member.ctors.length, CarrierRead M₀ m.M (o.blockShape n) j)
    (stored : ∀ j : Fin member.ctors.length, E.find? (n.constant member.ctors[j].index) = some (.ctorInfo
      (member.ctors[j].translate n (familyFormals b.numUniverses)) b.numParams member.ctors[j].numFields
      (n.constant member.former.index)))
    (vacant : E.find? (n.constant member.recursor.index) = none)
    (ordinary : let name := n.constant member.recursor.index
      ConLeche.reservedBasisNames.contains name = false ∧ ConLeche.litGuardNames.contains name = false ∧
        ConLeche.natOpName name = false) :
    ∃ out : EnvModel V (E.consC (recursorInfo b member n)),
      AgreeOn E m.M out.M ∧ out.lfpBlocks = m.lfpBlocks ∧ LfpCover out [] := by
  let D := (BlockData.ofRun M₀ (o.blockShape n) [[]]).toLfp
  let cv := member.recursor.translate n b.recFormals
  let ci := recursorInfo b member n
  let F := E.consC ci
  let ΓC := withTypes Γ b roles (b.formers ++ b.constructors)
  have present : 0 < D.k := Nat.zero_lt_succ _
  have split := h.semanticSplit family fc cc rc n m M₀ recorded old formers ctors formed read
  let G := fun ψ => plainRecursorFamily m D recorded present ψ cv.type (b.motiveUniverse n ψ)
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
  have wf := h.recordWF family.single n rc rr m.wf ordinary.2.1 refs
  have ext : EnvExtS E F := .consC m.wf fresh
  have count : D.nctors 0 = member.ctors.length := o.countCtors n
  have size : b.recPrefix = D.nP+1+D.nctors 0 := by
    rw [count]; simp [Block.recPrefix,Block.constructors,family.single,List.zipIdx]; rfl
  have defLv : cv.type.allLevelParamsDefined cv.levelParams = true :=
    templateLevels n b.recFormals member.recursor.type (b.recArity ▸ rc.2.2)
  obtain ⟨_,ds,result⟩ := h.resultType family.single n
  rw [size] at result
  have typed : ConstTy M ci := constTyS_of_rows m fresh refs fun vals _ =>
    ⟨graded _,plainRecursorTyped m D recorded present _ _ _ (split _) result⟩
  have lps (q) (hq : q ∈ D.lps) : q ∈ cv.levelParams := by
    change q ∈ familyFormals b.numUniverses at hq
    change q ∈ b.recFormals; unfold Block.recFormals; split <;> simp [hq]
  have kShape (hk : member.isK = true) : D.nctors 0 ≤ 1 ∧ ∀ j, j < D.nctors 0 → D.nF 0 j = 0 := by
    rw [h.k] at hk
    simp only [Bool.and_eq_true,beq_iff_eq,List.all_eq_true] at hk
    refine ⟨count ▸ Nat.le_of_eq hk.1.2,?_⟩
    intro i hi
    have bound : i < member.ctors.length := count ▸ hi
    exact (congrArg Prod.snd (o.ctorAt n i bound)).trans (hk.2 _ (List.getElem_mem bound))
  have laws (φ) (j : Fin member.ctors.length) :
      RecRuleLaw F M φ cv.name cv b.recPrefix b.recPrefix member.isK (blockRule b n member.ctors[j]) := by
    let rl := blockRule b n member.ctors[j]
    obtain ⟨eq⟩ := h.equation j
    have rclosed := rr member.ctors[j] (List.getElem_mem j.isLt)
    obtain ⟨syn⟩ := family.constructorSyntax n inj _ _ cc j j.isLt
    have iota := eq.iota h family n fc cc rc rclosed m M₀ old formers (read j) syn recorded split
      ext agree leaf (stored j) refs (fun ψ => (graded ψ).1) φ
    have fit := h.ruleFit family.single n m M₀ rfl recorded (cover.own D recorded) family.indexFree
      refs defLv (fun ψ => (graded ψ).1) split ext agree φ j
    have ct := o.ctorAt n j j.isLt
    have extra := plainRuleExtra m D recorded present cv (b.motiveUniverse n) ext wf agree (cover.own D recorded)
      refs defLv result split φ (j := j.val) (by rw [count]; exact j.isLt) (rl := rl) (congrArg (fun z => z.1.name) ct).symm
      (congrArg Prod.snd ct).symm rfl family.indexFree lps kShape (by
        change GenIota F M φ cv.name cv (D.nP+1+D.nctors 0) (D.nP+1+D.nctors 0) rl
        rw [← size]; exact iota)
    apply recRuleLawS_of (Nat.le_refl _) _ iota _ fit
    · intro us len
      refine ⟨?_,fun _ _ nested => nomatch nested⟩
      have defined : rl.rhs.allLevelParamsDefined cv.levelParams = true :=
        templateLevels n _ _ (b.recArity ▸ rclosed.2.2)
      apply (WD_instLevels_assign len defined ConLeche.ρ₀).mpr
      apply (WD_congr_M agree ConLeche.ρ₀ (eq.syntax h family.single n refs).1).mp
      exact eq.denoted h rc rclosed n _ (graded _).1
    · rw [size]; exact extra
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
