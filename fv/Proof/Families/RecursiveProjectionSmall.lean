import Proof.Families.RecursiveCandidateClosure
import Proof.Families.RecursiveUniverseLocality

set_option autoImplicit false
namespace VLean.Core.Families
open CoreSoundness VLean.TermAdmission ConLeche.Model ConLeche.Sem ConLeche.SetModel
open ConLeche.SetTheory ConLeche.SetTheory.Tower

/-- The checked constructor bounds its canonical fields at every sized
candidate of any recorded index sorts, at every universe assignment, once
the family's sort is not always zero. At a zero assignment the bound is
the Prop bound used by the projection guard. -/
theorem RecursiveFrame.candidateFieldsSmall {roles ann Γ b member} (o : RecursiveFrame roles ann Γ b member)
    (family : RecursiveMember roles ann Γ b member) (fixed : withColumns Γ b roles = Γ)
    (fc : Closed b.numUniverses member.former.type) (cc : ∀ c ∈ member.ctors, Closed b.numUniverses c.type)
    {V : Type _} [ConLeche.SetTheory V] {E : ConLeche.Env} (m : EnvModel V E)
    (n : Names) (inj : Function.Injective n.constant) (ag : CoreSoundness.Agreements Γ.1 Γ.2 n E) (owners : OwnersTyped Γ)
    (scope : Locality.Closed Γ.1 Γ.2 (fun i => (E.find? (n.constant i)).isSome = true))
    (fresh : ∀ e ∈ b.entries, E.find? (n.constant e.constant.index) = none)
    (freshIndices : ∀ e ∈ b.entries, Admission.Fresh Γ e.constant.index)
    (noRole : ∀ e ∈ b.entries, roles b e.position = none)
    (ordinary : let name := n.constant member.former.index
      ConLeche.reservedBasisNames.contains name = false ∧ ConLeche.litGuardNames.contains name = false ∧
        ConLeche.natOpName name = false)
    (off : OffBase E m.M) (cover : LfpCover m []) (isorts : List (List ConLeche.Level)) :
    let d := BlockData.ofRun m.M (o.shape n) isorts
    (∃ η, d.w η ≠ 0) → ∀ φ ps, FitsS (d.params φ) ps → ∀ X,
      InTupleSpace (d.w φ) d.toLfp.N (d.toLfp.idx φ ps) X →
      ∀ j, j < member.ctors.length → TeleIn (d.w φ) (d.fields φ 0 j ps (d.toLfp.holes φ ps X)) := by
  intro d nonzero
  let p := o.shape n
  let cv := member.former.translate n (familyFormals b.numUniverses)
  let ci := ConLeche.ConstantInfo.indInfo cv (ConLeche.blockCapsAt p 0 b.recursive)
  obtain ⟨opening,ending,_,_⟩ := o.replay family fixed fc m ag owners scope fresh noRole
  have arity : (o.params ++ o.indices).length = b.numParams + member.numIndices := by
    rw [List.length_append,o.former.paramCount,o.former.indexCount]
  obtain ⟨ds,strip,readFormer,_⟩ := normalizeFormer arity family.formed fc o.former.shift opening ending n m ag
  have previous := transportCons (ci := ci) ag owners (fresh _ (formerEntry family.single))
  -- The bound at an assignment that is read back from its own values.
  have assigned (vs : List Nat) (len : vs.length = p.lps.length) (ps : List V) (X : Nat → V) :
      let φ := ConLeche.Level.assign d.lps vs
      FitsS (d.params φ) ps → InTupleSpace (d.w φ) d.toLfp.N (d.toLfp.idx φ ps) X →
      ∀ j : Fin member.ctors.length, TeleIn (d.w φ) (d.fields φ 0 j ps (d.toLfp.holes φ ps X)) := by
    intro φ fits sized j
    obtain ⟨mF,agree,offF,stageF,atParams⟩ := stageSelectedFormer family.single family.formed fc
      _ _ isorts ds strip n m readFormer ag owners freshIndices noRole (fresh _ (formerEntry family.single))
      ordinary.1 ordinary.2.1 ordinary.2.2 off cover vs ps X fits sized
    have different {k} (ne : ci.name ≠ k) : m.M k = mF.M k := by
      cases hit : E.find? k with
      | none => exact (off _ hit).trans (offF _ ((find?_consC_ne ne).trans hit)).symm
      | some _ => exact agree _ (by rw [hit]; rfl)
    have literals (k) (hk : k ∈ ConLeche.litGuardNames) : m.M k = mF.M k := by
      apply different
      intro eq
      have yes := List.contains_iff_mem.mpr hk
      rw [← eq,show ConLeche.litGuardNames.contains ci.name = false from ordinary.2.1] at yes
      contradiction
    have away : AgreeOff (E.consC ci) p.memberNames m.M mF.M := by
      refine ⟨fun nm _ h => different ?_,fun _ => ⟨literals _ (by decide),literals _ (by decide)⟩,
        fun _ => ⟨literals _ (by decide),literals _ (by decide),literals _ (by decide),
          literals _ (by decide),literals _ (by decide)⟩⟩
      change [ci.name].contains nm = false at h
      simpa [ne_comm] using h
    obtain ⟨minor,erased,_,_,recursive,_,ctor⟩ := o.constructors j
    have bounds := ctor.fixedPointFields family.formed o.former.shift opening o.former.sameLevel
      fc (cc _ (List.getElem_mem ..)) n m mF ag previous stageF agree literals scope φ
    rw [o.former.paramCount] at bounds
    have small := bounds.2 ps fits nonzero
    have order : OrderedBinders (o.params ++ Expr.fvar o.motiveDepth o.motiveType :: o.minors) :=
      (orderedOfLocals o.recursor.localOrder).left.left
    let opened := Classical.choice (ctor.opening order n inj (cc _ (List.getElem_mem ..)))
    obtain ⟨_,_,check,_⟩ := ctor.formed
    have refs := closedCheckResolves mF
      (agreementsAtFormals (Γ := withTypes Γ b roles b.formers) stageF (familyFormals b.numUniverses)).environment
      check (cc _ (List.getElem_mem ..)).1
    have noVar : (member.ctors[j].toConstant.translate n (familyFormals b.numUniverses)).type.hasFvar = false := by
      have go (e : Expr) (h : e.fvb = 0) :
          (term (declarationNames n (familyFormals b.numUniverses)) id e).hasFvar = false := by
        induction e <;> simp_all [Expr.fvb,term,ConLeche.Expr.hasFvar]
      exact go _ (cc _ (List.getElem_mem ..)).1
    have mapped : (familyFormals b.numUniverses).map φ = vs :=
      map_assign_self (familyFormalsDistinct _) len
    have read : appList (mF.M cv.name ((familyFormals b.numUniverses).map φ)) ps =
        d.toLfp.holeVal φ ps X 0 := by
      rw [mapped]; exact atParams
    exact opened.candidateFields inj o.former.paramCount _ _ j.val (List.getElem?_eq_getElem j.isLt)
      isorts away φ ps X fits.length_eq read noVar refs small
  intro φ ps fit X sized j hj
  let vs := d.lps.map φ
  let ψ := ConLeche.Level.assign d.lps vs
  obtain ⟨hw,hp,_,hi,hu,hf,_⟩ := (o.datumLevels cc n m.M isorts).at φ
  have indexEq : d.toLfp.idx ψ ps = d.toLfp.idx φ ps := by
    funext c
    change towerSet (d.u c ψ) (d.ids c ψ ps) = towerSet (d.u c φ) (d.ids c φ ps)
    rw [hu c,hi c]
  have holesEq : d.toLfp.holes ψ ps X = d.toLfp.holes φ ps X := by
    unfold LfpDatum.holes
    apply List.map_congr_left
    intro i _
    change lamTele (d.ids i ψ ps) (fun is => app (X i) (ptAt (d.u i ψ) (mkTower is))) =
      lamTele (d.ids i φ ps) (fun is => app (X i) (ptAt (d.u i φ) (mkTower is)))
    rw [hi i,hu i]
  have fits : FitsS (d.params ψ) ps := by rw [hp]; exact fit
  have sizes : InTupleSpace (d.w ψ) d.toLfp.N (d.toLfp.idx ψ ps) X := by rw [hw,indexEq]; exact sized
  have good := assigned vs (List.length_map ..) ps X fits sizes ⟨j,hj⟩
  change TeleIn (d.w ψ) (d.fields ψ 0 j ps (d.toLfp.holes ψ ps X)) at good
  rwa [hw,hf,holesEq] at good

/-- The Prop bound of the projection guard, at the carrier of the
recorded recursive fixed point. -/
theorem RecursiveFrame.carrierFieldsSmall {roles ann Γ b member} (o : RecursiveFrame roles ann Γ b member)
    (family : RecursiveMember roles ann Γ b member) (fixed : withColumns Γ b roles = Γ)
    (fc : Closed b.numUniverses member.former.type) (cc : ∀ c ∈ member.ctors, Closed b.numUniverses c.type)
    {V : Type _} [ConLeche.SetTheory V] {E : ConLeche.Env} (m : EnvModel V E)
    (n : Names) (inj : Function.Injective n.constant) (ag : CoreSoundness.Agreements Γ.1 Γ.2 n E) (owners : OwnersTyped Γ)
    (scope : Locality.Closed Γ.1 Γ.2 (fun i => (E.find? (n.constant i)).isSome = true))
    (fresh : ∀ e ∈ b.entries, E.find? (n.constant e.constant.index) = none)
    (freshIndices : ∀ e ∈ b.entries, Admission.Fresh Γ e.constant.index)
    (noRole : ∀ e ∈ b.entries, roles b e.position = none)
    (ordinary : let name := n.constant member.former.index
      ConLeche.reservedBasisNames.contains name = false ∧ ConLeche.litGuardNames.contains name = false ∧
        ConLeche.natOpName name = false)
    (off : OffBase E m.M) (cover : LfpCover m []) (isorts : List (List ConLeche.Level)) :
    let d := BlockData.ofRun m.M (o.shape n) isorts
    (∃ η, d.w η ≠ 0) → ∀ φ ps, FitsS (d.params φ) ps → d.w φ = 0 → ∀ j, j < member.ctors.length →
      TeleIn 0 (d.fields φ 0 j ps (d.toLfp.holes φ ps (d.toLfp.carrier φ ps))) := by
  intro d nonzero φ ps fits zero j hj
  have bound := o.candidateFieldsSmall family fixed fc cc m n inj ag owners scope fresh freshIndices noRole
    ordinary off cover isorts nonzero φ ps fits (d.toLfp.carrier φ ps) (ConLeche.SetTheory.lfpTuple_mem _ _ _ _) j hj
  rwa [zero] at bound

end VLean.Core.Families
