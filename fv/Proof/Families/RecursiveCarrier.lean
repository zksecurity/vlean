import Proof.Families.RecursiveAccessible
import Proof.Families.RecursiveCandidate
import Proof.Families.StoredEquation
import Proof.Families.RecursiveUniverseLocality

set_option autoImplicit false
namespace VLean.Core.Families
open CoreSoundness VLean.TermAdmission ConLeche.Model ConLeche.Sem ConLeche.SetModel
open ConLeche.SetTheory ConLeche.SetTheory.Tower

/-- The recursive term certificate supplies accessible constructor
fibres, including function-valued recursive fields. The staged model is
chosen separately for each sized candidate and parameter assignment. -/
theorem RecursiveFrame.prepared {roles ann Γ b member} (o : RecursiveFrame roles ann Γ b member)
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
    (off : OffBase E m.M) (cover : LfpCover m []) :
    ∃ isorts : List (List ConLeche.Level),
      let d := BlockData.ofRun m.M (o.shape n) isorts
      (∀ φ ps, FitsS (d.params φ) ps → ∀ c, c < d.k → TeleIn (d.u c φ) (d.ids c φ ps)) ∧
      ∃ openings : ∀ j : Fin member.ctors.length,
          RecursiveOpening b member member.ctors[j] (withTypes Γ b roles b.formers) o.params o.blockLevel n,
        (∀ j : Fin member.ctors.length,
          (member.ctors[j].toConstant.translate n (familyFormals b.numUniverses)).type.hasFvar = false) ∧
        ∀ vs, vs.length = (o.shape n).lps.length → ∀ ps, let φ := ConLeche.Level.assign d.lps vs
          FitsS (d.params φ) ps → ∀ j : Fin member.ctors.length, ∀ X,
          InTupleSpace (d.w φ) 1 (d.toLfp.idx φ ps) X →
          Nonempty (RecursiveCandidateReading (openings j) m.M
            (preparedFormer b n member.former.type (o.params ++ o.indices) o.result)
            (preparedLevel b n o.result) isorts φ ps X) := by
  obtain ⟨isorts,indices,candidates⟩ := o.candidates family fixed fc cc m n ag owners scope
    fresh freshIndices noRole ordinary off cover
  let d := BlockData.ofRun m.M (o.shape n) isorts
  let cv := member.former.translate n (familyFormals b.numUniverses)
  let ci := ConLeche.ConstantInfo.indInfo cv (ConLeche.blockCapsAt (o.shape n) 0 b.recursive)
  let EF := E.consC ci
  let ΓF := withTypes Γ b roles b.formers
  have order : OrderedBinders (o.params ++ Expr.fvar o.motiveDepth o.motiveType :: o.minors) :=
    (orderedOfLocals o.recursor.localOrder).left.left
  have supplied (j : Fin member.ctors.length) :
      ∃ opening : RecursiveOpening b member member.ctors[j] ΓF o.params o.blockLevel n,
        ∃ u, HasSort ΓF member.ctors[j].type u := by
    obtain ⟨minor,erased,_,_,recursive,_,ctor⟩ := o.constructors j
    exact ⟨Classical.choice (ctor.opening order n inj (cc _ (List.getElem_mem ..))),ctor.formed⟩
  let openings := fun j => Classical.choose (supplied j)
  have closed (j : Fin member.ctors.length) :
      (member.ctors[j].toConstant.translate n (familyFormals b.numUniverses)).type.hasFvar = false :=
    translatedNoFvar _ (cc _ (List.getElem_mem ..)).1
  refine ⟨isorts,indices,openings,closed,?_⟩
  intro vs len ps φ fits j X sized
  obtain ⟨mF,agree,offF,stageF,atParams,fields⟩ := candidates vs ps X fits sized
  have previous := transportCons (ci := ci) ag owners (fresh _ (formerEntry family.single))
  have different {k} (ne : ci.name ≠ k) : m.M k = mF.M k :=
    agreeOutsideFormer agree off offF k ne
  have literals (k) (hk : k ∈ ConLeche.litGuardNames) : m.M k = mF.M k := by
    apply different
    intro eq
    have yes := List.contains_iff_mem.mpr hk
    rw [← eq,show ConLeche.litGuardNames.contains ci.name = false from ordinary.2.1] at yes
    contradiction
  have away (k) (absent : [n.constant member.former.index].contains k = false) : m.M k = mF.M k := by
    apply different
    change n.constant member.former.index ≠ k
    simpa [ne_comm] using absent
  have mapped : (familyFormals b.numUniverses).map φ = vs :=
    map_assign_self (familyFormalsDistinct _) len
  have read : appList (mF.M cv.name ((familyFormals b.numUniverses).map φ)) ps = d.toLfp.holeVal φ ps X 0 := by
    rw [mapped]; exact atParams
  have former := formedShift fc family.formed o.former.shift n mF previous φ
  have shared := (o.former.telescope.sharedLocals mF (agreementsAtFormals (Γ := ΓF) stageF b.recFormals) former).take o.params.length
  rw [List.take_append_length] at shared
  refine ⟨⟨EF,mF,stageF,formedShift (cc _ (List.getElem_mem ..)) (Classical.choose_spec (supplied j))
      (openings j).shift n mF stageF φ,shared,away,literals,read,?_,?_⟩⟩
  · have fit := (fields j).1.fitsS_iff.mpr fits
    rw [o.former.paramCount]
    exact fit
  · dsimp only
    intro nz
    change TeleIn (d.w φ) (evalTele mF.M φ ConLeche.σ₀ member.ctors[j].numFields
      (pushList ps ConLeche.ρ₀) (piBody o.params.length
        (member.ctors[j].toConstant.translate n (familyFormals b.numUniverses)).type))
    rw [o.former.paramCount]
    exact (fields j).2 nz

/-- The selected candidate readings produce one support bound for the
whole recursive family at each positional universe assignment. -/
theorem RecursiveFrame.accessible {roles ann Γ b member} (o : RecursiveFrame roles ann Γ b member)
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
    (off : OffBase E m.M) (cover : LfpCover m []) :
    ∃ isorts : List (List ConLeche.Level),
      let d := BlockData.ofRun m.M (o.shape n) isorts
      (∀ φ ps, FitsS (d.params φ) ps → ∀ c, c < d.k → TeleIn (d.u c φ) (d.ids c φ ps)) ∧
      ∀ vs, vs.length = (o.shape n).lps.length → ∀ ps, let φ := ConLeche.Level.assign d.lps vs
        FitsS (d.params φ) ps → ∃ B, SmallAt (d.w φ) B ∧ d.toLfp.FitAcc φ ps B := by
  obtain ⟨isorts,indices,openings,closed,candidates⟩ := o.prepared family fixed fc cc m n inj ag owners scope
    fresh freshIndices noRole ordinary off cover
  refine ⟨isorts,indices,?_⟩
  intro vs length ps φ fit
  exact recursiveFitAcc openings inj o.former.paramCount closed m.M
    (preparedFormer b n member.former.type (o.params ++ o.indices) o.result)
    (preparedLevel b n o.result) isorts φ ps fit.length_eq (candidates vs length ps fit)

/-- The actual recursive datum has local universe readings, accessible
constructor fibres and the small field sets needed for operator closure. -/
theorem RecursiveFrame.carrierBounds {roles ann Γ b member} (o : RecursiveFrame roles ann Γ b member)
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
    (off : OffBase E m.M) (cover : LfpCover m []) :
    ∃ isorts : List (List ConLeche.Level),
      let d := BlockData.ofRun m.M (o.shape n) isorts
      d.LvLocal ∧
      (∀ φ ps, FitsS (d.params φ) ps → ∀ c, c < d.k → TeleIn (d.u c φ) (d.ids c φ ps)) ∧
      (∀ φ ps, FitsS (d.params φ) ps → ∃ B, SmallAt (d.w φ) B ∧ d.toLfp.FitAcc φ ps B) ∧
      ∀ φ ps, FitsS (d.params φ) ps → d.w φ ≠ 0 → ∀ X,
        InTupleSpace (d.w φ) d.toLfp.N (d.toLfp.idx φ ps) X →
        ∀ c, c < d.k → ∀ j, j < d.nctors c → TeleIn (d.w φ) (d.fields φ c j ps (d.toLfp.holes φ ps X)) := by
  obtain ⟨isorts,indices,openings,closed,candidates⟩ := o.prepared family fixed fc cc m n inj ag owners scope
    fresh freshIndices noRole ordinary off cover
  let d := BlockData.ofRun m.M (o.shape n) isorts
  have locality := o.datumLevels cc n m.M isorts
  refine ⟨isorts,locality,indices,?_,?_⟩
  · apply BlockData.LvLocal.accessibleAtAll locality
    intro vs length ps φ fit
    exact recursiveFitAcc openings inj o.former.paramCount closed m.M
      (preparedFormer b n member.former.type (o.params ++ o.indices) o.result)
      (preparedLevel b n o.result) isorts φ ps fit.length_eq (candidates vs length ps fit)
  · apply BlockData.LvLocal.smallAtAll locality
    intro vs length ps φ fit nz X sized c hc j hj
    have zero : c = 0 := by change c < 1 at hc; omega
    subst c
    have bound : j < member.ctors.length := by simpa [d,BlockData.ofRun,BlockData.ofStored,
      RecursiveFrame.shape,singleBlock,blkMem,List.getD] using hj
    obtain ⟨reading⟩ := candidates vs length ps fit ⟨j,bound⟩ X sized
    exact reading.smallFields inj o.former.paramCount (closed ⟨j,bound⟩) fit.length_eq j
      (List.getElem?_eq_getElem bound) nz

end VLean.Core.Families
