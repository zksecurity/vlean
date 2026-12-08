import Proof.Families.RecursiveCallReadout
import Proof.Families.RecursiveCallTarget
import Proof.Families.RecursiveWalkedIndexFit
import ConLeche.Model.Inductives.ClassGen

set_option autoImplicit false
namespace VLean.Core.Families
open CoreSoundness ConLeche.Model ConLeche.Sem ConLeche.SetModel ConLeche.SetTheory
open ConLeche.SetTheory.Tower

variable {V : Type _} [ConLeche.SetTheory V]

/-- The selected call's argument slots are above every constructor
field, as well as every free variable in its walked expression. -/
def RecursiveCallInfo.argumentBase {ann Γ b member params depth motive recApplied}
    (info : RecursiveCallInfo ann Γ b member params depth motive recApplied)
    {ctor level names} (opening : RecursiveOpening b member ctor Γ params level names) : Nat :=
  max (params.length+1+ctor.numFields)
    (opening.walkedTerm (closeArguments info.arguments info.argumentDomains info.terminal)).fvarRange

noncomputable def RecursiveCallInfo.generated {ann Γ b member params depth motive recApplied}
    (info : RecursiveCallInfo ann Γ b member params depth motive recApplied)
    {ctor level names} (opening : RecursiveOpening b member ctor Γ params level names)
    (M : ConLeche.Name → List Nat → V) (φ : ConLeche.Name → Nat) (ps fs : List V) : GenIh V :=
  let e := opening.walkedTerm (closeArguments info.arguments info.argumentDomains info.terminal)
  let base := info.argumentBase opening
  let ds := recursiveSpineDomains M φ info.arguments.length base e
  let frame := blockFrame params.length 1 ps [] (fs.take info.position)
  { t := 0, n := ds.length, tele := recursiveArgumentTele base ds frame,
    is := fun values => (openRestE e base info.arguments.length).getAppArgs.map
      (fun index => evalF M φ index (ConLeche.Model.Rules.setFList frame base values)),
    x := fun values => appList (fs.getD info.position empty) values }

/-- The generated call reads exactly its checked field's walked domain
at every candidate hole assignment. -/
theorem RecursiveCallInfo.generatedDomain {ann Γ b member params depth motive recApplied}
    (info : RecursiveCallInfo ann Γ b member params depth motive recApplied)
    {ctor level names} (opening : RecursiveOpening b member ctor Γ params level names)
    (injective : Function.Injective names.constant) (annotation : opening.annotation = ann)
    (minimum : opening.minimumDepth = depth)
    (hit : opening.walkedDomains[info.position]? =
      some (closeArguments info.arguments info.argumentDomains info.terminal))
    (valid : info.position < ctor.numFields)
    (M : ConLeche.Name → List Nat → V) (φ : ConLeche.Name → Nat) (ps fs hs : List V) :
    let q := info.generated opening M φ ps fs
    evalF M φ (opening.walkedTerm (closeArguments info.arguments info.argumentDomains info.terminal))
      (blockFrame params.length 1 ps hs (fs.take info.position)) =
        piTele q.tele (fun values => appList (hs.getD 0 empty) (q.is values)) := by
  intro q
  have view : RecursiveFieldView opening.annotation Γ b member params opening.minimumDepth
      info.domain info.terminal info.arguments info.argumentDomains info.cursor := by
    rw [annotation,minimum]; exact info.view
  apply opening.callDomainAtPrefix injective view info.result hit (info.argumentBase opening)
  · exact Nat.le_trans (by omega) (Nat.le_max_left _ _)
  · exact ConLeche.Expr.fvarsBelow_iff.mpr (Nat.le_max_right _ _)

/-- Index readings chosen at the empty-hole frame still fit at every
sized candidate, using the checked endpoint of the same field view. -/
theorem RecursiveCallInfo.generatedIndexFit {ann Γ b member params depth motive recApplied}
    (info : RecursiveCallInfo ann Γ b member params depth motive recApplied)
    {ctor level names} (opening : RecursiveOpening b member ctor Γ params level names)
    (injective : Function.Injective names.constant) (numParams : params.length = b.numParams)
    (annotation : opening.annotation = ann) (minimum : opening.minimumDepth = depth)
    (walkedHit : opening.walkedDomains[info.position]? =
      some (closeArguments info.arguments info.argumentDomains info.terminal))
    (domainHit : opening.fieldDomains[info.position]? = some info.domain)
    (valid : info.position < ctor.numFields)
    {E : ConLeche.Env} (m : EnvModel V E) (ag : Agreements Γ.1 Γ.2 names E)
    (φ : ConLeche.Name → Nat)
    (formed : FormedAt m.M φ (declarationNames names b.recFormals) emptyWorld ConLeche.σ₀ opening.shifted)
    (shared : SharedLocals m.M φ (declarationNames names b.recFormals) emptyWorld ConLeche.σ₀ params)
    (M : ConLeche.Name → List Nat → V) (normal : ConLeche.Expr) (result : ConLeche.Level)
    (isorts : List (List ConLeche.Level))
    (agree : ∀ c, [names.constant member.former.index].contains c = false → M c = m.M c)
    (literals : ∀ c ∈ ConLeche.litGuardNames, M c = m.M c)
    (ps fs : List V) (X : Nat → V) (count : ps.length = b.numParams)
    (read : let d := BlockData.ofRun M (singleBlock b member names normal result) isorts
      appList (m.M (names.constant member.former.index) ((familyFormals b.numUniverses).map φ)) ps =
        d.toLfp.holeVal φ ps X 0)
    (sized : let d := BlockData.ofRun M (singleBlock b member names normal result) isorts
      InTupleSpace (d.w φ) d.toLfp.N (d.toLfp.idx φ ps) X)
    (fit : FitsS (evalTele m.M φ ConLeche.σ₀ (params.length+info.position) ConLeche.ρ₀
      (term (declarationNames names b.recFormals) emptyWorld.index opening.shifted))
        (ps ++ fs.take info.position)) :
    let d := BlockData.ofRun M (singleBlock b member names normal result) isorts
    let q := info.generated opening M φ ps fs
    ∀ values, FitsS q.tele values → FitsS (d.ids 0 φ ps) (q.is values) := by
  intro d q values fits
  have view : RecursiveFieldView opening.annotation Γ b member params opening.minimumDepth
      info.domain info.terminal info.arguments info.argumentDomains info.cursor := by
    rw [annotation,minimum]; exact info.view
  let e := opening.walkedTerm (closeArguments info.arguments info.argumentDomains info.terminal)
  let base := info.argumentBase opening
  let ds := recursiveSpineDomains M φ info.arguments.length base e
  let source := blockFrame params.length 1 ps [] (fs.take info.position)
  let candidate := blockFrame params.length 1 ps (d.toLfp.holes φ ps X) (fs.take info.position)
  let R : FrameRel V := fun σ τ => ∀ z, ¬ (params.length ≤ z ∧ z < params.length+1) → σ z = τ z
  have off : R.AgreesOff (fun z => params.length ≤ z ∧ z < params.length+1) := fun _ _ h => h
  have related : R source candidate := liftRelAgreesOff params.length 1 ps (fs.take info.position)
    (fun _ _ => True) source candidate ⟨[],d.toLfp.holes φ ps X,trivial,rfl,rfl⟩
  obtain ⟨raw,last,strip,invariant⟩ := opening.argumentDomainInvariants injective walkedHit
    (view.opens.walkedArgumentDomains view.independentDomains) M φ
  have input := recursiveSpineInputs M φ (fun z => params.length ≤ z ∧ z < params.length+1)
    info.arguments.length base e last raw strip
    (fun D mem ρ => (invariant D mem ρ).mono (fun _ allowed => allowed.1))
    (fun z before => by have bound := Nat.le_max_left (params.length+1+ctor.numFields) e.fvarRange; change params.length+1+ctor.numFields ≤ base at bound; omega) R off
  have candidateFit := (recursiveArgumentTeleEq R (fun _ => True) base ds input source candidate related).fitsS_iff.mp fits
  have reached := recursiveArgumentReach base ds candidate values candidateFit
  have parameters : d.nP = params.length := numParams.symm
  have reached' : SpineReach base ds (blockFrame d.nP d.k ps (d.toLfp.holes φ ps X) (fs.take info.position))
      (ConLeche.Model.Rules.setFList candidate base values) := by
    simpa only [parameters,show d.k = 1 from rfl] using reached
  have fitIndices := opening.walkedIndexFit injective numParams m ag φ formed shared domainHit view info.result
    M normal result isorts agree literals ps (fs.take info.position) X count read sized fit base
    (Nat.le_trans (by omega) (Nat.le_max_left _ _)) _ reached'
  have sameValues : q.is values = (openRestE e base info.arguments.length).getAppArgs.map
      (fun index => evalF M φ index (ConLeche.Model.Rules.setFList candidate base values)) := by
    apply List.map_congr_left
    intro index mem
    exact constOnF_of_nestOcc off ((opening.callTarget injective view info.result base (by
      dsimp [base,RecursiveCallInfo.argumentBase]; omega)).2.2 index mem)
      _ _ (setFListAgreesOff _ source candidate related base values)
  rw [sameValues]
  exact fitIndices

end VLean.Core.Families
