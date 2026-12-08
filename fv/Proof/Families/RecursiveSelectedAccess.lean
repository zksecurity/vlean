import Proof.Families.RecursiveCandidateReading
import Proof.Families.RecursiveFunctionField
import Proof.Families.RecursiveWalkSelection
import Proof.Families.RecursiveWalkConstancy

set_option autoImplicit false
namespace VLean.Core.Families
open CoreSoundness ConLeche.Model ConLeche.Sem ConLeche.SetModel ConLeche.SetTheory
open ConLeche.SetTheory.Tower

/-- Each selected field walk is accessible at every reached constructor
prefix. Recursive endpoints use the typing model of each candidate;
plain and erased fields use their hole-free readings. -/
theorem FieldWalk.candidateAccessible {b member ctor Γ params level names}
    (opening : RecursiveOpening b member ctor Γ params level names)
    (injective : Function.Injective names.constant) (numParams : params.length = b.numParams)
    (closed : (ctor.toConstant.translate names (familyFormals b.numUniverses)).type.hasFvar = false)
    {V : Type _} [ConLeche.SetTheory V] (M : ConLeche.Name → List Nat → V)
    (normal : ConLeche.Expr) (result : ConLeche.Level) (isorts : List (List ConLeche.Level))
    (φ : ConLeche.Name → Nat) (ps : List V) (count : ps.length = b.numParams)
    (candidates : ∀ X, InTupleSpace
      ((BlockData.ofRun M (singleBlock b member names normal result) isorts).w φ) 1
      ((BlockData.ofRun M (singleBlock b member names normal result) isorts).toLfp.idx φ ps) X →
      Nonempty (RecursiveCandidateReading opening M normal result isorts φ ps X))
    {i : Nat} (bound : i < ctor.numFields) {field domain walked : Expr}
    (domainAt : opening.fieldDomains[i]? = some domain) (walkedAt : opening.walkedDomains[i]? = some walked)
    (walk : FieldWalk opening.annotation Γ b member params opening.minimumDepth opening.recursiveFields field domain walked)
    (base : Nat) (later : params.length+1+i ≤ base) (scope : (opening.walkedTerm walked).fvarsBelow base)
    (w : Nat) (Q : Nat → Nat → Prop) (levels : ∀ q arity, Q q arity → q < params.length+1)
    (target : Q params.length member.numIndices)
    (pointFree : let d := BlockData.ofRun M (singleBlock b member names normal result) isorts
      w ≠ 0 → PtFreeOnF Q (liftRel d.nP d.k ps [] (d.toLfp.accRel φ ps))) :
    let d := BlockData.ofRun M (singleBlock b member names normal result) isorts
    let Dom := fun i => evalF M φ (opening.walkedTerm (opening.walkedDomains.getD i (.sort .zero)))
    let R := underTeleF Dom (d.nP+d.k) 0 i (liftRel d.nP d.k ps [] (d.toLfp.accRel φ ps))
    AccOnF w Q R (walk.support M φ w base (opening.walkedTerm walked)) (evalF M φ (opening.walkedTerm walked)) ∧
      SizeOnF w R (walk.support M φ w base (opening.walkedTerm walked)) := by
  intro d Dom R
  have parameters : d.nP = params.length := numParams.symm
  have members : d.k = 1 := rfl
  have agree : R.AgreesOff (fun q => params.length ≤ q ∧ q < params.length+1) := by
    rw [← parameters,← members]
    exact underTeleFAgreesOff Dom (d.nP+d.k) _ 0 i _ (liftRelAgreesOff _ _ _ _ _)
  have free : w ≠ 0 → PtFreeOnF Q R := by
    intro nz
    apply underTeleFPtFree Dom (d.nP+d.k) Q ?_ 0 i _ (pointFree nz)
    intro q arity admissible
    rw [parameters,members]
    exact levels q arity admissible
  cases walk with
  | plain absent =>
    have constant := ConstOnF.of_invOnF agree (opening.absentInvariant injective absent M φ)
    exact ⟨constant.accOnF,SizeOnF.const (empty_mem_tg w)⟩
  | erased terminal cursor args domains view absent =>
    have constant := ConstOnF.of_invOnF agree (opening.absentInvariant injective
      (closeArgumentsAbsent args domains terminal view.independentDomains absent) M φ)
    exact ⟨constant.accOnF,SizeOnF.const (empty_mem_tg w)⟩
  | recursive terminal cursor args domains indices view endpoint result marked =>
    exact opening.recursiveAccessible injective view result walkedAt base later scope M φ w Q R agree
      (fun q arity h => by have := levels q arity h; omega) target free
      (opening.endpointsTyped injective numParams closed M normal _ isorts φ ps count candidates bound
        domainAt view (indAppUniform result) base later)

theorem RecursiveOpening.walkedSmall {b member ctor Γ params level names}
    (opening : RecursiveOpening b member ctor Γ params level names)
    (injective : Function.Injective names.constant) (numParams : params.length = b.numParams)
    (closed : (ctor.toConstant.translate names (familyFormals b.numUniverses)).type.hasFvar = false)
    {V : Type _} [ConLeche.SetTheory V] (M : ConLeche.Name → List Nat → V)
    (normal : ConLeche.Expr) (result : ConLeche.Level) (isorts : List (List ConLeche.Level))
    (φ : ConLeche.Name → Nat) (ps : List V) (count : ps.length = b.numParams)
    (candidates : ∀ X, InTupleSpace
      ((BlockData.ofRun M (singleBlock b member names normal result) isorts).w φ) 1
      ((BlockData.ofRun M (singleBlock b member names normal result) isorts).toLfp.idx φ ps) X →
      Nonempty (RecursiveCandidateReading opening M normal result isorts φ ps X))
    {i : Nat} (bound : i < ctor.numFields) :
    let d := BlockData.ofRun M (singleBlock b member names normal result) isorts
    let Dom := fun i => evalF M φ (opening.walkedTerm (opening.walkedDomains.getD i (.sort .zero)))
    ∀ σ τ, underTeleF Dom (d.nP+d.k) 0 i (liftRel d.nP d.k ps [] (d.toLfp.accRel φ ps)) σ τ →
      SmallAt (d.w φ) (Dom i σ) := by
  intro d Dom σ τ relation nz
  obtain ⟨X,prior,sized,length,frame,prefixFit⟩ := underTeleFCandidatePrefix d.toLfp φ ps Dom
    ctor.numFields i (Nat.le_of_lt bound) σ τ relation
  obtain ⟨reading⟩ := candidates X sized
  have small := TeleIn.of_teleEq (reading.telescope injective numParams closed count) (reading.fieldBounds nz)
  have domain := TeleIn.prefixNth small prior (by omega) prefixFit
  rw [teleNth_teleOfDom _ _ 0 ctor.numFields [] prior prior.length (by omega) rfl,
    Nat.zero_add,List.nil_append,length] at domain
  rw [frame]
  exact mem_tg_of_mem_univ domain

/-- The selected support recipes and walked readings satisfy the whole
constructor accessibility telescope. No bound depends on a recursive
earlier field, by the separate separation invariant. -/
theorem RecursiveOpening.walkedAccessible {b member ctor Γ params level names}
    (opening : RecursiveOpening b member ctor Γ params level names)
    (injective : Function.Injective names.constant) (numParams : params.length = b.numParams)
    (closed : (ctor.toConstant.translate names (familyFormals b.numUniverses)).type.hasFvar = false)
    {V : Type _} [ConLeche.SetTheory V] (M : ConLeche.Name → List Nat → V)
    (normal : ConLeche.Expr) (result : ConLeche.Level) (isorts : List (List ConLeche.Level))
    (φ : ConLeche.Name → Nat) (ps : List V) (count : ps.length = b.numParams)
    (candidates : ∀ X, InTupleSpace
      ((BlockData.ofRun M (singleBlock b member names normal result) isorts).w φ) 1
      ((BlockData.ofRun M (singleBlock b member names normal result) isorts).toLfp.idx φ ps) X →
      Nonempty (RecursiveCandidateReading opening M normal result isorts φ ps X))
    (Q : Nat → Nat → Prop) (levels : ∀ q arity, Q q arity → q < params.length+1)
    (target : Q params.length member.numIndices)
    (pointFree : let d := BlockData.ofRun M (singleBlock b member names normal result) isorts
      d.w φ ≠ 0 → PtFreeOnF Q (liftRel d.nP d.k ps [] (d.toLfp.accRel φ ps))) :
    let d := BlockData.ofRun M (singleBlock b member names normal result) isorts
    let Dom := fun i => evalF M φ (opening.walkedTerm (opening.walkedDomains.getD i (.sort .zero)))
    TeleAccF (d.w φ) (opening.selectedBound M φ (d.w φ)) Q Dom (d.nP+d.k) 0 ctor.numFields
      (liftRel d.nP d.k ps [] (d.toLfp.accRel φ ps)) := by
  intro d Dom
  apply teleAccFOfFields
  intro i bound
  have domainAt : opening.fieldDomains[i]? = some (opening.fieldDomains.getD i (.sort .zero)) := by
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem (by rwa [opening.domainLength])]; rfl
  have walkedAt : opening.walkedDomains[i]? = some (opening.walkedDomains.getD i (.sort .zero)) := by
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem (by rwa [opening.walkedLength])]; rfl
  have field := FieldWalk.candidateAccessible opening injective numParams closed M normal result isorts φ ps count
    candidates bound domainAt walkedAt (opening.selectWalk i bound) (opening.argumentBase i) (Nat.le_max_left _ _)
    (ConLeche.Expr.fvarsBelow_iff.mpr (Nat.le_max_right _ _)) (d.w φ) Q levels target pointFree
  simp only [Nat.zero_add]
  rw [RecursiveOpening.selectedBound,dif_pos bound]
  exact ⟨field.1,field.2,opening.walkedSmall injective numParams closed M normal result isorts φ ps count candidates bound⟩

end VLean.Core.Families
