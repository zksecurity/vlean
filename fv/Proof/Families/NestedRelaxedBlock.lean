import Proof.Families.NestedRelaxedFirstPass
import Proof.Families.NestedRelaxedStreamHistory
import Proof.Families.NestedRelaxedFinishHistory
import Proof.TermAdmission.NestedRecursorPins
import Proof.Families.NestedRelaxedInstalledRoles

/-! Assembly of the raw public certificate into the actual declaration check.
Annotation identities are a proof-side interpretation of the prior arity
column; they are not a field of the raw certificate. Admission is unchanged. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option Elab.async false
namespace VLean.FamilySoundness.NestedRelaxedBlock
open ConLeche VLean.Core.Families.Nested VLean.CoreSoundness
open VLean.Core.Admission VLean.TermAdmission VLean.TermAdmission.PublicRename
open VLean.FamilySoundness.NestedRelaxedFirstPass
open VLean.FamilySoundness.NestedRelaxedStreamHistory
open VLean.FamilySoundness.NestedRelaxedFinishHistory
open VLean.FamilySoundness.NestedRelaxedDeclarationGuards
open VLean.FamilySoundness.NestedRelaxedGeneratorBridge
open VLean.FamilySoundness.NestedRelaxedStructuralAgreements
open VLean.FamilySoundness.NestedRelaxedBundleAgreements
open VLean.FamilySoundness.NestedRelaxedLeaves
open VLean.FamilySoundness.NestedPublicShape
open VLean.FamilySoundness.NestedPublicRowsRename
open VLean.FamilySoundness.NestedPublicIota
open VLean.FamilySoundness.NestedPublicInferenceRun
open VLean.FamilySoundness.NestedPublicWalkRun
open VLean.FamilySoundness.NestedGeneratorRename
open VLean.FamilySoundness.NestedFinishRename
open VLean.FamilySoundness.NestedComparedBlock
open VLean.FamilySoundness.NestedWalkedTypedBlock
open VLean.FamilySoundness.NestedTermInference
open VLean.FamilySoundness.NestedLiteralPass VLean.FamilySoundness.NestedLiteralBlock
open VLean.FamilySoundness.NestedPublicBridge
open VLean.FamilySoundness.NestedConstantGuards
open VLean.TermAdmission.NestedPins

attribute [local irreducible] RunCmp RunNF historyNames

section History
variable {V : Type _} [ConLeche.SetTheory V]
  {xs prior : List VLean.Core.Admission.Declaration} {Γ₀ before : VLean.Core.Families.Context}
  {groups : List SourceGroup} {p : PublicBlock} {roles : VLean.Core.Families.Roles}
  {ann : Nat → Option Nat} {src : PublicCheck.Sources before groups}
  {w : PublicCheck.RelaxedWitness} {after : VLean.Core.Families.Context}
  (cert : PublicCheck.RelaxedCertificate roles ann groups before p src w after)
  (full : Admits xs Γ₀) (suffix : prior <:+ xs) (previous : Admits prior before)
  (seen : VLean.Core.Admission.Declaration.nested p ∈ xs) (hg : groups = sourceGroups prior)
  (base : Env) {a : Nat → List Nat → V} (s : HistoryModel V prior before (HN xs base) a base)
  (r : Name → Name) (hr : ∀ i, r (PublicCheck.indexNames.constant i) = (HN xs base).constant i)
  (inj : Function.Injective r) (hanon : r .anonymous = .anonymous)

include cert full suffix previous seen hg hr inj hanon in
theorem firstPass_of_relaxed_history (ready : s.NestedReady) :
    PassCertWalkedTyped (TermInfer RunCmp) RunNF RunCmp s.env
      (shapeAt (HN xs base) p w.sort) w.sort (w.params.map (renameExpr r id))
      (w.holes.map (renameExpr r id)) (renameClassRead r w.read)
      (w.classes.map (renameTargetMajor r id)) (renameClassGen r id w.gen) := by
  have renameShape := shape_renamed hr p w.sort
  have A0 := agreement_before (src := src) full suffix previous base s ready r hr
    (PublicCheck.formals p.original.numUniverses)
  have A1 := agreement_former cert full suffix previous seen base s ready r hr w.sort
    (blockIsRec (shapeAt (HN xs base) p w.sort)) (PublicCheck.formals p.original.numUniverses)
  have A2 := agreement_ctor cert full suffix previous seen base s ready r hr w.sort
    (PublicCheck.formals p.original.numUniverses)
  have keepF := keeps_former cert full seen base s w.sort (blockIsRec (shapeAt (HN xs base) p w.sort))
  have keepC := keeps_ctor cert full seen base s w.sort
  have vac := block_vacant cert full seen base s
  have root := root_of_historyNames full seen (base.consts.map (·.name))
  have pass : PassCertWalkedTyped (TermInfer RunCmp) RunNF RunCmp s.env
      (shapeAt (HN xs base) p w.sort) w.sort (w.params.map (renameExpr r id))
      (w.holes.map (renameExpr r id)) (renameClassRead r w.read)
      (w.classes.map (renameTargetMajor r id)) (renameClassGen r id w.gen) := by
    rw [← renameShape]
    apply @relaxed_firstPass before groups p roles ann src w after cert (HN xs base)
      (hn_inj full base) V inferInstance prior a base s r hr inj hanon vac root
      s.env s.env s.env
    · exact A0
    · exact s.model
    · exact s.agreements.environment
    · exact fun _ _ h => h
    · rw [renameShape]
      exact A1
    · exact s.model
    · exact s.agreements.environment
    · rw [renameShape]
      exact fun _ _ h => keepF _ _ h
    · rw [renameShape]
      exact A2
    · exact s.model
    · exact s.agreements.environment
    · rw [renameShape]
      exact fun _ _ h => keepC _ _ h
    · exact natAvoid_ctorView (p := p) (src := src) full suffix hg base r hr
    · rw [renameShape]
      exact aliasLookups_ctorView cert full previous seen hg base s ready r hr
    · rw [renameShape]
      exact familyLookups_stage previous src hg base s ready r hr keepF
    · exact VLean.FamilySoundness.NestedSourcesBridge.sources_constructorsResolve src
    · exact quotAvoid_prefix full suffix src hg base r hr
  exact pass

include cert full suffix previous seen hg hr inj hanon in
theorem blockCertCompared_of_relaxed (ready : s.NestedReady)
    (annotations : AnnotationRoles ann r
      (s.env.pushDelta (blockConstants (shapeAt (HN xs base) p w.sort))
        (w.tables.map (renameTable r))).find?) :
    BlockCertCompared (TermInfer RunCmp) RunNF RunCmp RunCmp RunCmp s.env
      (records p (HN xs base)) p.original.numParams (shapeAt (HN xs base) p w.sort) w.sort
      (w.params.map (renameExpr r id)) (w.holes.map (renameExpr r id)) (renameClassRead r w.read)
      (w.data.map (List.map (renameExpr r id))) (w.classes.map (renameTargetMajor r id))
      (renameClassGen r id w.gen) (w.gtys.map (renameExpr r id))
      (w.gens.map (List.map (renameExpr r id))) (w.tables.map (renameTable r)) := by
  have root := root_of_historyNames full seen (base.consts.map (·.name))
  have pass := @firstPass_of_relaxed_history V inferInstance xs prior Γ₀ before groups p roles ann
    src w after cert full suffix previous seen hg base a s r hr inj hanon ready
  have proj := projections_of_relaxed cert full suffix previous seen base s r hr ready
  refine ⟨?_, ?_, pass, ?_, ?_, ?_, proj.1, proj.2, ?_, ?_, ?_⟩
  · exact relaxed_shape_nodup cert (HN xs base) (hn_inj full base)
  · exact relaxed_shape_bools (p := p) (w := w) (HN xs base) root
  · exact indices_of_relaxed cert full suffix previous seen base s r hr ready
  · exact genCertCompared_of_relaxed cert full suffix previous seen base s r hr inj hanon ready
      (generator_family_ctor cert full previous seen hg base s ready r hr)
      (constructorsResolve_mk src) (quotAvoid_mk full suffix src hg base r hr)
  · exact streamCertConverted_of_relaxed cert full suffix previous seen base s r hr inj hanon ready
  · exact relaxed_indParamsOk cert (HN xs base)
  · exact nested_basisNamesOk full seen _
  · have iod := @iota_of_relaxed V inferInstance xs prior before groups p roles ann src w after
      cert previous base a s r hr hg ready inj annotations
    exact iod

include cert full suffix previous seen hg hr inj hanon in
theorem checkDecl_of_relaxed (ready : s.NestedReady)
    (annotations : AnnotationRoles ann r
      (s.env.pushDelta (blockConstants (shapeAt (HN xs base) p w.sort))
        (w.tables.map (renameTable r))).find?) :
    ConLeche.checkDecl (m := ConLeche.CheckM) .verified (ConLeche.pureOps .verified) [] s.env
      (.indDecl (records p (HN xs base)) p.original.numParams) =
        Except.ok (s.env.pushDelta (blockConstants (shapeAt (HN xs base) p w.sort))
          (w.tables.map (renameTable r))) := by
  have block := @blockCertCompared_of_relaxed V inferInstance xs prior Γ₀ before groups p roles ann
    src w after cert full suffix previous seen hg base a s r hr inj hanon ready annotations
  have read := readBlock_relaxed cert (HN xs base) (hn_inj full base)
  have nameInj : Function.Injective (HN xs base).constant := fun {_ _} h => hn_inj full base _ _ h
  have parsed := cert.parsed (HN xs base) (sh := shapeAt (HN xs base) p w.sort) nameInj read
  have pins := targetRecPins_historyNames full seen cert.toPublication read parsed cert.publicMajors
  exact checkDecl_of_compared_prefixWF (Ty := TermInfer RunCmp) (NF := RunNF)
    (keyCmp := RunCmp) (typeCmp := RunCmp) (streamCmp := RunCmp)
    (fun _ _ _ _ h => h.run runCmp_sound false) runNF_run runCmp_sound runCmp_sound runCmp_sound
    block read (by simpa only [shapeAt_withSort] using pins) s.model.wf

end History

/-- The actual declaration check with both public-context parameters fixed by
its preceding history. Annotation identities are derived, not assumed. -/
theorem checkDecl_of_canonical_relaxed
    {V : Type _} [ConLeche.SetTheory V]
    {xs prior : List VLean.Core.Admission.Declaration} {Γ₀ before : VLean.Core.Families.Context}
    {p : PublicBlock} {roles : VLean.Core.Families.Roles}
    {src : PublicCheck.Sources before (sourceGroups prior)}
    {w : PublicCheck.RelaxedWitness} {after : VLean.Core.Families.Context}
    (cert : PublicCheck.RelaxedCertificate roles (Reserved.annotations (canonical prior))
      (sourceGroups prior) before p src w after)
    (full : Admits xs Γ₀) (suffix : prior <:+ xs) (previous : Admits prior before)
    (seen : VLean.Core.Admission.Declaration.nested p ∈ xs)
    (base : Env) {a : Nat → List Nat → V} (s : HistoryModel V prior before (HN xs base) a base)
    (r : Name → Name) (hr : ∀ i, r (PublicCheck.indexNames.constant i) = (HN xs base).constant i)
    (inj : Function.Injective r) (hanon : r .anonymous = .anonymous) (ready : s.NestedReady) :
    ConLeche.checkDecl (m := ConLeche.CheckM) .verified (ConLeche.pureOps .verified) [] s.env
      (.indDecl (records p (HN xs base)) p.original.numParams) =
        Except.ok (s.env.pushDelta (blockConstants (shapeAt (HN xs base) p w.sort))
          (w.tables.map (renameTable r))) := by
  have identities := VLean.FamilySoundness.NestedRelaxedInstalledRoles.annotationRoles_installed_tables
    cert full suffix previous seen base s ready r hr
  exact checkDecl_of_relaxed cert full suffix previous seen rfl base s r hr inj hanon ready identities

end VLean.FamilySoundness.NestedRelaxedBlock
