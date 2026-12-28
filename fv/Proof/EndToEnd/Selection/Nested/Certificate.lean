import Proof.EndToEnd.Selection.Nested.Emission
import Proof.EndToEnd.Selection.Nested.OwnRow
import Proof.EndToEnd.Selection.Nested.Iota
import Proof.EndToEnd.Selection.Nested.Stored

/-! Replay a nested public certificate over a selection. The new source table
contains the rows of the old one whose slots are typed in the selection.
The certificate uses the same witness, with the roles and iota annotations
of the selected history. -/
set_option autoImplicit false
namespace VLean.EndToEnd.Selection.Nested
open Swirl Core Core.Families Core.Admission TermAdmission
open Core.Families.Nested (PublicBlock)
open Core.Families.Nested.PublicCheck (RelaxedCertificate RelaxedWitness formerBundle)
open K.History (Admitted Assignment)

variable {key : OracleCircuit} {params : Array F} {log : J0.Log} {ids : Assignment}
  {ds prior kept : List Declaration} {Γ Δ Ξ after : Context} {p : PublicBlock}
  {src : Core.Families.Nested.PublicCheck.Sources Γ (sourceGroups prior)} {w : RelaxedWitness}

theorem transfer_certificate (env : SelectionSetup key params log ids)
    (old : Admitted ids log prior Γ) (full : Admitted ids log ds Ξ)
    (selected : Selection ds kept Δ) (inc : List.IsSuffix prior ds)
    (free : ∀ c ∈ p.constants, c.name ∉ Reserved.protectedNames)
    (cert : RelaxedCertificate (Reserved.roles (canonical prior)) (Reserved.annotations (canonical prior))
      (sourceGroups prior) Γ p src w after)
    (fresh : ∀ c ∈ p.constants, Fresh Δ c.index)
    (terms : BlockTerms (HasType Δ) p) (block : BlockFits (AvailableName Δ p) p) :
    ∃ dst : Core.Families.Nested.PublicCheck.Sources Δ (sourceGroups kept),
      RelaxedCertificate (Reserved.roles (canonical kept)) (Reserved.annotations (canonical kept))
        (sourceGroups kept) Δ p dst w (p.published Δ (Reserved.roles (canonical kept))) := by
  obtain ⟨dst,filter⟩ := transfer_sources old.reaches full.reaches selected inc src
  have small := selected.projection.admitted full env.rules.retain selected.admitted
  have shared := FamilyTransfer.shared old.reaches full.reaches (fun _ mem => inc.subset mem)
    selected.projection selected.admitted
  have vac : ∀ c ∈ p.constants, Fresh Γ c.index := fun c hc => (cert.fresh.2 c hc).2
  have stage : StageMoves (AvailableName Δ p) Γ Δ := by
    apply before_move shared
    intro i hi typed
    rcases name_slot.mp hi with keep | ⟨c,hc,rfl⟩
    · exact keep
    obtain ⟨u,t,q,ty⟩ := typed
    exact (vac c hc u t q ty).elim
  have move : Moves (AvailableName Δ p) src dst p :=
    ⟨free,literal_move old small shared,stage,source_view old.reaches selected.admitted shared
      vac filter (safe_type selected.admitted) (safe_value selected.admitted),
      source_group old.reaches selected.admitted shared vac filter,block⟩
  have aux := transfer_auxRules old.reaches full.reaches selected inc cert terms
  obtain ⟨types,rules⟩ := move.outputs cert
  refine ⟨dst, {
    originals := cert.originals
    nested := cert.nested
    fresh := transfer_fresh selected cert fresh
    names := cert.names
    originalNames := cert.originalNames
    auxNames := cert.auxNames
    bounds := cert.bounds
    formerTelescopes := cert.formerTelescopes
    recursiveFlag := cert.recursiveFlag
    ctorHeads := cert.ctorHeads
    originalMajors := cert.originalMajors
    auxRules := aux
    ruleKeys := cert.ruleKeys
    formersTyped := move.formersTyped cert
    formersSort := cert.formersSort
    parameters := cert.parameters
    opened := cert.opened
    indices := move.indices cert
    ctors := move.ctorsTyped cert
    classRead := move.classRead cert
    classScopes := cert.classScopes
    classCount := cert.classCount
    classes := move.classes cert
    memberClasses := cert.memberClasses
    rootSites := move.rootSites cert
    root := move.root cert
    seeds := move.seeds cert
    generated := move.generated cert
    nestedClass := cert.nestedClass
    largeAllowed := cert.largeAllowed
    agree := cert.agree
    slots := cert.slots
    kinds := cert.kinds
    minors := cert.minors
    records := cert.records
    generatedLengths := cert.generatedLengths
    streamTyped := move.streamTyped cert
    generatedTypes := move.generatedTypes cert types
    generatedRules := move.generatedRules cert types rules
    recursorK := cert.recursorK
    ruleShapes := cert.ruleShapes
    majorsFire := cert.majorsFire
    ruleBinders := cert.ruleBinders
    streamTypes := move.streamTypes cert types
    streamRules := move.streamRules cert types rules
    tables := cert.tables
    projections := ?_
    iota := iota_move env old small cert move.view terms aux
    publication := rfl
  }⟩
  let b := formerBundle (Reserved.roles (canonical prior)) src p
  apply projections_move (Γ := b.stage) (ps := b.formals) (vc := b.view) move.lit
    (move.view.ctors block) cert.tables (fun _ hm => (block.members hm).2.1) _ cert.projections
  exact fun m hm c hc => ⟨((block.members hm).2.2.2 c hc).1,(cert.ctors m hm c hc).typed⟩

end VLean.EndToEnd.Selection.Nested

#print axioms VLean.EndToEnd.Selection.Nested.transfer_certificate
