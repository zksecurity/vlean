import Proof.Families.NestedRelaxedStreamBridge
import Proof.Families.NestedRelaxedGeneratorBridge

set_option autoImplicit false
namespace VLean.FamilySoundness.NestedRelaxedStreamHistory
open ConLeche VLean.Core.Families.Nested VLean.CoreSoundness
open VLean.Core.Admission VLean.TermAdmission VLean.TermAdmission.PublicRename
open VLean.FamilySoundness.NestedRelaxedStreamBridge
open VLean.FamilySoundness.NestedRelaxedBundleAgreements
open VLean.FamilySoundness.NestedRelaxedLeaves
open VLean.FamilySoundness.NestedRelaxedGeneratorBridge
open VLean.FamilySoundness.NestedRelaxedStagedTypes
open VLean.FamilySoundness.NestedStagedTypes
open VLean.FamilySoundness.NestedPublicShape
open VLean.FamilySoundness.NestedPublicRowsRename
open VLean.FamilySoundness.NestedGeneratorRename
open VLean.FamilySoundness.NestedConvertedBlock
open VLean.FamilySoundness.NestedConvertedGenRec
open VLean.FamilySoundness.NestedPublicInferenceRun
open VLean.FamilySoundness.NestedTermInference
open VLean.FamilySoundness.NestedLiteralBlock

theorem convOut_constants (p : BlockShape) (cls : Nat → TargetMajor)
    (types : List ConLeche.Expr) (cs : List Nat) (rules : List (List ConLeche.Expr))
    (ht : p.recs.length = types.length) (hc : p.recs.length = cs.length)
    (hr : p.recs.length = rules.length) :
    (convOut p cls types cs rules).map (·.1) = PublicCheck.generatedConsts p.recs types := by
  have hl : (convGs p types).length = p.recs.length := by
    simp [convGs, ← ht]
  have hz : ((convGs p types).zip cs).length ≤ rules.length := by
    simp [hl, ← hc, ← hr]
  calc
    (convOut p cls types cs rules).map (·.1) =
        ((((convGs p types).zip cs).zip rules).map Prod.fst).map Prod.fst := by
      simp only [convOut, List.map_map, Function.comp_def]
    _ = PublicCheck.generatedConsts p.recs types := by
      rw [List.map_fst_zip hz, List.map_fst_zip (by omega)]
      rfl

section History
variable {V : Type _} [ConLeche.SetTheory V]
  {xs prior : List VLean.Core.Admission.Declaration} {Γ₀ before : VLean.Core.Families.Context}
  {groups : List SourceGroup} {p : PublicBlock} {roles : VLean.Core.Families.Roles}
  {ann : Nat → Option Nat} {src : PublicCheck.Sources before groups}
  {w : PublicCheck.RelaxedWitness} {after : VLean.Core.Families.Context}
  (cert : PublicCheck.RelaxedCertificate roles ann groups before p src w after)
  (full : Admits xs Γ₀) (suffix : prior <:+ xs) (previous : Admits prior before)
  (seen : VLean.Core.Admission.Declaration.nested p ∈ xs) (base : Env) {a : Nat → List Nat → V}
  (s : HistoryModel V prior before (HN xs base) a base)
  (r : Name → Name) (hr : ∀ i, r (PublicCheck.indexNames.constant i) = (HN xs base).constant i)
  (inj : Function.Injective r) (hanon : r .anonymous = .anonymous)

include cert full suffix previous seen hr inj hanon in
theorem streamCertConverted_of_relaxed (ready : s.NestedReady) :
    StreamCertConverted (TermInfer RunCmp) RunCmp s.env (shapeAt (HN xs base) p w.sort) w.sort
      (renameClassRead r w.read) (w.classes.map (renameTargetMajor r id))
      (w.gtys.map (renameExpr r id)) (w.gens.map (List.map (renameExpr r id))) := by
  let sh := shapeAt (HN xs base) p w.sort
  let output := convOut (sh.withSort w.sort)
    (fun c => (w.classes.map (renameTargetMajor r id)).getD c default)
    (w.gtys.map (renameExpr r id)) w.read.recCls (w.gens.map (List.map (renameExpr r id)))
  have hL : output.map (·.1) = PublicCheck.generatedConsts sh.recs (w.gtys.map (renameExpr r id)) :=
    convOut_constants _ _ _ _ _ (gtysLen_field cert base r hr)
      (records_field cert base r hr) (gensLen_field cert base r hr)
  have pushed : Pushed (consBlockRecsT (sh.withSort w.sort) 0 output (ctorEnv s.env sh w.sort))
      (ctorEnv s.env sh w.sort) (PublicCheck.generatedConsts sh.recs (w.gtys.map (renameExpr r id))) := by
    rw [← hL]
    exact VLean.FamilySoundness.NestedRelaxedStagedTypes.pushed_recsT _ output 0 _
  have keep := keeps_of_pushed cert full seen base s
    (pushed.trans (ctor_pushed (HN xs base) s (w := w.toWitness) w.sort)) (by
      intro cv hcv
      rcases List.mem_append.mp hcv with h | h
      · obtain ⟨c, hc, eq⟩ := generated_names (HN xs base) w.sort _ cv h
        exact ⟨c, Rc_mem hc, eq⟩
      · exact fccv_names base cv h)
  have A := agreement_generated_rules cert full suffix previous seen base s ready r hr w.sort output hL
  have types : VLean.FamilySoundness.NestedRelaxedConstantGuards.BundleCallback before.1
      (PublicCheck.streamBundle roles src p w) RunCmp
      (consBlockRecsT (sh.withSort w.sort) 0 output (ctorEnv s.env sh w.sort)) r :=
    fun _ _ _ h => A.termInfer s.model s.agreements.environment keep h
  exact relaxed_stream_cert cert types (fun _ _ _ h => A.compare h)
    (fun k => mkFEnv_find? _ k) inj hanon (shape_renamed hr p w.sort).symm rfl

end History
end VLean.FamilySoundness.NestedRelaxedStreamHistory
