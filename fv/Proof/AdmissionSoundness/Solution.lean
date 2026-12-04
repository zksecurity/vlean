import Proof.AdmissionSoundness.LocalityReplay
import Proof.AdmissionSoundness.AssembledTable
import Proof.AdmissionSoundness.FamilyNames
import Proof.AdmissionSoundness.CarrierFields
import Proof.AdmissionSoundness.FieldAnnotations
import Proof.AdmissionSoundness.FamilyTelescope
import Proof.AdmissionSoundness.ProjectionGuard
import Proof.AdmissionSoundness.FamilyTable
import Proof.AdmissionSoundness.FieldParameters
import Proof.AdmissionSoundness.LocalLayout
import Proof.AdmissionSoundness.SealedCarrier
import Proof.AdmissionSoundness.FamilyLayout
import Proof.AdmissionSoundness.RecursorType
import Proof.AdmissionSoundness.QuotientWitness
import Proof.AdmissionSoundness.GeneratedRule
import Proof.AdmissionSoundness.StructureInstall
import Proof.AdmissionSoundness.FamilyRecord
import Proof.AdmissionSoundness.PlainCrest
import Proof.AdmissionSoundness.ConstructorStage
import Proof.AdmissionSoundness.NonrecursiveCarrier
import Proof.AdmissionSoundness.FieldOccurrence
import Proof.AdmissionSoundness.FamilyFormer
import Proof.AdmissionSoundness.ErasedFields
import Proof.AdmissionSoundness.FieldComparison
import Proof.AdmissionSoundness.ReadFamily
import Proof.AdmissionSoundness.ConversionWitness
import Proof.AdmissionSoundness.ProjectionTable
import Proof.AdmissionSoundness.NameTables
import Proof.AdmissionSoundness.FamilyRules

set_option autoImplicit false

namespace VLean.AdmissionSoundness
open VLean.AdmissionRules VLean.CoreSoundness

theorem pointSoundness (V : Type _) [ConLeche.SetTheory V] (s : Store) (j : Inputs s)
    (reserved : ConLeche.Name → Option Value) (buses : StoreBuses) (slots : List Cell)
    (valid : s.Valid j reserved buses) (trace : PointTrace s j slots)
    (_unpinned : ∀ i ∈ slots, VLean.AdmissionSoundness.unpinned s i)
    (_noImports : NoJudgmentImports s j) (bridge : CoreMessages s j slots)
    (a : Value → List Nat → V) (axiomsOk : RealizesAxioms V s slots a) :
    ∃ (env : ConLeche.Env) (names : Names),
      env = target s slots ∧ names = slotNames ∧
      (∃ m : ConLeche.Model.EnvModel V env, Interprets V s slots a m.M ∧
        PublishedTypesInhabited V s j m.M) ∧
      Recursive.Agreements (source s slots) Core.RecursorRows.emptyDeclarations names env ∧ PrefixSyntax s slots := by
  have syn := prefixReferences valid trace bridge
  obtain ⟨m,interp⟩ := pointModel valid trace bridge syn axiomsOk
  refine ⟨target s slots,slotNames,rfl,rfl,⟨m,interp,?_⟩,pointAgreements s slots slotNames rfl,syn⟩
  intro i u t r fact vals len
  obtain ⟨hi,rfl,rfl,rfl⟩ := (trace.types _ _ _ _).mp fact
  exact publishedMember m hi vals len

theorem pointLocalSoundness (V : Type _) [ConLeche.SetTheory V] (s : Store) (j : Inputs s)
    (reserved : ConLeche.Name → Option Value) (buses : StoreBuses) (slots : List Cell)
    (valid : s.Valid j reserved buses) (trace : PointTrace s j slots)
    (_unpinned : ∀ i ∈ slots, VLean.AdmissionSoundness.unpinned s i)
    (_noImports : NoJudgmentImports s j)
    (bridge : CoreMessages s j slots)
    (root : Cell) (admitted : root ∈ slots) (a : Value → List Nat → V)
    (axiomsOk : LocalRealizers V s (dependencySlice s slots root) root a) :
    let ks := dependencySlice s slots root
    root ∈ ks ∧ Recursive.Agreements (source s ks) Core.RecursorRows.emptyDeclarations slotNames (target s ks) ∧
    ∃ m : ConLeche.Model.EnvModel V (target s ks), Interprets V s ks a m.M ∧
      ∀ vals : List Nat, vals.length = (s.slot root).u.val →
        ConLeche.SetTheory.Mem (m.M (slotNames.constant root.val) vals)
          (ConLeche.Sem.eval m.M (ConLeche.Level.assign (formals s root) vals)
            ConLeche.σ₀ ConLeche.ρ₀ (template s root (s.slot root).ty)) := by
  obtain ⟨hi,m,interp⟩ := localModel valid trace (PointLocality.messages valid trace bridge) admitted axiomsOk
  exact ⟨hi,pointAgreements _ _ slotNames rfl,m,interp,publishedMember m hi⟩

theorem pointWitness (V : Type _) [ConLeche.SetTheory V] :
    ∃ (s : Store) (j : Inputs s) (reserved : ConLeche.Name → Option Value) (buses : StoreBuses)
      (slots : List Cell) (a : Value → List Nat → V),
      s.Valid j reserved buses ∧ PointTrace s j slots ∧
      (∀ i ∈ slots, VLean.AdmissionSoundness.unpinned s i) ∧ NoJudgmentImports s j ∧
      CoreMessages s j slots ∧ PrefixSyntax s slots ∧ RealizesAxioms V s slots a ∧
      LocalCoreMessages s j slots ∧
      (∀ root ∈ slots, LocalRealizers V s (dependencySlice s slots root) root a) ∧
      (∃ root ∈ slots, ∃ outside ∈ slots, (s.slot outside).kind = 0 ∧
        (s.slot outside).address ∉ slotSet s root ∧ (∃ x, x ∈ slotSet s root) ∧
        ∃ other : Value → List Nat → V,
          LocalRealizers V s (dependencySlice s slots root) root other ∧
          ¬RealizesAxioms V s slots other) ∧ ConversionExample s j slots := by
  refine ⟨Conversion.store,Conversion.inputs,(fun _ => none),Conversion.buses,Conversion.slots,
    Conversion.valuation V,Conversion.valid,Conversion.trace,
    Conversion.unpinned,Conversion.noImports,Conversion.messages,
    prefixReferences Conversion.valid Conversion.trace Conversion.messages,Conversion.realizes V,
    PointLocality.messages Conversion.valid Conversion.trace Conversion.messages,Conversion.everyRoot V,?_,Conversion.conversions⟩
  refine ⟨2,by decide,3,by decide,rfl,?_,⟨(Conversion.slot 1).address,?_⟩,
    (fun _ _ => ConLeche.SetTheory.empty),(Conversion.separate V).1,(Conversion.separate V).2⟩
  · decide
  · decide

open QuotientPackage in
theorem quotientTemplates (names : Names) (eq quot mk : Nat)
    (e : names.constant eq = ConLeche.eqName) (q : names.constant quot = ConLeche.quotName)
    (m : names.constant mk = ConLeche.quotMkName) (k : Part) :
    term (declarationNames names (pin k).toConstantVal.levelParams) id (QuotientPackage.template eq quot mk k) =
      (pin k).toConstantVal.type := by
  exact translateTemplate names eq quot mk e q m k

open QuotientPackage in
theorem quotientSoundness (V : Type _) [ConLeche.SetTheory V] (before : ModelledPrefix V)
    (s : Store) (j : Inputs s) (eq : Cell) (slot : Part → Cell) (order : List Part)
    (reserved : ConLeche.Name → Option Value) (buses : StoreBuses)
    (trace : CheckedPackage s j eq slot before.names before.env order reserved buses) :
    ∃ after : ModelledPrefix V, after.env = prefixEnv before.env order ∧
      after.source = extendSource before.source s slot ∧
      after.declarations = extendTables before.declarations s slot ∧ after.names = before.names ∧
      ConLeche.Sem.AgreeOn before.env before.model.M after.model.M ∧
      after.model.lfpBlocks = before.model.lfpBlocks ∧
      (∃ ci, after.env.find? (after.names.constant eq.val) = some ci ∧ ci.toConstantVal.levelParams.Nodup ∧
        ci.toConstantVal.levelParams.length = 1 ∧ ci.toConstantVal.type =
          term (declarationNames after.names ci.toConstantVal.levelParams) id (s.term (s.slot eq).ty)) ∧
      ∀ k, after.env.find? (after.names.constant (slot k).val) = some (pin k) ∧
        (s.slot (slot k)).u.val = (pin k).toConstantVal.levelParams.length ∧
        decoded s after.names (slot k) k = (pin k).toConstantVal.type ∧
        ∀ c u t r, (observed s j).constType c u t r → (s.slot (Fin.ofNat _ c)).kind = kind k →
          c = (slot k).val ∧ u = (s.slot (slot k)).u.val ∧ t = s.term (s.slot (slot k)).ty ∧
          r = (s.slot (slot k)).rank.val := by
  exact installPrefix V before s j eq slot order reserved buses trace

open QuotientPackage in
theorem quotientWitness (V : Type _) [ConLeche.SetTheory V] :
    ∃ (before : ModelledPrefix V) (s : Store) (j : Inputs s) (eq : Cell) (slot : Part → Cell)
      (reserved : ConLeche.Name → Option Value) (buses : StoreBuses),
      before.env.find? ConLeche.eqName = some ConLeche.eqI ∧
      before.source.constType eq.val 1 (s.term (s.slot eq).ty) (s.slot eq).rank.val ∧
      CheckedPackage s j eq slot before.names before.env [.former,.ctor,.lift,.ind] reserved buses := by
  exact QuotientPackage.Example.rankedExample V

end VLean.AdmissionSoundness
