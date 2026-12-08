import Proof.Families.NestedPublicInferenceRun
import Proof.Families.NestedPublicApartnessBridge
import Proof.Families.NestedPublicResolution

set_option autoImplicit false
namespace VLean.FamilySoundness.NestedRelaxedLeaves
open ConLeche VLean.Core.Families.Nested VLean.CoreSoundness VLean.TermAdmission.PublicRename
open VLean.FamilySoundness.NestedPublicInferenceRun VLean.FamilySoundness.NestedPublicInferenceBridge
open VLean.FamilySoundness.NestedPublicNormalizationBridge VLean.FamilySoundness.NestedStageRigid
open VLean.FamilySoundness.NestedLiteralRename VLean.FamilySoundness.NestedWrapperCompare
open VLean.FamilySoundness.NestedInertBridge VLean.FamilySoundness.NestedSourcesBridge
open VLean.FamilySoundness.NestedTermInference VLean.FamilySoundness.NestedViewInference
open VLean.FamilySoundness.NestedPublicApartnessBridge VLean.FamilySoundness.NestedPublicResolution
open VLean.Families.NestedLiteralWalk VLean.Families.NestedLiteralWhnf

/-- Environment agreements for one fixed bundle. These are discharged from the
prefix model and staged publications, independently of the certificate leaves. -/
structure LeafAgreement (source : VLean.Core.Environment) (stage : VLean.Core.Families.Context)
    (ps : List ConLeche.Name) (view : ConLeche.Env) (r : ConLeche.Name → ConLeche.Name)
    (n : Names) (target : ConLeche.Env) : Prop where
  names : ∀ i, r (PublicCheck.indexNames.constant i) = n.constant i
  types : InstRenamedLookups r view target
  definitions : SpecializedDefs r view target
  notZero : ∀ c cv value hint, view.find? c = some (.defnInfo cv value hint) → r c ≠ natZeroName
  formers : StageFormers stage target (declarationNames n ps)
  axioms : StageAxioms stage target (declarationNames n ps)

variable {source : VLean.Core.Environment} {stage : VLean.Core.Families.Context}
  {ps : List ConLeche.Name} {view target : ConLeche.Env} {r : ConLeche.Name → ConLeche.Name} {n : Names}

theorem LeafAgreement.rigid (A : LeafAgreement source stage ps view r n target)
    {e : ConLeche.Expr} (h : PublicCheck.EncodedRigid stage ps e) (d : Nat) :
    TRigid target d (renameExpr r id e) := encodedRigid_tRigid r A.names A.formers h d

theorem LeafAgreement.inert (A : LeafAgreement source stage ps view r n target) :
    InertCallback stage ps r target := by
  intro raw h
  rw [PublicCheck.encode, rename_term_decl r n A.names]
  cases h with
  | sort u => exact .inl (.sort _)
  | pi a b => exact .inl (.forallE _ _)
  | lam a b => exact .inl (.lam _ _)
  | fvar e i ty args spine => exact .inr (spine_fvar (declarationNames n ps) spine)
  | family e i arity provider us args template spine typed ind =>
    obtain ⟨⟨cv, caps, hit⟩, safe, _⟩ := A.formers i arity template provider typed ind
    exact .inl (.spine (spine_const (declarationNames n ps) spine hit trivial safe))
  | constant e i arity provider us args template spine typed stuck noEliminator noNatOp =>
    obtain ⟨⟨cv, hit⟩, safe⟩ := A.axioms i stuck
    exact .inl (.spine (spine_const (declarationNames n ps) spine hit trivial safe))

theorem LeafAgreement.compare (A : LeafAgreement source stage ps view r n target)
    {d : Nat} {a b : ConLeche.Expr} (h : PublicCheck.CompareAt stage ps view d a b) :
    RunCmp target d (renameExpr r id a) (renameExpr r id b) :=
  publicCmp_renamed A.types A.definitions A.notZero (fun _ h d => A.rigid h d) d a b h

section Model
variable {V : Type _} [ConLeche.SetTheory V] {oldEnv : ConLeche.Env}
  (model : ConLeche.Model.EnvModel V oldEnv) (agree : EnvironmentAgreement source n oldEnv)
  (keep : ∀ c ci, oldEnv.find? c = some ci → target.find? c = some ci)

include model agree keep

theorem LeafAgreement.termInfer (A : LeafAgreement source stage ps view r n target)
    {d : Nat} {e ty : ConLeche.Expr} (h : PublicCheck.InferAt source stage ps view d e ty) :
    TermInfer RunCmp target d (renameExpr r id e) (renameExpr r id ty) := by
  exact viewInfer_translate model agree keep A.names A.types
    (publicCmp_renamed A.types A.definitions A.notZero (fun _ h d => A.rigid h d))
    (publicNF_renamed A.inert) (inferAt_viewInfer h)

theorem LeafAgreement.apart (A : LeafAgreement source stage ps view r n target)
    (inj : Function.Injective r) : ApartRenaming source stage ps view r n target RunCmp :=
  ⟨A.names, inj, A.formers, A.types, fun _ _ _ h => A.termInfer model agree keep h⟩

theorem LeafAgreement.resolves (A : LeafAgreement source stage ps view r n target)
    {e : ConLeche.Expr} (h : PublicCheck.ResolvesAt source view e) :
    (renameExpr r id e).constsResolve target = true := resolvesAt_renamed model agree keep A.types h

end Model
end VLean.FamilySoundness.NestedRelaxedLeaves
