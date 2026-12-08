import Proof.Families.NestedPublicGeneratorRename
import Proof.Families.NestedPublicWalkBridge
import Proof.Families.NestedLiteralMajors
import Spec.Rules.Families.NestedPublicCertificate

/-!
# The public class certificates, transported to the actual environment

The raw public certificate resolves each class key against a finite source view (`MajorLiteral`)
and types an outside class's parameters against the source typing view (`PinsLiteral`). Along a
globally injective constant map from the source names to the history's names, these become the
proof-side literal certificates of the actual stored environment, whose typing environment is a
separate target environment related to the source view by `InstRenamedLookups`. Only forward lookup
relations (`FamilyLookups`, `ConstructorsResolve`, `QuotAvoid`) are used; no equality of
environments or of their parameter-count functions is assumed.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
namespace VLean.FamilySoundness.NestedPublicClassesRename
open ConLeche VLean.TermAdmission.PublicRename
  VLean.FamilySoundness.NestedGeneratorRename VLean.FamilySoundness.NestedLiteralRename
  VLean.FamilySoundness.NestedWalkNames VLean.FamilySoundness.NestedWalkContexts
  VLean.FamilySoundness.NestedLiteralWalkRename VLean.FamilySoundness.NestedPublicRows
  VLean.FamilySoundness.NestedPublicRowsRename VLean.FamilySoundness.NestedPublicGeneratorRename

section Classes
variable (c : Name → Name) (inj : Function.Injective c) {fe fe' : FEnv}
  (hF : FamilyLookups c fe.find? fe'.find?) (hR : ConstructorsResolve fe.find?)
  (hQ : QuotAvoid c fe.find?)
include inj hF hR hQ

/-- **A raw class resolution is an actual one** at the renamed shape, parameters and key. -/
theorem majorLiteral_rename {p : BlockShape} {params : List ConLeche.Expr} {key : ClassKey}
    {M : TargetMajor}
    (h : VLean.Core.Families.Nested.PublicCheck.MajorLiteral fe p params key M) :
    VLean.FamilySoundness.NestedLiteralMajors.MajorLiteral fe' (renameBlockShape c p)
      (params.map (renameExpr c id)) (renameClassKey c id key) (renameTargetMajor c id M) := by
  cases h with
  | member I us args t m member atMember levels parameters =>
    have hmem : (renameBlockShape c p).memberNames.findIdx? (· == c I) = some t := by
      rw [renameBlockShape_memberNames, findIdx_map_injective c inj]; exact member
    have hat : (renameBlockShape c p).members[t]? = some (renameMemberShape c m) := by
      simp [renameBlockShape, atMember]
    have hlev : us.map (renameLevel id) = (renameBlockShape c p).lps.map .param := by
      rw [renameBlockShape_lps, renameLevels_id, levels]
    have hpar : (args.map (renameExpr c id)).take (renameBlockShape c p).nP =
        (params.map (renameExpr c id)).take (renameBlockShape c p).nP := by
      rw [renameBlockShape_nP, ← List.map_take, ← List.map_take, parameters]
    have := VLean.FamilySoundness.NestedLiteralMajors.MajorLiteral.member (fe := fe')
      (p := renameBlockShape c p) (params := params.map (renameExpr c id)) (c I)
      (us.map (renameLevel id)) (args.map (renameExpr c id)) t (renameMemberShape c m) hmem hat hlev hpar
    simpa [renameClassKey, renameTargetMajor, renameMemberShape, renameBlockShape_nP,
      List.map_take, renameLevels_id] using this
  | outside I us args np ctors cv caps ty s notMember notQuot constructors arity scope nested
      stored literal inst sort sameLevel =>
    obtain ⟨caps', hstored, -, -, -⟩ := hF.former I cv caps stored
    have hmem : (renameBlockShape c p).memberNames.findIdx? (· == c I) = none := by
      rw [renameBlockShape_memberNames, findIdx_map_injective c inj]; exact notMember
    have hq : c I ≠ quotName := hQ I cv caps stored notQuot
    have hctors := targetCtorsOf_rename c inj hF hR constructors
    have htake : (args.map (renameExpr c id)).take np = (args.take np).map (renameExpr c id) := by
      rw [List.map_take]
    have hinst : instPisWith ((args.map (renameExpr c id)).take np)
        ((renameConstantVal c id cv).type.instantiateLevelParams (renameConstantVal c id cv).levelParams
          (us.map (renameLevel id))) = some (renameExpr c id ty) := by
      have := renameExpr_instPisWith c id (args.take np)
        (Expr.instantiateLevelParams cv.levelParams us cv.type)
      rw [inst] at this
      rw [htake]
      simp only [Option.map_some] at this
      simp only [renameConstantVal, List.map_id, renameLevels_id,
        ← renameExpr_instantiateLevelParams]
      exact this.symm
    have := VLean.FamilySoundness.NestedLiteralMajors.MajorLiteral.outside (fe := fe')
      (p := renameBlockShape c p) (params := params.map (renameExpr c id)) (c I)
      (us.map (renameLevel id)) (args.map (renameExpr c id)) np (ctors.map (renameCtor c))
      (renameConstantVal c id cv) caps' (renameExpr c id ty) s hmem hq hctors
      (by rw [htake]; simpa using arity)
      (by simpa only [htake, List.all_map, Function.comp_def, bvarB_rename, fvarB_rename,
            renameBlockShape_nP] using scope)
      (by simpa only [htake, List.any_map, Function.comp_def, renameBlockShape_memberNames,
            nestOcc_rename c inj] using nested)
      hstored (by rw [formerDefHeaded_rename]; exact literal) hinst
      (by rw [piBinders_snd_rename, sort]; simp [renameExpr, renameLevel_id])
      (by simpa [renameBlockShape] using sameLevel)
    refine (congrArg (fun M => VLean.FamilySoundness.NestedLiteralMajors.MajorLiteral fe'
      (renameBlockShape c p) (params.map (renameExpr c id))
      (renameClassKey c id ⟨I, us, args⟩) M) ?_).mp this
    unfold renameTargetMajor
    simp only [List.map_nil, piBinders_length_rename, htake]
    rfl

end Classes

section Pins
variable (c : Name → Name) {fe fe' : FEnv} (hF : FamilyLookups c fe.find? fe'.find?)
  {env : Env} (hI : InstRenamedLookups c env fe'.env)
include hF hI

/-- **A raw pin certificate is an actual one**: the parameters of an outside class are typed
literally against the family, at the target typing environment. -/
theorem pinsLiteral_rename {d : Nat} {M : TargetMajor}
    (h : VLean.Core.Families.Nested.PublicCheck.PinsLiteral fe env d M) :
    VLean.FamilySoundness.NestedLiteralMajors.PinsLiteral fe' d (renameTargetMajor c id M) := by
  intro hm
  have hm0 : M.member = none := hm
  obtain ⟨typed, cv, caps, stored, arity, literal, spine⟩ := h hm0
  obtain ⟨caps', hstored, -, -, -⟩ := hF.former M.ind cv caps stored
  refine ⟨?_, renameConstantVal c id cv, caps', hstored, ?_, ?_, ?_⟩
  · intro a ha
    obtain ⟨a0, ha0, rfl⟩ := List.mem_map.mp ha
    obtain ⟨ty, hty⟩ := typed a0 ha0
    exact ⟨_, literalInferI_rename hI hty.toLiteral⟩
  · simpa [renameTargetMajor, renameConstantVal] using arity
  · rw [formerDefHeaded_rename]; exact literal
  · have := spineTypedI_rename hI spine.toSpineTyped
    simpa [renameTargetMajor, renameConstantVal, renameLevels_id,
      renameExpr_instantiateLevelParams] using this

end Pins

end VLean.FamilySoundness.NestedPublicClassesRename
