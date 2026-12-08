import Spec.Rules.Families.NestedPublicSelection
import Proof.Families.NestedPublicApartnessBridge
import Proof.Families.NestedUnarySelection
import Proof.Families.NestedPublicRowRefBridge

/-!
# The public key apartness transports to the proof's key apartness

`Spec.Rules.Families.NestedPublicSelection` states a class's key apartness over the encoded stage:
the levels differ, or they agree and the parameter lists differ at one positively apart component
(`ParamApartAt`, whose rigid arm carries the public `ApartAt`), the earlier components being literal
matches (`ParamPairLit`). This module carries it along a global renaming `r` to the proof's
`NestedUnarySelection.KeyApart` of the renamed block shape, former types, class and recorded row:

* `paramApartAt_paramApart`: a rigid component gets the apartness `apartAt_apart` of the moved,
  abstracted and renamed terms, its two sort typings from the apartness's own pair, the syntactic
  difference from the pair, the io-grade run `RigidApart.generalIO (termInfer_ioGrade cmp)`, and the
  core-grade run of the typings `TermInfer.run` from a sound comparison `CmpSound .verified cmp`
  (`ParamApart.typed`); an open component is unchanged;
* `paramsApartAt_paramsApart`: the earlier components are literal matches, renamed by
  `paramPairLit_rename` (from `NatAvoid` and `AliasLookups`);
* `keyApartAt_keyApart`: the key, at the renamed shape, the renamed former types and class, and the
  unchanged levels and depth.

The abstraction `targetAbs` and the canonical move `targetCanonParams` commute with the renaming
(`NestedPublicRowsRename`). No checker verdict is a premise.
-/

set_option autoImplicit false
namespace VLean.FamilySoundness.NestedPublicKeySelectionBridge
open VLean.Core.Families.Nested VLean.TermAdmission.PublicRename
open VLean.FamilySoundness.NestedPublicApartnessBridge VLean.FamilySoundness.NestedRigidHeads
  VLean.FamilySoundness.NestedRigidIORun VLean.FamilySoundness.NestedTermInference
open VLean.FamilySoundness.NestedPublicRowsRename (renameBlockShape shapeNames_rename targetAbs_rename
  targetHoles_rename canonParams_rename paramPairLit_rename NatAvoid AliasLookups)
open VLean.FamilySoundness.NestedGeneratorRename (renameTargetMajor)
open VLean.FamilySoundness.NestedLiteralWalkRename (fvarB_rename bvarB_rename)
open VLean.FamilySoundness.NestedLiteralRename (renameLevels_id)
open VLean.FamilySoundness.NestedPublicRowRefBridge (paramPairLit_toProof)
open VLean.FamilySoundness.NestedUnarySelection (ParamApart ParamsApart KeyApart RigidApart)

/-- Every apartness derivation carries its pair. -/
theorem apart_pair {Ty : Typing} {env : ConLeche.Env} {d : Nat} {x y : ConLeche.Expr}
    (h : Apart Ty env d x y) : Pair Ty env d x y := by
  cases h with
  | direct P _ => exact P
  | spine P _ _ _ => exact P
  | heads P _ _ => exact P

variable {source : VLean.Core.Environment} {stage : VLean.Core.Families.Context}
  {ps : List ConLeche.Name} {view : ConLeche.Env} {r : ConLeche.Name → ConLeche.Name}
  {n : VLean.CoreSoundness.Names} {env' : ConLeche.Env}
  {cmp : VLean.FamilySoundness.NestedRelaxedInference.Cmp} {d : Nat}
  {absM absM' : ConLeche.Expr → ConLeche.Expr} {pfvs : List ConLeche.Expr}

/-- **One public parameter pair, apart, renames to the proof's `ParamApart`.** -/
theorem paramApartAt_paramApart (R : ApartRenaming source stage ps view r n env' cmp)
    (sound : VLean.FamilySoundness.NestedRelaxedInference.CmpSound .verified cmp)
    (habs : ∀ e, renameExpr r id (absM e) = absM' (renameExpr r id e)) {a b : ConLeche.Expr}
    (h : PublicCheck.ParamApartAt source stage ps view absM pfvs d a b) :
    ParamApart env' absM' (pfvs.map (renameExpr r id)) d (renameExpr r id a) (renameExpr r id b) := by
  cases h with
  | open_ scope =>
    refine .open_ ?_
    rw [bvarB_rename, bvarB_rename, fvarB_rename, fvarB_rename, List.length_map]
    exact scope
  | rigid leftBound rightBound leftFree rightFree apart =>
    have hA := apartAt_apart R apart
    have ea : renameExpr r id (absM (ConLeche.targetCanonParams pfvs a)) =
        absM' (ConLeche.targetCanonParams (pfvs.map (renameExpr r id)) (renameExpr r id a)) := by
      rw [habs, canonParams_rename]
    have eb : renameExpr r id (absM (ConLeche.targetCanonParams pfvs b)) =
        absM' (ConLeche.targetCanonParams (pfvs.map (renameExpr r id)) (renameExpr r id b)) := by
      rw [habs, canonParams_rename]
    rw [ea, eb] at hA
    obtain ⟨p, tx⟩ := (apart_pair hA).tx
    obtain ⟨q, ty⟩ := (apart_pair hA).ty
    exact .typed (fun env d e ty h => TermInfer.run sound h false)
      (by rw [bvarB_rename]; exact leftBound) (by rw [bvarB_rename]; exact rightBound)
      (by rw [fvarB_rename, List.length_map]; exact leftFree)
      (by rw [fvarB_rename, List.length_map]; exact rightFree)
      (apart_pair hA).ne tx ty (.generalIO (termInfer_ioGrade cmp) hA)

/-- **The parameter lists, apart.** -/
theorem paramsApartAt_paramsApart (R : ApartRenaming source stage ps view r n env' cmp)
    (sound : VLean.FamilySoundness.NestedRelaxedInference.CmpSound .verified cmp)
    (hnat : NatAvoid r view) (hA : AliasLookups r view env')
    (habs : ∀ e, renameExpr r id (absM e) = absM' (renameExpr r id e)) :
    ∀ {as bs : List ConLeche.Expr},
      PublicCheck.ParamsApartAt source stage ps view absM pfvs d as bs →
      ParamsApart env' absM' (pfvs.map (renameExpr r id)) d (as.map (renameExpr r id))
        (bs.map (renameExpr r id))
  | _, _, .here apart => .here (paramApartAt_paramApart R sound habs apart)
  | _, _, .skip same rest =>
    .skip (paramPairLit_rename r R.inj hnat hA habs (paramPairLit_toProof same))
      (paramsApartAt_paramsApart R sound hnat hA habs rest)
  | _, _, .shortL => .shortL
  | _, _, .shortR => .shortR

/-- **A public class key apartness renames to the proof's `KeyApart`** at the renamed block shape,
former types and class; the levels and the depth are unchanged. -/
theorem keyApartAt_keyApart (R : ApartRenaming source stage ps view r n env' cmp)
    (sound : VLean.FamilySoundness.NestedRelaxedInference.CmpSound .verified cmp)
    (hnat : NatAvoid r view) (hA : AliasLookups r view env') {p : ConLeche.BlockShape}
    {formerTys : List ConLeche.Expr} {M : ConLeche.TargetMajor} {us : List ConLeche.Level}
    {ds : List ConLeche.Expr}
    (h : PublicCheck.KeyApartAt source stage ps view p formerTys M us ds) :
    KeyApart env' (renameBlockShape r p) (formerTys.map (renameExpr r id)) (renameTargetMajor r id M) us
      (ds.map (renameExpr r id)) := by
  rcases h with hl | ⟨hl, hp⟩
  · left
    simpa [renameTargetMajor, renameLevels_id] using hl
  · right
    refine ⟨by simpa [renameTargetMajor, renameLevels_id] using hl, ?_⟩
    have hs := shapeNames_rename r p
    have habs : ∀ e, renameExpr r id (ConLeche.targetAbs p.memberNames (p.lps.map .param)
        (ConLeche.targetHoles formerTys M.pfvs.length) e) =
        ConLeche.targetAbs (renameBlockShape r p).memberNames ((renameBlockShape r p).lps.map .param)
          (ConLeche.targetHoles (formerTys.map (renameExpr r id)) (M.pfvs.map (renameExpr r id)).length)
          (renameExpr r id e) := by
      intro e
      rw [targetAbs_rename r R.inj, hs.names, hs.lps, List.length_map, targetHoles_rename]
    have := paramsApartAt_paramsApart R sound hnat hA habs hp
    simpa [renameTargetMajor, List.length_map] using this

end VLean.FamilySoundness.NestedPublicKeySelectionBridge
