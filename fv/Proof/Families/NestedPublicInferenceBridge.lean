import Proof.Families.NestedViewInference
import Proof.Families.NestedTypedKeys
import Spec.Rules.Families.NestedPublicInference

/-!
# The public view inference embeds the proof-side view inference

`InferAt` (`NestedPublicInference`) is the specified finite inference over a stored view. Here it is
carried into `NestedViewInference.ViewInfer`: the declaration's names are the positional `indexNames`
(`n0 = indexNames`), the constant index map is the identity, the comparison is `CompareAt` at the
stage, and the per-node normalization is `HeadNormalAt` at the stage. Its literal leaves are built
from the specification's raw source slot facts as `LiteralAt` proofs (the numeral's `natBounded` is
dropped: it is not used by the semantic run). A `SpineAt` spine is a `SpineBy` spine typed by that
`ViewInfer`.
-/

set_option autoImplicit false
namespace VLean.FamilySoundness.NestedPublicInferenceBridge
open VLean.Core.Families.Nested.PublicCheck VLean.FamilySoundness.NestedViewInference
  VLean.FamilySoundness.NestedTypedKeys VLean.FamilySoundness.NestedNativeLeaves
  VLean.FamilySoundness.NestedRelaxedInference VLean.FamilySoundness.NestedTypedWalk
open VLean.CoreSoundness (declarationNames term)

/-- The comparison the public inference uses: `CompareAt` at the stage. -/
def publicCmp (stage : VLean.Core.Families.Context) (ps : List ConLeche.Name) : Cmp :=
  fun env depth x y => CompareAt stage ps env depth x y

/-- The normalization the public inference uses: `HeadNormalAt` at the stage. -/
def publicNF (stage : VLean.Core.Families.Context) (ps : List ConLeche.Name) : Normalization :=
  fun _ _ e nf => HeadNormalAt stage ps e nf

/-- **`InferAt` embeds `ViewInfer`** at the positional names, the identity index map, `CompareAt` and
`HeadNormalAt`. -/
theorem inferAt_viewInfer {source : VLean.Core.Environment} {stage : VLean.Core.Families.Context}
    {ps : List ConLeche.Name} {view : ConLeche.Env} {d : Nat} {e ty : ConLeche.Expr}
    (h : InferAt source stage ps view d e ty) :
    ViewInfer source indexNames ps id (publicCmp stage ps) (publicNF stage ps) view d e ty := by
  induction h with
  | sort d u => exact .sort d u
  | fvar d i ty scope => exact .fvar d i ty scope
  | const d c us ci stored arity => exact .const d c us ci stored arity
  | app d f a tf dom body ta fn norm arg agree ihf iha =>
    exact .app d f a tf dom body ta ihf norm iha agree
  | pi d dom body td tr u v domain dn range rn ihd ihr =>
    exact .pi d dom body td tr u v ihd dn ihr rn
  | lam d dom body td ty u domain dn range ihd ihr =>
    exact .lam d dom body td ty u ihd dn ihr
  | letE d ty v b tty tv bty u annot tn value agree body iha ihv ihb =>
    exact .letE d ty v b tty tv bty u iha tn ihv agree ihb
  | nat d value slot provider type address stored support bounded =>
    simpa [term, declarationNames, encode, indexNames] using
      ViewInfer.literalAt (source := source) (n := indexNames) (ps := ps) (idx := id)
        (cmp := publicCmp stage ps) (NF := publicNF stage ps) (env := view) d (.natLit value)
        (.const slot []) (LiteralAt.nat value slot provider type address stored support)
  | string d value slot provider type address stored support =>
    simpa [term, declarationNames, encode, indexNames] using
      ViewInfer.literalAt (source := source) (n := indexNames) (ps := ps) (idx := id)
        (cmp := publicCmp stage ps) (NF := publicNF stage ps) (env := view) d (.strLit value)
        (.const slot []) (LiteralAt.string value slot provider type address stored support)

/-- **`SpineAt` is a `SpineBy` spine** typed by the embedded `ViewInfer`. -/
theorem spineAt_spineBy {source : VLean.Core.Environment} {stage : VLean.Core.Families.Context}
    {ps : List ConLeche.Name} {view : ConLeche.Env} {d : Nat} {t : ConLeche.Expr}
    {ds : List ConLeche.Expr} (h : SpineAt source stage ps view d t ds) :
    SpineBy (fun env d e ty => ViewInfer source indexNames ps id (publicCmp stage ps)
      (publicNF stage ps) env d e ty) (publicCmp stage ps) view d t ds := by
  induction h with
  | nil t => exact .nil t
  | cons ty body a ta as arg agree rest ih =>
    exact .cons ty body a ta as (inferAt_viewInfer arg) agree ih

end VLean.FamilySoundness.NestedPublicInferenceBridge
