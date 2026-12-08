import Proof.Families.NestedRelaxedInference
import Proof.Families.NestedLiteralRename
import Proof.Families.NestedLiteralRules

/-!
# Renaming a relaxed derivation

A relaxed derivation (`InferWith`, `SpineWith`) at a source environment is renamed, term and type,
along a constant renaming whose lookups are renamed (`InstRenamedLookups`), provided the comparison
transports: the comparisons the derivation uses at the source environment hold, renamed, at the
target environment. No soundness of either comparison and no checker run is needed. The strict
`LiteralInfer`, the raw `PublicCheck.Infer` and any reflexive target comparison embed.
-/

set_option autoImplicit false
namespace VLean.FamilySoundness.NestedRelaxedRename
open VLean.FamilySoundness.NestedRelaxedInference
open VLean.TermAdmission.PublicRename (renameExpr renameExpr_instantiate1)
open VLean.FamilySoundness.NestedLiteralRename (InstRenamedLookups renameLevel_id renameLevels_id)
open VLean.FamilySoundness.NestedGeneratorRename (renameExpr_abstract1)

/-- The comparison `cmp` at `env` is carried by `cmp'` at `env'` along the renaming `c`. -/
def CmpRenamed (c : ConLeche.Name → ConLeche.Name) (cmp : Cmp) (env : ConLeche.Env) (cmp' : Cmp)
    (env' : ConLeche.Env) : Prop :=
  ∀ d x y, cmp env d x y → cmp' env' d (renameExpr c id x) (renameExpr c id y)

/-- **A relaxed derivation renames**: term and type are renamed, the comparison is carried over. -/
theorem inferWith_rename {c : ConLeche.Name → ConLeche.Name} {cmp cmp' : Cmp}
    {env env' : ConLeche.Env} (hl : InstRenamedLookups c env env') (hc : CmpRenamed c cmp env cmp' env')
    {d : Nat} {e ty : ConLeche.Expr} (h : InferWith cmp env d e ty) :
    InferWith cmp' env' d (renameExpr c id e) (renameExpr c id ty) := by
  induction h with
  | sort d u => simpa [renameExpr, renameLevel_id] using InferWith.sort (cmp := cmp') (env := env') d u
  | fvar d i ty scope => exact InferWith.fvar d i (renameExpr c id ty) scope
  | const d n us ci stored arity =>
    obtain ⟨ci', found', hlen, hinst⟩ := hl n ci stored
    have := InferWith.const (cmp := cmp') (env := env') d (c n) us ci' found' (by rw [hlen]; exact arity)
    rw [hinst us arity] at this
    simpa [renameExpr, renameLevels_id] using this
  | app d f a dom body ta fn arg agree ihf iha =>
    have ihf' : InferWith cmp' env' d (renameExpr c id f)
        (.forallE (renameExpr c id dom) (renameExpr c id body)) := by
      simpa [renameExpr] using ihf
    have := InferWith.app (cmp := cmp') (env := env') d _ _ _ _ _ ihf' iha (hc d ta dom agree)
    simpa [renameExpr, renameExpr_instantiate1] using this
  | pi d dom body u v domain range ihd ihr =>
    have ihd' : InferWith cmp' env' d (renameExpr c id dom) (.sort u) := by
      simpa [renameExpr, renameLevel_id] using ihd
    have ihr' : InferWith cmp' env' (d + 1)
        ((renameExpr c id body).instantiate1 (.fvar d (renameExpr c id dom))) (.sort v) := by
      simpa [renameExpr, renameExpr_instantiate1, renameLevel_id] using ihr
    have := InferWith.pi (cmp := cmp') (env := env') d _ _ u v ihd' ihr'
    simpa [renameExpr, renameLevel_id] using this
  | lam d dom body ty u domain range ihd ihr =>
    have ihd' : InferWith cmp' env' d (renameExpr c id dom) (.sort u) := by
      simpa [renameExpr, renameLevel_id] using ihd
    have ihr' : InferWith cmp' env' (d + 1)
        ((renameExpr c id body).instantiate1 (.fvar d (renameExpr c id dom))) (renameExpr c id ty) := by
      simpa [renameExpr, renameExpr_instantiate1] using ihr
    have := InferWith.lam (cmp := cmp') (env := env') d _ _ _ u ihd' ihr'
    simpa [renameExpr, renameExpr_abstract1] using this

/-- **A relaxed spine renames**, telescope and arguments. -/
theorem spineWith_rename {c : ConLeche.Name → ConLeche.Name} {cmp cmp' : Cmp}
    {env env' : ConLeche.Env} (hl : InstRenamedLookups c env env') (hc : CmpRenamed c cmp env cmp' env')
    {d : Nat} {t : ConLeche.Expr} {ds : List ConLeche.Expr} (h : SpineWith cmp env d t ds) :
    SpineWith cmp' env' d (renameExpr c id t) (ds.map (renameExpr c id)) := by
  induction h with
  | nil t => exact SpineWith.nil _
  | cons ty body a ta as arg agree rest ih =>
    have := SpineWith.cons (cmp := cmp') (env := env') (d := d) (renameExpr c id ty)
      (renameExpr c id body) (renameExpr c id a) (renameExpr c id ta) (as.map (renameExpr c id))
      (inferWith_rename hl hc arg) (hc d ta ty agree)
      (by simpa [renameExpr_instantiate1] using ih)
    simpa [renameExpr] using this

/-- The strict comparison is carried by any reflexive target comparison. -/
theorem cmpRenamed_strict {c : ConLeche.Name → ConLeche.Name} {env env' : ConLeche.Env}
    {cmp' : Cmp} (refl : ∀ d x, cmp' env' d x x) : CmpRenamed c strictCmp env cmp' env' := by
  intro d x y h
  have : x = y := h
  subst this
  exact refl d _

/-- **A strict literal derivation renames into a relaxed one** at any reflexive target comparison. -/
theorem literal_rename_with {c : ConLeche.Name → ConLeche.Name} {env env' : ConLeche.Env}
    {cmp' : Cmp} (hl : InstRenamedLookups c env env') (refl : ∀ d x, cmp' env' d x x)
    {d : Nat} {e ty : ConLeche.Expr}
    (h : VLean.FamilySoundness.NestedLiteralInference.LiteralInfer env d e ty) :
    InferWith cmp' env' d (renameExpr c id e) (renameExpr c id ty) :=
  inferWith_rename hl (cmpRenamed_strict refl) (InferWith.ofLiteral (cmp := strictCmp) strictCmp_refl h)

/-- **A raw public derivation renames into a relaxed one** at any reflexive target comparison. -/
theorem infer_rename_with {c : ConLeche.Name → ConLeche.Name} {env env' : ConLeche.Env}
    {cmp' : Cmp} (hl : InstRenamedLookups c env env') (refl : ∀ d x, cmp' env' d x x)
    {d : Nat} {e ty : ConLeche.Expr}
    (h : VLean.Core.Families.Nested.PublicCheck.Infer env d e ty) :
    InferWith cmp' env' d (renameExpr c id e) (renameExpr c id ty) :=
  literal_rename_with hl refl h.toLiteral

/-- A raw public spine renames into a relaxed one. -/
theorem spine_rename_with {c : ConLeche.Name → ConLeche.Name} {env env' : ConLeche.Env}
    {cmp' : Cmp} (hl : InstRenamedLookups c env env') (refl : ∀ d x, cmp' env' d x x)
    {d : Nat} {t : ConLeche.Expr} {ds : List ConLeche.Expr}
    (h : VLean.Families.NestedLiteralKeys.SpineTyped env d t ds) :
    SpineWith cmp' env' d (renameExpr c id t) (ds.map (renameExpr c id)) :=
  spineWith_rename hl (cmpRenamed_strict refl) (SpineWith.ofSpineTyped (cmp := strictCmp) strictCmp_refl h)

end VLean.FamilySoundness.NestedRelaxedRename
