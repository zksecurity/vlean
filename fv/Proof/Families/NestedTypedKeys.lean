import Proof.Families.NestedTypedWalk
import Proof.Families.NestedRelaxedInference
import Proof.Families.NestedLiteralRules

/-!
# Family keys from a positive typing judgment

A family at a key (`familyKeyCheck`) is `checkSpineAt` over the family's instantiated stored type:
each argument is inferred and compared with its binder's domain. `SpineBy Ty cmp` types each argument
by an arbitrary positive judgment `Ty` and compares up to an arbitrary positive comparison `cmp`
(`InferWith` is the special case at its own inference, `SpineWith`). The checker's run is derived once
from `TypingRun Ty` and `CmpSound .verified cmp`, proof-side facts about the chosen judgments and not
premises of any admission step; every key check is then a finite positive derivation.
-/

set_option autoImplicit false
namespace VLean.FamilySoundness.NestedTypedKeys
open ConLeche VLean.FamilySoundness.NestedInferredStages VLean.FamilySoundness.NestedRelaxedInference
  VLean.FamilySoundness.NestedTypedWalk VLean.Families.NestedLiteralKeys

/-- **A spine typed by `Ty`, against a telescope, up to `cmp`**: each argument has a type by `Ty`
that compares with its binder's domain, along the instantiated telescope. -/
inductive SpineBy (Ty : Typing) (cmp : Cmp) (env : Env) (d : Nat) :
    ConLeche.Expr → List ConLeche.Expr → Prop where
  | nil (t : ConLeche.Expr) : SpineBy Ty cmp env d t []
  | cons (ty body a ta : ConLeche.Expr) (as : List ConLeche.Expr)
      (arg : Ty env d a ta) (agree : cmp env d ta ty)
      (rest : SpineBy Ty cmp env d (body.instantiate1 a) as) :
      SpineBy Ty cmp env d (.forallE ty body) (a :: as)

/-- **`checkSpineAt` accepts a `SpineBy` spine.** -/
theorem SpineBy.run {Ty : Typing} {cmp : Cmp} (typed : TypingRun Ty) (sound : CmpSound .verified cmp)
    {env : Env} {d : Nat} {t : ConLeche.Expr} {ds : List ConLeche.Expr} (h : SpineBy Ty cmp env d t ds) :
    checkSpineAt (pureOps .verified) env d t ds = .ok () := by
  induction h with
  | nil t => rfl
  | cons ty body a ta as arg agree rest ih =>
    have h1 : (pureOps .verified).inferType env d a = .ok ta := typed _ _ _ _ arg
    have h2 : (pureOps .verified).isDefEq env d ta ty = .ok true := sound env d ta ty agree false
    simp only [checkSpineAt, h1, h2, bind, Except.bind, ite_true]
    simpa using ih

/-- Every `SpineWith` spine is a `SpineBy` at its own inference. -/
theorem SpineBy.ofWith {cmp : Cmp} {env : Env} {d : Nat} {t : ConLeche.Expr} {ds : List ConLeche.Expr}
    (h : SpineWith cmp env d t ds) : SpineBy (InferWith cmp) cmp env d t ds := by
  induction h with
  | nil t => exact .nil t
  | cons ty body a ta as arg agree rest ih => exact .cons ty body a ta as arg agree ih

/-- **A family at a key, typed**: a stored inductive found in the context at the key's level count,
its stored type showing its telescope, the arguments typed against it by `SpineBy`. -/
def FamilyKeyTyped (Ty : Typing) (cmp : Cmp) : KeyTyping :=
  fun ctx env d c us ds => ∃ (cv : ConstantVal) (caps : IndCaps), ctx.find? c = some (.indInfo cv caps) ∧
    us.length = cv.levelParams.length ∧ formerDefHeaded cv = false ∧
    SpineBy Ty cmp env d (cv.type.instantiateLevelParams cv.levelParams us) ds

/-- **The checker's `familyKeyCheck` accepts a typed key.** -/
theorem familyKeyCheck_typed {Ty : Typing} {cmp : Cmp} (typed : TypingRun Ty)
    (sound : CmpSound .verified cmp) {ctx : NestCtx} {env : Env} {d : Nat} {c : Name}
    {us : List ConLeche.Level} {ds : List ConLeche.Expr} (h : FamilyKeyTyped Ty cmp ctx env d c us ds) :
    familyKeyCheck (pureOps .verified) env ctx.find? d c us ds = .ok () := by
  obtain ⟨cv, caps, found, arity, shows, spine⟩ := h
  unfold familyKeyCheck
  rw [found]
  simp only [arity, familyTelescope_literal _ env cv caps shows, bind, Except.bind, pure,
    Except.pure]
  simpa using spine.run typed sound

/-- **The key judgment is run by the checker.** -/
theorem keyTypingRun_of_spineBy {Ty : Typing} {cmp : Cmp} (typed : TypingRun Ty)
    (sound : CmpSound .verified cmp) : KeyTypingRun (FamilyKeyTyped Ty cmp) :=
  fun _ _ _ _ _ _ h => familyKeyCheck_typed typed sound h

/-- A literally typed spine is a `SpineBy` at the strict judgment and the equality comparison. -/
theorem SpineBy.ofSpineTyped {env : Env} {d : Nat} {t : ConLeche.Expr} {ds : List ConLeche.Expr}
    (h : VLean.Families.NestedLiteralKeys.SpineTyped env d t ds) :
    SpineBy (fun env d e ty => VLean.FamilySoundness.NestedLiteralInference.LiteralInfer env d e ty)
      (fun _ _ x y => x = y) env d t ds := by
  induction h with
  | nil t => exact .nil t
  | cons ty body a as arg rest ih => exact .cons ty body a ty as arg rfl ih

/-- A literal key is a typed key at the strict judgment (reflexive comparison). -/
theorem FamilyKeyLit.toTyped {ctx : NestCtx} {env : Env} {d : Nat} {c : Name}
    {us : List ConLeche.Level} {ds : List ConLeche.Expr}
    (h : VLean.Families.NestedLiteralWalk.FamilyKeyLit ctx env d c us ds) :
    FamilyKeyTyped (fun env d e ty => VLean.FamilySoundness.NestedLiteralInference.LiteralInfer env d e ty)
      (fun _ _ x y => x = y) ctx env d c us ds := by
  obtain ⟨cv, caps, found, arity, shows, spine⟩ := h
  exact ⟨cv, caps, found, arity, shows, SpineBy.ofSpineTyped spine⟩

end VLean.FamilySoundness.NestedTypedKeys
