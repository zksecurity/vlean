import Proof.Families.NestedRelaxedRename
import Proof.Families.NestedLevelCompare
import Proof.Families.NestedLiteralInference

/-!
# The level-equivalence comparison for the relaxed judgment

`levelCmp` relates two types that differ only at the levels of their sorts (`skelCheck`). It is
sound for `isDefEqCore` at every mode and eagerness (`isDefEqCore_skelCheck`), reflexive, and
carried by any constant renaming (a renaming leaves levels alone). A finite syntax walk,
`levelType`, is `literalType` with the argument comparison replaced by `skelCheck`; its result is a
`levelCmp` derivation (`InferWith levelCmp`) and so, by `InferWith.run`, an accepted inference of
the actual pure checker. `levelSpine` does the same for an application spine.
-/

set_option autoImplicit false
namespace VLean.FamilySoundness.NestedLevelInference
open VLean.FamilySoundness.NestedRelaxedInference
open VLean.FamilySoundness.NestedLevelCompare (Skel skelCheck skelCheck_skel isDefEqCore_skelCheck)
open VLean.TermAdmission.PublicRename (renameExpr)
open VLean.FamilySoundness.NestedLiteralRename (InstRenamedLookups renameLevel_id)
open VLean.FamilySoundness.NestedRelaxedRename (CmpRenamed)

/-- Two types related at their sorts' levels only. -/
def levelCmp : Cmp := fun _ _ a b => skelCheck a b = true

theorem levelCmp_sound (mode : ConLeche.CheckMode) : CmpSound mode levelCmp :=
  fun env d _ _ h eager => isDefEqCore_skelCheck mode eager env d h

theorem levelCmp_refl (env : ConLeche.Env) (d : Nat) (x : ConLeche.Expr) : levelCmp env d x x := by
  unfold levelCmp skelCheck
  simp

/-- The strict comparison is a special case. -/
theorem strictCmp_le_levelCmp (env : ConLeche.Env) (d : Nat) (x y : ConLeche.Expr)
    (h : strictCmp env d x y) : levelCmp env d x y := by
  have : x = y := h
  subst this
  exact levelCmp_refl env d x

/-! ## The comparison renames -/

theorem skel_skelCheck : ∀ {n : Nat} {a b : ConLeche.Expr}, Skel n a b → skelCheck a b = true
  | _, _, _, .refl a => by unfold skelCheck; simp
  | _, _, _, .sort h => by unfold skelCheck; simp [h]
  | _, _, _, .pi h1 h2 => by
    unfold skelCheck
    simp [skel_skelCheck h1, skel_skelCheck h2]

theorem Skel.renamed (c : ConLeche.Name → ConLeche.Name) :
    ∀ {n : Nat} {a b : ConLeche.Expr}, Skel n a b → Skel n (renameExpr c id a) (renameExpr c id b)
  | _, _, _, .refl a => .refl _
  | _, _, _, .sort h => by
    simpa [renameExpr, renameLevel_id] using Skel.sort h
  | _, _, _, .pi h1 h2 => by
    simpa [renameExpr] using Skel.pi (Skel.renamed c h1) (Skel.renamed c h2)

theorem skelCheck_renamed (c : ConLeche.Name → ConLeche.Name) {a b : ConLeche.Expr}
    (h : skelCheck a b = true) : skelCheck (renameExpr c id a) (renameExpr c id b) = true := by
  obtain ⟨n, hn⟩ := skelCheck_skel a b h
  exact skel_skelCheck (Skel.renamed c hn)

/-- **The level comparison is carried by any constant renaming**, between any two environments. -/
theorem levelCmp_renamed (c : ConLeche.Name → ConLeche.Name) (env env' : ConLeche.Env) :
    CmpRenamed c levelCmp env levelCmp env' :=
  fun _ _ _ h => skelCheck_renamed c h

/-! ## The finite walk -/

/-- A finite syntax walk for a level-compared derivation. Its budget bounds only the search. -/
def levelType (env : ConLeche.Env) : Nat → Nat → ConLeche.Expr → Option ConLeche.Expr
  | 0, _, _ => none
  | fuel+1, d, e => match e with
    | .sort u => some (.sort (.succ u))
    | .fvar i ty => if i < d then some ty else none
    | .const n us => do
      let ci ← env.find? n
      if us.length = ci.toConstantVal.levelParams.length then
        some (ci.toConstantVal.type.instantiateLevelParams ci.toConstantVal.levelParams us)
      else none
    | .app f a => do
      let .forallE dom body ← levelType env fuel d f | none
      let ta ← levelType env fuel d a
      if skelCheck ta dom then some (body.instantiate1 a) else none
    | .forallE dom body => do
      let .sort u ← levelType env fuel d dom | none
      let .sort v ← levelType env fuel (d+1) (body.instantiate1 (.fvar d dom)) | none
      some (.sort (.imax u v))
    | .lam dom body => do
      let .sort _ ← levelType env fuel d dom | none
      let ty ← levelType env fuel (d+1) (body.instantiate1 (.fvar d dom))
      some (.forallE dom (ty.abstract1 d))
    | _ => none

theorem levelType_sound {env : ConLeche.Env} {fuel d : Nat} {e ty : ConLeche.Expr}
    (h : levelType env fuel d e = some ty) : InferWith levelCmp env d e ty := by
  induction fuel generalizing d e ty with
  | zero => simp [levelType] at h
  | succ fuel ih =>
    cases e with
    | sort u =>
      have eq := Option.some.inj h
      subst ty
      exact .sort d u
    | fvar i A =>
      simp only [levelType] at h
      split at h
      · have eq := Option.some.inj h
        subst ty
        exact .fvar d i A ‹_›
      · contradiction
    | const n us =>
      cases hs : env.find? n with
      | none => simp [levelType, hs] at h
      | some ci =>
        simp only [levelType, hs, bind, Option.bind] at h
        split at h
        · have eq := Option.some.inj h
          subst ty
          exact .const d n us ci hs ‹_›
        · contradiction
    | app f a =>
      cases hf : levelType env fuel d f with
      | none => simp [levelType, hf] at h
      | some tf =>
        cases tf <;> simp only [levelType, hf, bind, Option.bind] at h <;> try contradiction
        case forallE A B =>
          cases ha : levelType env fuel d a with
          | none => simp [ha] at h
          | some ta =>
            simp only [ha] at h
            split at h
            · rename_i ok
              have eq := Option.some.inj h
              subst ty
              exact .app d f a A B ta (ih hf) (ih ha) ok
            · contradiction
    | forallE A B =>
      cases hd : levelType env fuel d A with
      | none => simp [levelType, hd] at h
      | some dom =>
        cases dom <;> simp only [levelType, hd, bind, Option.bind] at h <;> try contradiction
        case sort u =>
          cases hr : levelType env fuel (d+1) (B.instantiate1 (.fvar d A)) with
          | none => simp [hr] at h
          | some range =>
            cases range <;> simp only [hr] at h <;> try contradiction
            case sort v =>
              have eq := Option.some.inj h
              subst ty
              exact .pi d A B u v (ih hd) (ih hr)
    | lam A B =>
      cases hd : levelType env fuel d A with
      | none => simp [levelType, hd] at h
      | some dom =>
        cases dom <;> simp only [levelType, hd, bind, Option.bind] at h <;> try contradiction
        case sort u =>
          cases hr : levelType env fuel (d+1) (B.instantiate1 (.fvar d A)) with
          | none => simp [hr] at h
          | some body =>
            simp only [hr] at h
            have eq := Option.some.inj h
            subst ty
            exact .lam d A B body u (ih hd) (ih hr)
    | bvar _ | proj _ _ _ | letE _ _ _ | lit _ => simp [levelType] at h

/-- **The walk's answer is the actual checker's inference.** -/
theorem levelType_run {env : ConLeche.Env} {fuel d : Nat} {e ty : ConLeche.Expr}
    (h : levelType env fuel d e = some ty) (mode : ConLeche.CheckMode) (eager : Bool) :
    ConLeche.inferTypeCore mode eager env d e = .ok ty :=
  (levelType_sound h).run (levelCmp_sound mode) eager

/-! ## The spine -/

/-- A spine of arguments against a telescope, each argument's walked type `skelCheck`-related to its
binder's domain. -/
def levelSpine (env : ConLeche.Env) (fuel d : Nat) : ConLeche.Expr → List ConLeche.Expr → Bool
  | _, [] => true
  | .forallE ty body, a :: as =>
    match levelType env fuel d a with
    | some ta => skelCheck ta ty && levelSpine env fuel d (body.instantiate1 a) as
    | none => false
  | _, _ :: _ => false

theorem levelSpine_sound {env : ConLeche.Env} {fuel d : Nat} :
    ∀ (t : ConLeche.Expr) (ds : List ConLeche.Expr), levelSpine env fuel d t ds = true →
      SpineWith levelCmp env d t ds
  | _, [], _ => .nil _
  | .forallE ty body, a :: as, h => by
    simp only [levelSpine] at h
    cases hl : levelType env fuel d a with
    | none => simp [hl] at h
    | some ta =>
      simp only [hl, Bool.and_eq_true] at h
      exact .cons ty body a ta as (levelType_sound hl) h.1 (levelSpine_sound _ _ h.2)
  | .sort _, _ :: _, h | .bvar _, _ :: _, h | .fvar _ _, _ :: _, h | .const _ _, _ :: _, h
  | .app _ _, _ :: _, h | .lam _ _, _ :: _, h | .letE _ _ _, _ :: _, h | .lit _, _ :: _, h
  | .proj _ _ _, _ :: _, h => by simp [levelSpine] at h

/-- **The spine walk is the actual checker's `checkSpineAt`.** -/
theorem levelSpine_run {mode : ConLeche.CheckMode} {env : ConLeche.Env} {fuel d : Nat}
    {t : ConLeche.Expr} {ds : List ConLeche.Expr} (h : levelSpine env fuel d t ds = true) :
    ConLeche.checkSpineAt (ConLeche.pureOps mode) env d t ds = .ok () :=
  (levelSpine_sound t ds h).run (levelCmp_sound mode)

end VLean.FamilySoundness.NestedLevelInference
