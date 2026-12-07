import Proof.Families.NestedLiteralInference
import Proof.Families.NestedRosePublicModel

set_option autoImplicit false
namespace VLean.FamilySoundness.NestedRose.LiteralTyping
open ConLeche VLean.FamilySoundness.NestedLiteralInference

def staged : Env := listEnv.pushDelta roseRecords []

def typeChecks : Bool := roseRecords.all fun ci =>
  match literalType staged 128 0 ci.toConstantVal.type with
  | some (.sort _) => true
  | _ => false

def ruleChecks : Bool := roseRecords.all fun ci => match ci with
  | .recInfo _ _ _ _ rules => rules.all fun r => (literalType staged 128 0 r.rhs).isSome
  | _ => true

open ConLeche in
attribute [local cbv_eval] Std.HashMap.getElem?_insert mkFEnv_find? mkFEnv_findTable?
  Expr.bvarB_eq Expr.fvarB_eq Std.HashMap.isEmpty_insert whnfCore_unfold whnf_unfold
  inferTypeCore_unfold inferTypeIO_unfold isDefEqCore_unfold

set_option maxRecDepth 10000
set_option maxHeartbeats 6000000
set_option cbv.maxSteps 8000000

theorem typesLiteral : typeChecks = true := by cbv

theorem rulesLiteral : ruleChecks = true := by cbv

/-- The literal candidate has actual derivations for all four published
types, rather than only a computation of their checker runs. -/
theorem declaredTypes : ∀ ci ∈ roseRecords,
    ∃ u, LiteralInfer staged 0 ci.toConstantVal.type (.sort u) := by
  intro ci mem
  have h := List.all_eq_true.mp typesLiteral ci mem
  unfold typeChecks at h
  cases he : literalType staged 128 0 ci.toConstantVal.type with
  | none => simp [he] at h
  | some t =>
    cases t <;> simp only [he,Bool.false_eq_true] at h <;> try contradiction
    case sort u => exact ⟨u,literalType_sound he⟩

/-- All three published rule bodies also have literal derivations at the
staged public environment. This only certifies inference, not comparison
against the type of the corresponding generated eliminator equation. -/
theorem declaredRules (cv : ConstantVal) (major pre : Nat) (k : Bool) (rules : List RecRule)
    (stored : ConstantInfo.recInfo cv major pre k rules ∈ roseRecords) :
    ∀ rule ∈ rules, ∃ ty, LiteralInfer staged 0 rule.rhs ty := by
  intro rule mem
  have h := List.all_eq_true.mp rulesLiteral (.recInfo cv major pre k rules) stored
  change rules.all (fun r => (literalType staged 128 0 r.rhs).isSome) = true at h
  have found := List.all_eq_true.mp h rule mem
  obtain ⟨ty,eq⟩ := Option.isSome_iff_exists.mp found
  exact ⟨ty,literalType_sound eq⟩

end VLean.FamilySoundness.NestedRose.LiteralTyping
