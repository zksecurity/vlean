/-
Projection declarations, cursor and result rules.
Rust: rule/projection.rs Rule::projection_cursor, Rule::projection_result,
Rule::projection_type and Rule::projection_reduction; rule/string.rs Rule::string_major;
rule.rs Rule::typing and Rule::reduction.
Inspected at commit 1c75dc83a7f77f1c51035f0cab3f3c6b8bbd29e4.
Assume validated rows, ranged arithmetic and prefix-ordered argument lists.
Declaration and recursive buses are inputs. Provider equality preserves a required
shared rank. Optional reads allow equality after decoding distinct identifiers.
ProjectionPremises contains the typing and reduction rows. JudgmentRules contains
projection congruence. Substitution contains the four projection substitution rows.
-/
import Spec.Rules.Strings
import Spec.Rules.LevelOrder
set_option autoImplicit false
namespace VLean.Core.ProjectionRows

structure Declarations where
  -- Slot.u in the validated slot table. The IndData recursion field is raw.
  universeCount : Nat → Nat
  ctorOf : Nat → Nat → Nat → Prop
  indData : Nat → Nat → Nat → Nat → Nat → Prop
  ctorData : Nat → Nat → Nat → Nat → Prop

-- projection_sort obtains a sort from inference and an optional reduction.
def SortFlag (infer red : Expr → Expr → Prop) (e : Expr) (proof : Bool) : Prop :=
  ∃ (ty : Expr) (l : Level), infer e ty ∧ (ty = .sort l ∨ red ty (.sort l)) ∧ l.isZero = proof

inductive Cursor (infer red : Expr → Expr → Prop) (c : Nat) (x : Expr) (np : Nat)
    (prop : Bool) (t : Expr) : List Expr → Expr → Prop where
  -- rule/projection.rs Rule::projection_cursor("cursor-nil")
  | proj_cursor_nil : Cursor infer red c x np prop t [] t
  -- rule/projection.rs Rule::projection_cursor("cursor-param")
  | proj_cursor_param (p : List Expr) (arg a b out : Expr)
      (previous : Cursor infer red c x np prop t p (.pi a b)) (param : p.length < np)
      (inst : Inst b [arg] 0 out) : Cursor infer red c x np prop t (p ++ [arg]) out
  -- rule/projection.rs Rule::projection_cursor("cursor-proof")
  | proj_cursor_proof (p : List Expr) (a b out : Expr)
      (previous : Cursor infer red c x np prop t p (.pi a b)) (field : np ≤ p.length)
      (isProp : prop = true) (domain : SortFlag infer red a true)
      (inst : Inst b [.proj c (p.length - np) x] 0 out) :
      Cursor infer red c x np prop t (p ++ [.proj c (p.length - np) x]) out
  -- rule/projection.rs Rule::projection_cursor("cursor-field")
  | proj_cursor_field (p : List Expr) (a b out : Expr)
      (previous : Cursor infer red c x np prop t p (.pi a b)) (field : np ≤ p.length)
      (independent : prop = true → b.lbr = 0) (inst : Inst b [.proj c (p.length - np) x] 0 out) :
      Cursor infer red c x np prop t (p ++ [.proj c (p.length - np) x]) out

inductive Result (infer red : Expr → Expr → Prop) (c : Nat) (x family t : Expr)
    (args : List Expr) (np : Nat) : Expr → Prop where
  -- rule/projection.rs Rule::projection_result(true) for "result-proof"
  | proj_result_proof (a b : Expr) (sort : SortFlag infer red family true)
      (cursor : Cursor infer red c x np true t args (.pi a b)) (field : SortFlag infer red a true) :
      Result infer red c x family t args np a
  -- rule/projection.rs Rule::projection_result(false) for "result-data"
  | proj_result_data (a b : Expr) (sort : SortFlag infer red family false)
      (cursor : Cursor infer red c x np false t args (.pi a b)) : Result infer red c x family t args np a

end VLean.Core.ProjectionRows
