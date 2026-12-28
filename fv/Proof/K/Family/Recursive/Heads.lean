import Spec.Rules.Families.Mutual
import Mathlib.Data.List.Forall2

/-! The block array of the circuit holds each member's former with empty
universe instances, while `blockHeads` uses the instance of the block. The
occurrence relations compare only the slots, so they agree on both arrays. -/

set_option autoImplicit false
namespace VLean.K.Family.Recursive
open Core

/-- Two constants of one slot. -/
def SameHead (a b : Expr) : Prop := ∃ slot us vs, a = .const slot us ∧ b = .const slot vs

/-- Two lists of constants with the same slots in the same order. -/
abbrev SameHeads (xs ys : List Expr) : Prop := List.Forall₂ SameHead xs ys

theorem forall₂_snoc {α β : Type} {R : α → β → Prop} {xs : List α} {x : α} {ys : List β}
    (h : List.Forall₂ R (xs ++ [x]) ys) :
    ∃ ys' y, ys = ys' ++ [y] ∧ List.Forall₂ R xs ys' ∧ R x y := by
  have rev := List.rel_reverse h
  rw [List.reverse_append, List.reverse_singleton, List.singleton_append] at rev
  cases same : ys.reverse with
  | nil => rw [same] at rev; cases rev
  | cons y rest =>
    rw [same] at rev
    cases rev with
    | cons head tail =>
      refine ⟨rest.reverse, y, ?_, ?_, head⟩
      · rw [← List.reverse_reverse ys, same, List.reverse_cons]
      · simpa using List.rel_reverse tail

variable {xs ys : List Expr}

theorem SameHeads.member {slot : Nat} {b : Bool} (same : SameHeads xs ys)
    (h : IndMember slot xs b) :
    IndMember slot ys b := by
  induction h generalizing ys with
  | ind_member_nil => cases same; exact .ind_member_nil _
  | ind_member_snoc entry us p b _ ih =>
    obtain ⟨ys', y, rfl, front, slot', us', vs, eq, rfl⟩ := forall₂_snoc same
    cases eq
    exact .ind_member_snoc _ _ _ _ _ (ih front)

theorem SameHeads.occurs {e : Expr} {b : Bool} (same : SameHeads xs ys) (h : Occurs e xs b) :
    Occurs e ys b := by
  induction h with
  | occurs_leaf e _ leaf => exact .occurs_leaf e _ leaf
  | occurs_const slot us _ b member => exact .occurs_const _ _ _ _ (same.member member)
  | occurs_proj slot i x _ b _ ih => exact .occurs_proj _ _ _ _ _ (ih same)
  | occurs_app _ _ _ _ _ _ _ iha ihb => exact .occurs_app _ _ _ _ _ (iha same) (ihb same)
  | occurs_lam _ _ _ _ _ _ _ iha ihb => exact .occurs_lam _ _ _ _ _ (iha same) (ihb same)
  | occurs_pi _ _ _ _ _ _ _ iha ihb => exact .occurs_pi _ _ _ _ _ (iha same) (ihb same)
  | occurs_let _ _ _ _ _ _ _ _ _ _ iha ihb ihv =>
    exact .occurs_let _ _ _ _ _ _ _ (iha same) (ihb same) (ihv same)

theorem SameHeads.args {args params : List Expr} (same : SameHeads xs ys)
    (h : IndArgs args params xs) : IndArgs args params ys := by
  induction h with
  | ind_args_base => exact .ind_args_base _ _
  | ind_args_snoc _ _ _ _ _ absent ih => exact .ind_args_snoc _ _ _ _ (ih same) (same.occurs absent)

theorem SameHeads.get {i slot : Nat} {us : List Level} (same : SameHeads xs ys)
    (h : Get xs i (.const slot us)) : ∃ vs, Get ys i (.const slot vs) := by
  generalize eq : Expr.const slot us = e at h
  induction h generalizing ys with
  | get_last p x i len =>
    subst eq
    obtain ⟨ys', y, rfl, front, slot', us', vs, eq, rfl⟩ := forall₂_snoc same
    cases eq
    exact ⟨vs, .get_last _ _ _ (by simpa [front.length_eq] using len)⟩
  | get_prev p x tail i before _ ih =>
    obtain ⟨ys', y, rfl, front, _⟩ := forall₂_snoc same
    obtain ⟨vs, found⟩ := ih front eq
    exact ⟨vs, .get_prev _ _ _ _ (by simpa [front.length_eq] using before) found⟩

theorem SameHeads.application {e : Expr} {params : List Expr} {i nidx : Nat} {us : List Level}
    (same : SameHeads xs ys) (h : IndApp e xs i us params nidx) : IndApp e ys i us params nidx := by
  cases h with
  | ind_app =>
    rename_i member spine arguments length
    obtain ⟨vs, member⟩ := same.get member
    exact .ind_app _ _ _ _ _ _ _ _ vs spine member (same.args arguments) length

theorem SameHeads.uniform {e : Expr} {params : List Expr} {us : List Level}
    (same : SameHeads xs ys) (h : Uniform e xs params us) : Uniform e ys params us := by
  induction h with
  | uniform_plain _ _ _ _ absent => exact .uniform_plain _ _ _ _ (same.occurs absent)
  | uniform_target _ _ _ _ i application =>
    exact .uniform_target _ _ _ _ i (same.application application)
  | uniform_app _ _ _ _ _ _ _ iha ihb => exact .uniform_app _ _ _ _ _ (iha same) (ihb same)
  | uniform_lam _ _ _ _ _ _ _ iha ihb => exact .uniform_lam _ _ _ _ _ (iha same) (ihb same)
  | uniform_pi _ _ _ _ _ _ _ iha ihb => exact .uniform_pi _ _ _ _ _ (iha same) (ihb same)
  | uniform_let _ _ _ _ _ _ _ _ _ iha ihv ihb =>
    exact .uniform_let _ _ _ _ _ _ (iha same) (ihv same) (ihb same)
  | uniform_proj _ _ _ _ _ _ _ ih => exact .uniform_proj _ _ _ _ _ _ (ih same)

end VLean.K.Family.Recursive
