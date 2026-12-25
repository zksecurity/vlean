import Proof.K.History.Locality.Family.Recursive
import Proof.K.History.Locality.Family.Mutual
import Proof.K.History.Locality.Family.Direct

/-! An ordinary family step checked in a context with extra observations about
later slots is also a step in every context that agrees with it on a closed
slice. The slice must contain the slots typed before the block and the block's
entries, so the extra observations concern slots without a type. Closure and
agreement are premises at each of the three contexts in which the step checks
its judgments. -/

set_option autoImplicit false
namespace VLean.K.History.Locality
open Core Core.Families
open Closure (Receives familyKept)

variable {K : Nat → Prop} {roles : Roles} {ann : Nat → Option Nat} {before after target : Context} {b : Block}

/-- The slice of a family step, and its transfer to `target` before the block,
with the types of the formers, and with the types of every entry. -/
structure FamilySlice (K : Nat → Prop) (roles : Roles) (before target : Context) (b : Block) : Prop where
  receives : Receives K before b
  stages : Stages K roles (withColumns before b roles) (withColumns target b roles) b

/-- **Every ordinary family step** replays before a target that agrees on the
slice. The target publishes the same block. -/
theorem familyStep (slice : FamilySlice K roles before target b) (step : FamilyStep roles ann before b after) :
    FamilyStep roles ann target b (published roles target b) := by
  have kept := familyKept step slice.receives
  have receives : Receives K (withColumns before b roles) b := ⟨slice.receives.prior, slice.receives.entries⟩
  have stages := slice.stages
  have only {m : Member} (single : b.members = [m]) := kept m (single ▸ List.mem_singleton_self m)
  cases step with
  | nonrecursive m family indexNames declNames recName types bodies =>
    exact .nonrecursive m (stages.indexed receives (only family.single) family)
      indexNames declNames recName types bodies
  | recursive m family indexNames declNames recName types bodies =>
    exact .recursive m (stages.recursive receives (only family.single) family)
      indexNames declNames recName types bodies
  | «mutual» layout family indexNames declNames recNames types bodies =>
    exact .mutual layout (stages.mutual receives kept family) indexNames declNames recNames types bodies
  | empty m family indexNames declNames recName types =>
    exact .empty m (stages.empty (only family.single) family) indexNames declNames recName types
  | direct m family indexNames declNames recName types =>
    exact .direct m (stages.direct receives (only family.single) family) indexNames declNames recName types
  | directRecursive m family indexNames declNames recName types =>
    exact .directRecursive m (stages.directRecursive receives (only family.single) family)
      indexNames declNames recName types

end VLean.K.History.Locality
