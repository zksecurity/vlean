set_option genSizeOf false
set_option genInjectivity false
-- Nested blocks whose rows select between classes of one container with keys that do not
-- match: rigid apartness of the parameters and the "no match" derivations.
inductive ApL (α : Type) : Type where
  | nil : ApL α
  | cons : α → ApL α → ApL α
inductive ApP (α β : Type) : Type where
  | mk : α → β → ApP α β
inductive ApQ (α β : Type) : Type where
  | mk : α → β → ApQ α β
inductive ApW.{u} (α : Type) : Type where
  | mk : α → (PUnit.{u} → True) → ApW α
def ApNat : Type := Nat
-- A parameter equal on the left, constants apart on the right.
inductive ApConsts : Type where
  | mk : ApP ApConsts Nat → ApP ApConsts Bool → ApConsts
-- Apart under a common head: the spine's arguments.
inductive ApSpine : Type where
  | mk : ApL (ApP ApSpine Nat) → ApL (ApP ApSpine Bool) → ApSpine
-- Apart heads of equal argument counts.
inductive ApHeads : Type where
  | mk : ApL (ApP ApHeads Nat) → ApL (ApQ ApHeads Nat) → ApHeads
-- Applications of different argument counts.
inductive ApLengths : Type where
  | mk : ApL (ApP ApLengths Nat) → ApL (ApL ApLengths) → ApLengths
-- Two block members against each other, and a member against a constant.
mutual
inductive ApFv1 : Type where
  | mk : ApP ApFv1 ApFv2 → ApP ApFv2 ApFv1 → ApFv1
inductive ApFv2 : Type where
  | mk : ApFv2
end
inductive ApFvConst : Type where
  | mk : ApP ApFvConst Nat → ApP Nat ApFvConst → ApFvConst
-- A constant against an application.
inductive ApConstApp : Type where
  | mk : ApP (ApL Nat) ApConstApp → ApP Nat ApConstApp → ApConstApp
-- One container at two universe levels.
inductive ApLevels : Type where
  | mk : ApW.{1} ApLevels → ApW.{2} ApLevels → ApLevels
-- A definition that unfolds to an inductive (`AliasPair`).
inductive ApAlias : Type where
  | mk : ApP ApAlias Nat → ApP ApAlias ApNat → ApAlias
