mutual
  inductive LeftTree where
    | leaf : LeftTree
    | branch : (Nat → RightTree) → LeftTree
  inductive RightTree where
    | branch : LeftTree → RightTree
end

inductive SmallChoice : Prop where
  | left : SmallChoice
  | right : SmallChoice

def eliminateEmpty : (motive : Empty → Sort u) → (x : Empty) → motive x := @Empty.rec

inductive Chain : Type u where
  | start : Chain
  | left : Chain → Chain
  | right : Chain → Chain

inductive PropCycle : Prop where
  | step : PropCycle → PropCycle

structure NatBox where
  value : Nat

structure UniverseBox : Type (u + 1) where
  carrier : Type u

inductive IndexedField (A : Type u) : A → Prop where
  | intro (a : A) : IndexedField A a

inductive BranchPair (A : Type u) where
  | node (tag : A) (left : BranchPair A) (right : A → BranchPair A) : BranchPair A

inductive FamilyEmpty (A : Type u) : A → Type u

inductive VecLike (A : Type u) : Nat → Type u where
  | nil : VecLike A Nat.zero
  | cons (n : Nat) : A → VecLike A n → VecLike A (Nat.succ n)

mutual
  inductive LeftIndex (A : Type u) : A → Type u where
    | start (a : A) : LeftIndex A a
    | step (a : A) : RightIndex A → LeftIndex A a
  inductive RightIndex (A : Type u) : Type u where
    | step (a : A) : LeftIndex A a → RightIndex A
end

mutual
  inductive LeftProp : Prop where
    | step : RightProp → LeftProp
  inductive RightProp : Prop where
    | step : LeftProp → RightProp
end
