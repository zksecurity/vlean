set_option genSizeOf false

inductive Rose (α : Type u) where
  | leaf (value : α)
  | node (children : List (Rose α))

inductive ArrayRose where
  | node (children : Array ArrayRose)

inductive Layers where
  | node (children : List (List Layers))

inductive Repeated where
  | node (left right : List Repeated)

inductive NestedVector (α : Type u) : Nat → Type u where
  | nil : NestedVector α Nat.zero
  | cons (a : α) (n : Nat) (rest : NestedVector α n) : NestedVector α (Nat.succ n)

inductive RankedRose where
  | node (n : Nat) (children : NestedVector RankedRose n)

mutual
  inductive LeftContainer (α : Type u) where
    | node (next : RightContainer α)
  inductive RightContainer (α : Type u) where
    | leaf (value : α)
    | node (next : LeftContainer α)
end

mutual
  inductive LeftNested where
    | node (children : LeftContainer RightNested)
  inductive RightNested where
    | node (children : List LeftNested)
end

inductive ReflexiveRose where
  | node (children : Nat → List ReflexiveRose)

inductive PropContainer (p : Prop) : Prop where
  | intro (proof : p)

inductive NestedProp : Prop where
  | intro (proof : PropContainer NestedProp)

inductive TwoParameters (A : Type u) (B : Type v) : Type (max u v) where
  | node (children : Prod (TwoParameters A B) A) (value : B)

axiom Element : Type

inductive NestedAxiom where
  | node (children : Prod Element NestedAxiom)
