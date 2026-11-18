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

-- Specializing `LevelBox` makes the kernel's `instantiate_lparams` simplify `max` and `imax`
-- (`docs/rules.md` section 3.10): numerals, equal levels, zero arguments, absorption on both
-- sides, equal bases with different offsets, and `imax` with a nonzero or zero right argument.
inductive LevelBox (α : Sort u) (β : Sort v) : Sort (max (max 1 (max u v)) (imax u v)) where
  | mk (a : α) (b : β)

inductive LevelZero : Type where
  | node (c : LevelBox True LevelZero)

inductive LevelSame : Type w where
  | node (c : LevelBox LevelSame LevelSame)

inductive LevelUnit : Type where
  | node (c : LevelBox LevelUnit True)

inductive LevelAbsorb (γ : Sort w) : Sort (max 1 w) where
  | node (c : LevelBox γ (LevelAbsorb γ))

inductive LevelOffset : Type (w + 1) where
  | node (c : LevelBox PUnit.{w + 1} LevelOffset)

inductive LevelZeroMax : Type w where
  | node (c : LevelBox True LevelZeroMax)

inductive LevelZeroRight : Type w where
  | node (c : LevelBox LevelZeroRight True)

-- Iota reduction through a nested recursor (`Rose.rec`) and an auxiliary one (`Rose.rec_1`).
noncomputable def Rose.isLeaf {α : Type u} (r : Rose α) : Bool :=
  Rose.rec (motive_1 := fun _ => Bool) (motive_2 := fun _ => Bool)
    (fun _ => true) (fun _ _ => false) true (fun _ _ _ _ => false) r

noncomputable def Rose.isBare {α : Type u} (r : Rose α) : Bool :=
  Rose.rec (motive_1 := fun _ => Bool) (motive_2 := fun _ => Bool)
    (fun _ => false) (fun _ ih => ih) true (fun _ _ _ _ => false) r

theorem Rose.leaf_isLeaf {α : Type u} (a : α) : (Rose.leaf a).isLeaf = true := rfl

theorem Rose.node_nil_isBare {α : Type u} : (Rose.node ([] : List (Rose α))).isBare = true := rfl

structure Wrap (F : Type → Type) where
  val : F Nat

-- Application sites that are not nested occurrences: `Wrap (Prod Nat)` and `List Nat` have
-- block-free parameters, `Prod Nat` lacks a parameter, and `F Nat` has a variable head. The
-- `Subtype` predicate is a lambda inside a constructor field.
inductive SiteRose (F : Type → Type) where
  | node (w : Wrap (Prod Nat)) (x : F Nat) (tags : List Nat) (children : List (SiteRose F))
    (p : Subtype (fun n : Nat => n = n))

-- A `let` around a nested occurrence, kept in the recursor's minor premise.
inductive LetRose where
  | node (children : let T := List LetRose; T)

-- A container whose constructor has a lambda and a `let` that its universe instantiation
-- walks when it is specialized.
inductive SpecialBox (α : Type u) where
  | mk (val : α) (p : Subtype (fun _ : Nat => PUnit.{u+1} = PUnit.{u+1})) (q : let T := α; T)

inductive SpecialRose where
  | node (c : SpecialBox SpecialRose)
