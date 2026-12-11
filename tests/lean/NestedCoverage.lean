set_option genSizeOf false
set_option genInjectivity false
set_option autoImplicit false

-- Nested blocks that reproduce, in small, the two ways real library blocks (`Lean.Json`,
-- `Lean.Doc.Block`, `Std`'s `MRefinePat`, …) were declined by the producer.

-- A constructor with 40 fields before its nested occurrence: the recursor type and the generated
-- rule nest deeper than the search's former fixed inference fuel (32 levels).
inductive DeepRose : Type where
  | node : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → List DeepRose → DeepRose

-- Families indexed by a string and by a natural.
inductive StrTag : String → Type where
  | tag : StrTag "ab"

inductive NatTag : Nat → Type where
  | tag : NatTag 3

-- A string literal in a constructor type, as an elaborated syntax kind name is: its typing reads
-- the string support constants (`StringSlots`).
inductive StrRose : Type where
  | node : StrTag "ab" → List StrRose → StrRose

-- A natural literal in a constructor type: its typing reads `NatSlots` and `NatBounded`.
inductive NatRose : Type where
  | node : NatTag 3 → List NatRose → NatRose
