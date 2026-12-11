set_option genSizeOf false
set_option genInjectivity false
set_option autoImplicit false

-- Nested blocks for the nested public producer's rules no other input reaches.

-- A one-constructor member with an index (`tables-skip-index`).
inductive IdxRose : Unit → Type where
  | mk : List (IdxRose ()) → IdxRose ()

-- An `optParam` field (the annotation reading of the iota equation). The producer declines it
-- (`streamTyped`, an `InferAt` sort conclusion), so no producer test reads it yet.
inductive OptRose : Type where
  | mk : optParam Unit () → List OptRose → OptRose

-- A field typed by an earlier field (`classOfMotiveVar`'s miss).
inductive DepRose : Type 1 where
  | mk (α : Type) (a : α) (children : List DepRose) : DepRose

-- A parameter typed by an earlier parameter (`minorsOf`'s `mot ≥ q`).
inductive ParRose (α : Type) (x : α) : Type where
  | mk : List (ParRose α x) → ParRose α x

-- A direct recursive field beside a nested one (the walk's `site-fvar`: a field typed by a
-- member's hole).
inductive DirRose : Type where
  | node : DirRose → List DirRose → DirRose

-- A nested occurrence in a container without constructors (the walk's `container-res-empty`).
inductive NoCtors (α : Type) : Type

inductive VoidRose : Type where
  | mk : NoCtors VoidRose → VoidRose
