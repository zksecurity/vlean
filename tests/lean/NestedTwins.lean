set_option genSizeOf false

inductive Rose (α : Type u) where
  | leaf (value : α)
  | node (children : List (Rose α))

-- Two nested blocks of the same shape: each needs an auxiliary family of its own.
inductive TwinA where
  | leaf
  | node (children : List TwinA)

inductive TwinB where
  | leaf
  | node (children : List TwinB)

-- `List TwinA` is not a nested occurrence of `Outer`; `List Outer` is.
inductive Outer where
  | node (children : List TwinA) (more : List Outer)

-- Nesting through a container that is itself a nested type of the same batch.
inductive UsesRose where
  | node (r : Rose UsesRose)
