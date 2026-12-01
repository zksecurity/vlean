set_option genSizeOf false
set_option genInjectivity false
-- Two public nested blocks whose auxiliary blocks are isomorphic.
inductive ShJ (α : Type) : Type where
  | mk : α → ShJ α
inductive ShT1 : Type where
  | base : ShT1
  | nest : ShJ ShT1 → ShT1
inductive ShT2 : Type where
  | base : ShT2
  | nest : ShJ ShT2 → ShT2
