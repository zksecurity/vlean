set_option genSizeOf false in
inductive DefaultNat where
  | mk (n : Nat := 0)

set_option genSizeOf false in
inductive NatListField where
  | mk (values : List Nat)

opaque outParamX (α : Type) : Type := α

inductive DirectWrapped : Type where
  | mk : outParamX Prop → DirectWrapped

inductive IndexedWrapped : outParamX Prop → Type where
  | mk : (x : outParamX Prop) → IndexedWrapped x

inductive EmptyWrapper (α : Type) : Type

def Nat.addX (_ _ : Nat) : Nat := 0
