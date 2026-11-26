opaque NestedNameSource (α : Type) : Type := α

inductive NestedNameField where
  | mk : NestedNameSource Prop → NestedNameField

def Allowed._nested.value : Prop := True
