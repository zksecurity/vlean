
inductive MetadataUnit : Type where
  | mk

opaque metadataValue : MetadataUnit := .mk

inductive MetadataField : Type where
  | mk : outParam Nat → MetadataField
