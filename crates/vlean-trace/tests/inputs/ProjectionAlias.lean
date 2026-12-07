def ProjectionUniverse := Type
structure AliasedStructure : ProjectionUniverse where
  x : Nat
  y : Nat
def aliasedProjection (s : AliasedStructure) : Nat := s.x
