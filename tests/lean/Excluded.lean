import Init
axiom litF : Nat → Nat
noncomputable def wrappedNat : Nat := litF 7
axiom litP : Nat → Prop
axiom litWitness : litP (litF 7)
theorem hiddenLiteral : litP wrappedNat := litWitness
