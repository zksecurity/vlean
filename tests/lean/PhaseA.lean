prelude
axiom baseP : Prop
axiom baseProof : baseP
noncomputable def polyId.{u} (A : Sort u) (a : A) : A := a
noncomputable def deltaId (A : Prop) (a : A) : A := polyId A a
noncomputable def letId (A : Prop) (a : A) : A := let x : A := a; x
theorem idProof : ∀ (A : Prop), A → A := fun A a => a
theorem useAxiom : baseP := baseProof
noncomputable def propAlias : Type := Prop
noncomputable def throughDelta : propAlias := baseP
noncomputable def throughLet : (let T : Type := Prop; T) := baseP
