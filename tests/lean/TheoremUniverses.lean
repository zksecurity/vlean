prelude

axiom Object.{u} : Type u
axiom Predicate.{u} (A : Type u) : Prop
noncomputable abbrev Statement.{u} : Prop := Predicate.{u} Object.{u}
axiom witness.{u} : Statement.{u}

theorem reversed.{u,v} : Statement.{max u v} := witness.{max v u}
theorem usesReversed.{u,v} : Statement.{max u v} := reversed.{u,v}
noncomputable def fixedBody.{u,v} : Statement.{max u v} := witness.{max v u}
