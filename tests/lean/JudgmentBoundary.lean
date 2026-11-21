theorem judgmentSeed (p : Prop) : Nonempty Prop := Nonempty.intro p

set_option inductive.autoPromoteIndices false in
inductive JudgmentIndex (A : Type u) : A → Prop where
  | intro (a : A) : JudgmentIndex A a
