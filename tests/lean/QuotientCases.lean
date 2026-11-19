import Init

theorem quotIndMajor (a : Nat) :
    Quot.ind (β := fun _ : Quot (fun _ _ : Nat => True) => True)
      (fun _ => True.intro) (Quot.mk _ a) = True.intro :=
  Eq.refl True.intro

axiom wrongQuot.{u} (α : Sort u) (r : α → α → Prop) : Prop
