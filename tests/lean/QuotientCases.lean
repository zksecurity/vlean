import Init

theorem quotIndMajor (a : Nat) :
    Quot.ind (β := fun _ : Quot (fun _ _ : Nat => True) => True)
      (fun _ => True.intro) (Quot.mk _ a) = True.intro :=
  Eq.refl True.intro

axiom wrongQuot.{u} (α : Sort u) (r : α → α → Prop) : Prop

def wrappedQuot (a : Nat) : Quot (fun _ _ : Nat => True) := Quot.mk _ a

theorem quotLiftTail (a b c : Nat) :
    Quot.lift (r := fun _ _ : Nat => True) (fun _ x _ : Nat => x)
      (fun _ _ _ => rfl) (wrappedQuot a) b c = b := Eq.refl b
