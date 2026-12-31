/-! Theorems on different standard axioms, which rest on each other: `top` on `left` and `right`,
and both of these on `shared`. -/

theorem shared (p : Prop) (h : p) : p = True :=
  propext ⟨fun _ => trivial, fun _ => h⟩

theorem left (p q : Prop) (h : p) (k : q) : p = q :=
  (shared p h).trans (shared q k).symm

def twice (n : Nat) : Nat := n + n

theorem right (p : Prop) (h : p) (n : Nat) : (p = True) ∧ twice n = n + n :=
  ⟨shared p h, rfl⟩

theorem top (p q : Prop) (h : p) (k : q) (n : Nat) : p = q ∧ twice n = n + n :=
  ⟨left p q h k, (right p h n).2⟩

theorem chosen (p : Prop) (h : Nonempty (PLift p)) : p :=
  (Classical.choice h).down

theorem quotient (r : Nat → Nat → Prop) (a b : Nat) (h : r a b) : Quot.mk r a = Quot.mk r b :=
  Quot.sound h

theorem plain (p : Prop) (h : p) : p := h
