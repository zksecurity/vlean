import Counterexample

theorem firstRule (f : Nat → W T Nat) :
    T.rec_1 (motive_1 := fun _ => Nat) (motive_2 := fun _ => Nat)
      (motive_3 := fun _ => Nat) (fun _ _ _ _ => Nat.zero)
      (fun _ _ => Nat.succ Nat.zero) (fun _ _ => Nat.zero) (W.mk f)
      = Nat.succ Nat.zero := rfl

theorem secondRule (f : N → W T N) :
    T.rec_2 (motive_1 := fun _ => Nat) (motive_2 := fun _ => Nat)
      (motive_3 := fun _ => Nat) (fun _ _ _ _ => Nat.zero)
      (fun _ _ => Nat.succ Nat.zero) (fun _ _ => Nat.zero) (W.mk f)
      = Nat.zero := rfl
