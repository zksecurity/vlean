protected def Nat.powX (m : @& Nat) : (@& Nat) → Nat
  | 0      => 1
  | succ n => Nat.mul (Nat.powX m n) m

theorem powGuard :
    Nat.powX (nat_lit 2) (nat_lit 4294967296) = Nat.powX (nat_lit 2) (Nat.succ (nat_lit 4294967295)) :=
  rfl
