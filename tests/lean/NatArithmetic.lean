theorem literalBeqTrue : Nat.beq 900001 900001 = true := rfl
theorem literalBeqFalse : Nat.beq 900001 900003 = false := rfl
theorem literalSub : Nat.sub 900003 420001 = 480002 := rfl
theorem literalMul : Nat.mul 900003 900001 = 810003600003 := rfl
theorem literalDiv : Nat.div 560002100002 700001 = 800001 := rfl
theorem literalMod : Nat.mod 560002100002 700001 = 600001 := rfl
theorem literalSubTrunc : Nat.sub 420001 900003 = 0 := rfl
theorem literalGcd : Nat.gcd 1800018 2700027 = 900009 := rfl
