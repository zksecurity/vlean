set_option genSizeOf false in
inductive LiteralIndex : Nat → Type where
  | zero : LiteralIndex 0
  | carry : LiteralIndex 16777216
  | large : LiteralIndex 1054321843756729394871090564765412538967380996238473162361022334156671911823450908310108273645553481556657944481829290684475583677994281592141555644828194564059

set_option genSizeOf false in
inductive StringIndex : String → Type where
  | empty : StringIndex ""
  | international : StringIndex "Lean Δ λ 漢字 😀 0123456789"

def computedLiteralIndex : LiteralIndex (Nat.add 16777215 1) := LiteralIndex.carry

def literalZeroIndex : LiteralIndex Nat.zero := LiteralIndex.zero
def literalSuccessorIndex : LiteralIndex (Nat.succ 16777215) := LiteralIndex.carry

theorem literalBleTrue : Nat.ble (Nat.succ 55296) 4294967296 = true := rfl
theorem literalBleFalse : Nat.ble 16777216 16777215 = false := rfl

theorem literalPower : Nat.pow 2 32 = 4294967296 := rfl

theorem literalBleEqual : Nat.ble 16777216 16777216 = true := rfl
