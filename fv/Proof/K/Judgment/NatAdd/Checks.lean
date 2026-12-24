import Proof.K.Judgment.NatAdd

/-! Run this module directly to check the generated candidate key and
controls that change one dependency of the AIR 161 or AIR 224 proof. -/

set_option autoImplicit false
namespace VLean.K.Judgment.NatAdd
open Swirl

private def edit (key : OracleCircuit) (id : Nat) (changeAir : Air → Air) : OracleCircuit :=
  { key with circuit := { key.circuit with
      airs := key.circuit.airs.map fun a => if a.id == id then changeAir a else a } }

private def redirect (key : OracleCircuit) (id register : Nat) : OracleCircuit :=
  edit key id fun a => { a with
    interactions := a.interactions.modify register fun it => { it with bus := 0 } }

private def eraseZero (key : OracleCircuit) (id : Nat) (poly : Swirl.Expr) : OracleCircuit :=
  edit key id fun a => { a with zeros := a.zeros.erase poly }

private def controls (key : OracleCircuit) : List (String × Bool) :=
  [
    ("AIR 161 closed subject", !checkRow (eraseZero key 161 (.mul (.cur 0) (.cur 84)))),
    ("AIR 161 optional argument gate", !checkRow (eraseZero key 161
      (.sub (.mul (.cur 0) (.add (.lit 1) (.mul (.cur 137) (.lit (-1))))) (.cur 139)))),
    ("AIR 161 optional literal rank split", !checkRow (redirect key 161 34)),
    ("AIR 161 ConstType rank split", !checkRow (redirect key 161 20)),
    ("AIR 161 signed Nat.add address", !checkRow (edit key 161 fun a => { a with
      interactions := a.interactions.modify 18 fun it => { it with
        message := it.message.modify 1 fun _ => .param 946 } })),
    ("AIR 161 NatBounded", !checkRow (redirect key 161 17)),
    ("AIR 161 maximum length", !checkRow (redirect key 161 42)),
    ("AIR 161 final carry", !checkRow (edit key 161 fun a => { a with
      interactions := a.interactions.modify 43 fun it => { it with
        message := it.message.modify 4 fun _ => .lit 1 } })),
    ("AIR 161 Red provider", !checkRow (redirect key 161 44)),
    ("AIR 224 empty provider", !checkChain (redirect key 224 3)),
    ("AIR 224 successor provider", !checkChain (redirect key 224 35)),
    ("AIR 224 recursive prefix", !checkChain (redirect key 224 19)),
    ("AIR 224 prefix range", !checkChain (redirect key 224 15)),
    ("AIR 224 digit request", !checkChain (redirect key 224 24)),
    ("AIR 224 carry equation", !checkChain (eraseZero key 224 (.mul (.cur 1) carryEquation))),
    ("bus 96 requester multiplicity", !checkChain (edit key 161 fun a => { a with
      interactions := a.interactions.modify 43 fun it => { it with count := .cur 166 } }))
  ]

def checkConcrete : IO Unit := do
  let some key := Generated.decodeCheckedKernel Generated.candidateSlots
    | throw (IO.userError "K candidate slot decoding failed")
  unless checkInventory key && JudgmentRouting.checkInventory key &&
      Ranks.checkProviderInventory key && Expressions.checkInventory key &&
      Arrays.checkInventory key && Literals.checkInventory key &&
      Literals.Bounded.checkInventory key && ClosedExpr.checkCommitInventory key do
    throw (IO.userError "K Nat.add candidate inventory changed")
  for (label, rejected) in controls key do
    unless rejected do
      throw (IO.userError s!"Nat.add inventory accepted mutation {label}")
  IO.println s!"Matched AIRs 161 and 224 in the K candidate key and rejected {(controls key).length} mutations"

#eval checkConcrete

end VLean.K.Judgment.NatAdd
