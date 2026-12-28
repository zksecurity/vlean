import Proof.K.Nested.Replace.Inventory

set_option autoImplicit false
namespace VLean.K.Nested.Replace
open Swirl
open LevelNorm (on eq need)
local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit

private def modifyAir (key : OracleCircuit) (f : Air → Air) : OracleCircuit :=
  { key with circuit := { key.circuit with airs := key.circuit.airs.map fun a =>
      if a.id == 239 then (f a) else a } }

private def dropZero (key : OracleCircuit) (zero : Swirl.Expr) : OracleCircuit :=
  modifyAir key fun a => { a with zeros := a.zeros.erase zero }

private def dropRead (key : OracleCircuit) (read : Interaction) : OracleCircuit :=
  modifyAir key fun a => { a with interactions := a.interactions.erase read }

def checkConcrete (key : OracleCircuit) : IO Unit := do
  unless checkPh key && checkApps key && checkConst key do
    throw (IO.userError s!"K replacement layout mismatch: {checkPh key}, {checkApps key}, {checkConst key}")
  if checkPh (dropZero key (eq 22 118 (.add (c 83) (c 107)))) then
    throw (IO.userError "NpPhApp accepted a missing placeholder index constraint")
  if checkApps (dropRead key (need 28 197 [c 141, c 135, c 157])) then
    throw (IO.userError "NpRepApps accepted a missing first-member prefix request")
  if checkConst (dropRead key (need 48 8 [c 125, c 155, c 139])) then
    throw (IO.userError "NpRepConst accepted a missing hole lookup")
  IO.println "Matched 7 NpPhApp, 16 NpRepApps and 13 NpRepConst providers in candidateCircuit"
  IO.println "Rejected the three removed constraints or requests"

end VLean.K.Nested.Replace
