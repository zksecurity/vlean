/- Nat.decLe._proof_1, Nat.decLe, Nat.decLt and Nat.ctorIdx agree with the reserved records when the
history names the constants they mention. -/
import Proof.TermAdmission.NatDecWitness

set_option autoImplicit false
namespace VLean.TermAdmission.NatDecExactness
open Core Core.Admission Core.Families

private def nm (s : String) : ConLeche.Name := .str .anonymous s

/-- A history naming exactly the constants these declarations mention, with Nat.ble at 21. -/
def hist : Reserved.History := fun i =>
  if i = 0 then some ConLeche.natName
  else if i = 2 then some ConLeche.natSuccName
  else if i = 11 then some (ConLeche.natName.str "casesOn")
  else if i = 15 then some ConLeche.boolName
  else if i = 21 then some ConLeche.natBleName
  else if i = 65 then some (ConLeche.natName.str "le")
  else if i = 70 then some (ConLeche.natName.str "lt")
  else if i = 71 then some (nm "LE")
  else if i = 74 then some ((nm "LE").str "le")
  else if i = 75 then some (nm "instLENat")
  else if i = 76 then some (nm "LT")
  else if i = 79 then some ((nm "LT").str "lt")
  else if i = 80 then some (nm "instLTNat")
  else if i = 159 then some (ConLeche.boolName.str "Reflects")
  else if i = 162 then some (nm "Decidable")
  else if i = 163 then some ((nm "Decidable").str "intro")
  else if i = 176 then some NatDec.thmName
  else if i = 177 then some NatDec.decLeName
  else none

theorem ctorIdxExact : Reserved.pointMatches hist NatDec.ctorIdxPoint = true := by decide
theorem thmExact : Reserved.pointMatches hist (NatDec.thmPoint 21) = true := by decide
theorem decLeExact : Reserved.pointMatches hist (NatDec.decLePoint 21) = true := by decide
theorem decLtExact : Reserved.pointMatches hist NatDec.decLtPoint = true := by decide

end VLean.TermAdmission.NatDecExactness
