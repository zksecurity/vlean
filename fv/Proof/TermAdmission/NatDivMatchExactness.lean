/- Nat.div.go.match_1 agrees with the reserved record when the history names the constants it mentions. -/
import Proof.TermAdmission.NatDivMatch

set_option autoImplicit false
namespace VLean.TermAdmission.NatDivMatchExactness
open Core Core.Admission Core.Families

private def nm (s : String) : ConLeche.Name := .str .anonymous s

def hist : Reserved.History := fun i =>
  if i = 0 then some ConLeche.natName
  else if i = 1 then some (ConLeche.natName.str "zero")
  else if i = 2 then some ConLeche.natSuccName
  else if i = 11 then some (ConLeche.natName.str "casesOn")
  else if i = 65 then some (ConLeche.natName.str "le")
  else if i = 66 then some ((ConLeche.natName.str "le").str "refl")
  else if i = 67 then some ((ConLeche.natName.str "le").str "step")
  else if i = 69 then some ((ConLeche.natName.str "le").str "casesOn")
  else if i = 79 then some ((nm "LT").str "lt")
  else if i = 80 then some (nm "instLTNat")
  else if i = 153 then some (nm "False")
  else if i = 156 then some ((nm "False").str "elim")
  else if i = 170 then some (nm "Eq")
  else if i = 171 then some ((nm "Eq").str "refl")
  else if i = 173 then some (nm "HEq")
  else if i = 174 then some ((nm "HEq").str "refl")
  else if i = 179 then some (ConLeche.natName.str "ctorIdx")
  else if i = 192 then some (nm "noConfusion_of_Nat")
  else none

theorem matchExact : Reserved.pointMatches hist NatDivMatch.matchPoint = true := by decide

end VLean.TermAdmission.NatDivMatchExactness
