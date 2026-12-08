/- The Decidable block, Decidable.decide and dite agree with the reserved records when the history
names the Bool, Bool.Reflects, Decidable, Not, Bool.casesOn and reflects_decide slots. -/
import Proof.TermAdmission.DiteWitness

set_option autoImplicit false
namespace VLean.TermAdmission.DecidableExactness
open Core Core.Admission Core.Families

private def nm (s : String) : ConLeche.Name := .str .anonymous s
/-- A history naming exactly the constants these declarations mention. -/
def hist : Reserved.History := fun i =>
  if i = 15 then some ConLeche.boolName
  else if i = 159 then some (ConLeche.boolName.str "Reflects")
  else if i = 162 then some (nm "Decidable")
  else if i = 163 then some ((nm "Decidable").str "intro")
  else if i = 164 then some ((nm "Decidable").str "rec")
  else if i = 165 then some ((nm "Decidable").str "decide")
  else if i = 168 then some (nm "Not")
  else if i = 170 then some ((nm "Bool").str "casesOn")
  else if i = 171 then some ((nm "Decidable").str "reflects_decide")
  else none
theorem blockExact : Reserved.blockMatches hist DecidableClass.block = true := by decide
theorem decideExact : Reserved.pointMatches hist DecidableClass.projPoint = true := by decide
theorem diteExact : Reserved.pointMatches hist (DiteWitness.ditePoint 170 168 171) = true := by decide

end VLean.TermAdmission.DecidableExactness
