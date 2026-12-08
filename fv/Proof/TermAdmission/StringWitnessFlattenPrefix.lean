/- Admit the exact List.flatten declarations in the UTF-8 history. -/
import Proof.TermAdmission.StringWitnessStoragePrefix
import Proof.TermAdmission.StringWitnessFlatten

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000
namespace VLean.TermAdmission.StringWitnessFlattenPrefix
open Core Core.Admission Core.Families
open Core.Families.Example.Natural (L)
open StringWitnessStoragePrefix (toBytePrior toByteContext reachesToByte)
open scoped StringWitnessNatPrefix StringWitnessFinPrefix StringWitnessListPrefix StringWitnessListAppendPrefix

abbrev matchPrior := .point StringWitnessFlattenMatch.point :: toBytePrior
abbrev matchContext := publishPoint toByteContext StringWitnessFlattenMatch.point
abbrev helperPrior := .point StringWitnessFlatten.helper :: matchPrior
abbrev helperContext := publishPoint matchContext StringWitnessFlatten.helper
abbrev flattenPrior := .point StringWitnessFlatten.topPoint :: helperPrior
abbrev flattenContext := publishPoint helperContext StringWitnessFlatten.topPoint

scoped macro "readWitnessListUnit" : tactic => `(tactic|
  (have u := (NatBeqUnit.unitSlots NatAddWitness.brecContext).ty
   have x := (NatBeqUnit.unitSlots NatAddWitness.brecContext).unit
   exact ⟨by readWitnessListMatch,by keepWitnessRead,by keepWitnessRead⟩))

theorem reachesMatch : Admits matchPrior matchContext := by
  witnessPoint reachesToByte (StringWitnessFlattenMatch.step (by readWitnessListUnit))
theorem reachesHelper : Admits helperPrior helperContext := by
  have ap : StringWitnessListAppendPrefix.appendContext.1.constType 367 1 (StringListFun.topType true) 0 :=
    .inr ⟨rfl,rfl,rfl⟩
  have s : StringWitnessFlatten.Slots matchContext :=
    ⟨by readWitnessListUnit,by readWitnessListRows,by readWitnessListProd,.inr ⟨rfl,rfl,rfl⟩,
      rfl,rfl,by keepWitnessRead⟩
  witnessPoint reachesMatch (StringWitnessFlatten.helperStep s)
theorem reachesFlatten : Admits flattenPrior flattenContext := by
  have bc := StringWitnessListAppendPrefix.brecTy
  have s : StringWitnessFlatten.TopSlots helperContext :=
    ⟨by readWitnessListUnit,by keepWitnessRead,.inr ⟨rfl,rfl,rfl⟩,rfl,rfl⟩
  witnessPoint reachesHelper (StringWitnessFlatten.topStep s)

theorem flattenName : canonical flattenPrior 395 = some StringWitnessFlatten.name := by decide

end VLean.TermAdmission.StringWitnessFlattenPrefix
