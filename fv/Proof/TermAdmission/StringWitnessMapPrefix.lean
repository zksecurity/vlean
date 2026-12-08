/- Admit the exact List.map declarations after flatten and the byte fold. -/
import Proof.TermAdmission.StringWitnessFlattenPrefix
import Proof.TermAdmission.StringWitnessListMap

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000
namespace VLean.TermAdmission.StringWitnessMapPrefix
open Core Core.Admission Core.Families
open StringWitnessFlattenPrefix (flattenPrior flattenContext reachesFlatten)
open scoped StringWitnessNatPrefix StringWitnessFinPrefix StringWitnessListPrefix StringWitnessListAppendPrefix

abbrev matchPrior := .point StringListPlain.matchPoint :: flattenPrior
abbrev matchContext := publishPoint flattenContext StringListPlain.matchPoint
abbrev helperPrior := .point StringListMap.mapFPoint :: matchPrior
abbrev helperContext := publishPoint matchContext StringListMap.mapFPoint
abbrev mapPrior := .point StringListMap.mapPoint :: helperPrior
abbrev mapContext := publishPoint helperContext StringListMap.mapPoint

local macro "readPlain" : tactic => `(tactic|
  (have u := (NatBeqUnit.unitSlots NatAddWitness.brecContext).ty
   have x := (NatBeqUnit.unitSlots NatAddWitness.brecContext).unit
   exact ⟨by readWitnessListMatch,⟨by keepWitnessRead,by keepWitnessRead⟩⟩))

theorem reachesMatch : Admits matchPrior matchContext := by
  witnessPoint reachesFlatten (StringListPlain.matchStep (by readPlain))

theorem reachesHelper : Admits helperPrior helperContext := by
  have s : StringListMap.FunSlots matchContext :=
    ⟨by readPlain,StringListPlain.matchAfter _,by readWitnessListRows,by readWitnessListProd,rfl,rfl⟩
  witnessPoint reachesMatch (StringListMap.mapFStep s)

theorem reachesMap : Admits mapPrior mapContext := by
  have bc := StringWitnessListAppendPrefix.brecTy
  have s : StringListMap.TopSlots helperContext :=
    ⟨by readWitnessListMatch,StringListMap.mapFAfter _,by keepWitnessRead,rfl,rfl⟩
  witnessPoint reachesHelper (StringListMap.mapStep s)

end VLean.TermAdmission.StringWitnessMapPrefix
