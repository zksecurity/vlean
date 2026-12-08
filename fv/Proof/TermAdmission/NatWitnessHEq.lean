import Proof.TermAdmission.HEqReplayShape

set_option autoImplicit false
namespace VLean.TermAdmission.NatWitnessHEq
open Core Core.Admission Core.Families
open ReservedHEqShape

/-- The relocated HEq former, constructor, and recursor occupy slots 173–175. -/
def ctor : Constructor :=
  ⟨⟨174,heqReflName,reflTypeAt 173⟩,0,reflRhsAt 173 174⟩

def member : Member :=
  ⟨⟨173,heqName,formerTypeAt⟩,2,[ctor],⟨175,heqName.str "rec",recTypeAt 173 174⟩,true⟩

def block : Block := ⟨1,2,[member],false,true⟩

/-- Authentication checks the exact generated HEq identity at the relocated slots. -/
theorem generatedIdentity : Reserved.blockMatches (canonical []) block = true := by decide

theorem pinnedSourceRecord :
    Reserved.NatData.families.lookup heqName =
      some ⟨[heqLevel],2,(heqName,formerC),[(heqReflName,reflC)]⟩ :=
  heqFamilyRecord

end VLean.TermAdmission.NatWitnessHEq
