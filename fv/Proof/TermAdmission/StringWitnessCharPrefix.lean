/- The admitted character record, before its exported Nat conversion. -/
import Proof.TermAdmission.StringWitnessUIntPrefix
import Proof.TermAdmission.NatWitnessValidChar

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000
namespace VLean.TermAdmission.StringWitnessCharPrefix
open Core Core.Admission Core.Families
open Core.Families.Example.Natural (L)
open StringWitnessUIntPrefix (sizeContext sizePrior reachesSize readU32Nat readU32)
open scoped StringWitnessNatPrefix StringWitnessFinPrefix
open NatWitnessValidChar (natPoint u32Point natStep u32Step)

abbrev andPrior := .family NatWitnessAnd.block :: sizePrior
abbrev andContext := published (Reserved.roles (canonical sizePrior)) sizeContext NatWitnessAnd.block
abbrev orPrior := .family NatWitnessOr.block :: andPrior
abbrev orContext := published (Reserved.roles (canonical andPrior)) andContext NatWitnessOr.block
abbrev validNatPrior := .point natPoint :: orPrior
abbrev validNatContext := publishPoint orContext natPoint
abbrev validUIntPrior := .point u32Point :: validNatPrior
abbrev validUIntContext := publishPoint validNatContext u32Point
abbrev charPrior := .family (WitnessStringFamilies.block true) :: validUIntPrior
abbrev charContext := published (Reserved.roles (canonical validUIntPrior))
  validUIntContext (WitnessStringFamilies.block true)

theorem reachesAnd : Admits andPrior andContext := by
  witnessFamily reachesSize (NatWitnessAnd.familyStep _ _)
theorem reachesOr : Admits orPrior orContext := by
  witnessFamily reachesAnd (NatWitnessOr.familyStep _ _)
theorem reachesValidNat : Admits validNatPrior validNatContext := by
  have n : NatAddWitnessCases.NatSlots orContext := by readWitnessNat
  have facts : Core.NatSlots orContext.1 := ⟨⟨1,0,_,rfl,n.zero⟩,⟨2,0,_,rfl,n.succ⟩⟩
  have a : andContext.1.constType 334 0 NatWitnessAnd.formerType 0 := .inr ⟨_,.head _,rfl,rfl,rfl⟩
  have o : orContext.1.constType 337 0 NatWitnessOr.formerType 0 := .inr ⟨_,.head _,rfl,rfl,rfl⟩
  have s : NatWitnessValidChar.NatSlots orContext :=
    ⟨by readWitnessFinNeeds,by readWitnessNumerals,rfl,facts,o,.inl a⟩
  witnessPoint reachesOr (natStep s)
theorem reachesValidUInt : Admits validUIntPrior validUIntContext := by
  have s : NatWitnessValidChar.U32Slots validNatContext :=
    ⟨by have := readU32; keepWitnessRead,by have := readU32Nat; keepWitnessRead,
      NatWitnessValidChar.nat_published orContext⟩
  witnessPoint reachesValidNat (u32Step s)

theorem reachesChar : Admits charPrior charContext := by
  have s : WitnessStringFamilies.Needs true validUIntContext :=
    ⟨by have := readU32; keepWitnessRead,.inr ⟨rfl,rfl,rfl⟩⟩
  witnessFamily reachesValidUInt (WitnessStringFamilies.familyStep _ _ s (by decide) (by decide))

theorem authenticated :
    canonical charPrior 201 = some ConLeche.charName ∧
    canonical charPrior 215 = some u32Point.name := by decide

end VLean.TermAdmission.StringWitnessCharPrefix
