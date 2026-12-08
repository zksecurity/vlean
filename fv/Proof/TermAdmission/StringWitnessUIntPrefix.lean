/- Admitted Fin/BitVec/UInt32 dependencies of the character export. -/
import Proof.TermAdmission.StringWitnessFinPrefix

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000
namespace VLean.TermAdmission.StringWitnessUIntPrefix
open Core Core.Admission Core.Families
open Core.Families.Example.Natural (N L)
open NatDivisionWitness (numeralTyped)
open StringWitnessFinPrefix
open scoped StringWitnessNatPrefix StringWitnessFinPrefix
open NatWitnessBitVecOps

abbrev toFinPrior := .point toFinPoint :: listPrior
abbrev toFinContext := publishPoint listContext toFinPoint
abbrev toNatPrior := .point toNatPoint :: toFinPrior
abbrev toNatContext := publishPoint toFinContext toNatPoint
abbrev ofNatLTPrior := .point ofNatLTPoint :: toNatPrior
abbrev ofNatLTContext := publishPoint toNatContext ofNatLTPoint
abbrev u32Prior := .family NatWitnessUInt32.block :: ofNatLTPrior
abbrev u32Context := published (Reserved.roles (canonical ofNatLTPrior)) ofNatLTContext NatWitnessUInt32.block
abbrev bitsPrior := .point toBitVecPoint :: u32Prior
abbrev bitsContext := publishPoint u32Context toBitVecPoint
abbrev u32NatPrior := .point u32ToNatPoint :: bitsPrior
abbrev u32NatContext := publishPoint bitsContext u32ToNatPoint
abbrev sizePrior := .point sizePoint :: u32NatPrior
abbrev sizeContext := publishPoint u32NatContext sizePoint

theorem bvSlots : BvSlots bitVecContext :=
  BvSlots.published _ _ (by have := finSlots.nat; keepWitnessRead)

private theorem listBvSlots : BvSlots listContext :=
  ⟨.inl bvSlots.nat,.inl bvSlots.data,.inl bvSlots.parent,.inl bvSlots.fields,rfl,
    .inl bvSlots.former,.inl bvSlots.ctor⟩

theorem reachesToFin : Admits toFinPrior toFinContext := by
  have t := finSlots.former
  witnessPoint reachesList (toFinStep listBvSlots (by readWitnessPow listContext) (by keepWitnessRead))
theorem reachesToNat : Admits toNatPrior toNatContext := by
  have f := finSlots.former
  have v : finValContext.1.constType 292 0 NatWitnessFin.projType 0 := .inr ⟨rfl,rfl,rfl⟩
  have s : ToNatSlots toFinContext :=
    ⟨by readWitnessPow toFinContext,by keepWitnessRead,by keepWitnessRead,.inl listBvSlots.former,
      toFin_published listContext⟩
  witnessPoint reachesToFin (toNatStep s)
theorem reachesOfNatLT : Admits ofNatLTPrior ofNatLTContext := by
  have f := finSlots.former
  have c := finSlots.ctor
  have s : OfNatLTSlots toNatContext :=
    ⟨by readWitnessPow toNatContext,by readWitnessFinNeeds,by keepWitnessRead,by keepWitnessRead,
      .inl (.inl listBvSlots.former),.inl (.inl listBvSlots.ctor)⟩
  witnessPoint reachesToNat (ofNatLTStep s)

scoped macro "readWitnessNum32" g:term : tactic => `(tactic| (
  have num : NatWitnessOfNat.NumeralSlots $g := by readWitnessNumerals
  exact numeralTyped num rfl rfl rfl 32 (by unfold natBounded; decide)))

private theorem bvAt32 : ofNatLTContext.1.constType 280 0 NatWitnessBitVec.formerType 0 := by
  have := bvSlots.former
  keepWitnessRead

theorem reachesUInt32 : Admits u32Prior u32Context := by
  let roles := Reserved.roles (canonical ofNatLTPrior)
  have read : NatWitnessUInt32.Needs roles ofNatLTContext := by
    refine ⟨bvAt32,?_⟩
    intro es
    readWitnessNum32
      (withTypes (withColumns ofNatLTContext NatWitnessUInt32.block roles) NatWitnessUInt32.block roles es)
  witnessFamily reachesOfNatLT (NatWitnessUInt32.familyStep _ _ read (by decide))

theorem u32Slots : U32Slots u32Context :=
  U32Slots.published _ _ bvAt32 (by readWitnessNum32 u32Context)

theorem reachesBits : Admits bitsPrior bitsContext := by
  witnessPoint reachesUInt32 (toBitVecStep u32Slots)
theorem reachesUIntToNat : Admits u32NatPrior u32NatContext := by
  have v : toNatContext.1.constType 328 0 toNatType 0 := toNat_published toFinContext
  have nat : NatAddWitnessCases.NatSlots bitsContext := by readWitnessNat
  have s : U32ToNatSlots bitsContext :=
    ⟨.inl u32Slots.former,nat.former,by readWitnessNum32 bitsContext,by keepWitnessRead,toBitVec_published u32Context⟩
  witnessPoint reachesBits (u32ToNatStep s)
theorem reachesSize : Admits sizePrior sizeContext := by
  have n : NatAddWitnessCases.NatSlots u32NatContext := by readWitnessNat
  have fact : Core.NatSlots u32NatContext.1 := ⟨⟨1,0,_,rfl,n.zero⟩,⟨2,0,_,rfl,n.succ⟩⟩
  witnessPoint reachesUIntToNat (sizeStep ⟨by readWitnessNumerals,rfl,fact⟩)

theorem readU32Nat : sizeContext.1.constType 332 0 u32ToNatType 0 :=
  .inl (.inr ⟨rfl,rfl,rfl⟩)
theorem readU32 : sizeContext.1.constType 214 0 NatWitnessUInt32.formerType 0 := by
  have := u32Slots.former
  keepWitnessRead

theorem uintNames :
    canonical sizePrior 214 = some NatWitnessUInt32.name ∧
    canonical sizePrior 332 = some u32ToNatName ∧
    canonical sizePrior 330 = some sizeName := by decide

end VLean.TermAdmission.StringWitnessUIntPrefix
