/- Extend the axiom-free arithmetic history with the canonical Char and List families. -/
import Proof.TermAdmission.StringRealNatPrefix
import Proof.TermAdmission.StringWitnessListSlots
import Proof.TermAdmission.NatLeFamily
import Proof.TermAdmission.NatWitnessBitVecOps
import Proof.TermAdmission.NatWitnessValidChar
import Proof.TermAdmission.CharStandard

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000
namespace VLean.TermAdmission.StringRealCharPrefix
open Core Core.Admission Core.Families
open Core.Families.Example.Natural (N L)
open StringRealNatPrefix (powPrior powContext reachesPow)
open NatAddWitness (freshIndex freshName)
open NatWitnessBitVecOps
open NatWitnessValidChar (natPoint u32Point natStep u32Step)

open CharStandard (freshFamily newFamily)

scoped macro "witnessFamily" r:ident step:term : tactic => `(tactic|
  exact .family $r (freshFamily $r (by decide)) (newFamily (by decide)) (fun _ _ _ => by decide) $step)
scoped macro "witnessPoint" r:ident step:term : tactic => `(tactic|
  exact .point $r (freshName (by decide)) ($step (freshIndex $r (by decide)) (by decide)))

private theorem numeralTyped {G : Context} (s : NatWitnessOfNat.NumeralSlots G)
    (addr : G.1.natAddress 0 = true) (low : G.1.natCtorAddress 1 = some false)
    (high : G.1.natCtorAddress 2 = some true)
    (n : Nat) (bounded : natBounded n) : Core.Check G.1 G.2 (NatWitnessOfNat.numeral n) N :=
  NatWitnessOfNat.numeralTyped s bounded addr
    ⟨⟨1,0,_,low,s.basis.nat.zero⟩,⟨2,0,_,high,s.basis.nat.succ⟩⟩

open scoped StringRealNatPrefix

scoped macro "readWitnessOut" : tactic => `(tactic|
  (let a := NatWitnessOutParam.publishedSlots NatDivDeciderPrefix.idxContext
   exact ⟨by have := a.type; keepWitnessRead,by have := a.value; keepWitnessRead,rfl,rfl⟩))

private theorem natAfterPow : powContext.1.constType 0 0 (.sort L) 0 :=
  (show NatAddWitnessCases.NatSlots powContext from by readWitnessNat).former
private theorem ltp : NatDivOrderPrefix.ltProjContext.1.constType 79 1 NatWitnessLT.projType 0 := .inr ⟨rfl,rfl,rfl⟩
private theorem lti : NatDivOrderPrefix.ltInstContext.1.constType 80 0 NatWitnessLT.instType 0 := .inr ⟨rfl,rfl,rfl⟩

scoped macro "readWitnessFinNeeds" : tactic => `(tactic|
  exact ⟨by have := natAfterPow; keepWitnessRead,by have := ltp; keepWitnessRead,by have := lti; keepWitnessRead⟩)

abbrev natPowPrior := .family NatWitnessNatPow.block :: powPrior
abbrev natPowContext := published (Reserved.roles (canonical powPrior)) powContext NatWitnessNatPow.block
abbrev natPowProj := NatWitnessNatPow.projPoint 323
abbrev natPowProjPrior := .point natPowProj :: natPowPrior
abbrev natPowProjContext := publishPoint natPowContext natPowProj
abbrev natPowInst := NatWitnessNatPow.instPoint 44
abbrev natPowInstPrior := .point natPowInst :: natPowProjPrior
abbrev natPowInstContext := publishPoint natPowProjContext natPowInst
abbrev powClassPrior := .family NatWitnessPow.block :: natPowInstPrior
abbrev powClassContext := published (Reserved.roles (canonical natPowInstPrior)) natPowInstContext NatWitnessPow.block
abbrev powProj := NatWitnessPow.projPoint 324
abbrev powProjPrior := .point powProj :: powClassPrior
abbrev powProjContext := publishPoint powClassContext powProj
abbrev powInst := NatWitnessPow.instPoint 323
abbrev powInstPrior := .point powInst :: powProjPrior
abbrev powInstContext := publishPoint powProjContext powInst
abbrev hPowPrior := .family NatWitnessHPow.block :: powInstPrior
abbrev hPowContext := published (Reserved.roles (canonical powInstPrior)) powInstContext NatWitnessHPow.block
abbrev hPowProjPrior := .point NatWitnessHPow.projPoint :: hPowPrior
abbrev hPowProjContext := publishPoint hPowContext NatWitnessHPow.projPoint
abbrev hPowInst := NatWitnessHPow.instPoint 324
abbrev hPowInstPrior := .point hPowInst :: hPowProjPrior
abbrev hPowInstContext := publishPoint hPowProjContext hPowInst

theorem reachesNatPow : Admits natPowPrior natPowContext := by
  witnessFamily reachesPow (NatWitnessNatPow.familyStep _ _ (by have := natAfterPow; keepWitnessRead))
private theorem npSlots : NatWitnessNatPow.Slots natPowContext :=
  NatWitnessNatPow.publishedSlots _ _ (by have := natAfterPow; keepWitnessRead)
theorem reachesNatPowProj : Admits natPowProjPrior natPowProjContext := by
  witnessPoint reachesNatPow (NatWitnessNatPow.projStep npSlots)
theorem reachesNatPowInst : Admits natPowInstPrior natPowInstContext := by
  have p : powContext.1.constType 44 0 NatAddPoint.addType 0 := .inr ⟨rfl,rfl,rfl⟩
  have s : NatWitnessNatPow.InstSlots 44 natPowProjContext := ⟨npSlots.point (by decide),by keepWitnessRead⟩
  witnessPoint reachesNatPowProj (NatWitnessNatPow.instStep s)

theorem reachesPowClass : Admits powClassPrior powClassContext := by
  witnessFamily reachesNatPowInst (NatWitnessPow.familyStep _ _)
private theorem pSlots : NatWitnessPow.Slots powClassContext := NatWitnessPow.publishedSlots _ _
theorem reachesPowProj : Admits powProjPrior powProjContext := by
  witnessPoint reachesPowClass (NatWitnessPow.projStep pSlots)
theorem reachesPowInst : Admits powInstPrior powInstContext := by
  have f := npSlots.former
  have p : natPowProjContext.1.constType 323 1 NatWitnessNatPow.projType 0 := .inr ⟨rfl,rfl,rfl⟩
  have s : NatWitnessPow.InstSlots 323 powProjContext :=
    ⟨pSlots.point (by decide),by have := natAfterPow; keepWitnessRead,by keepWitnessRead,by keepWitnessRead⟩
  witnessPoint reachesPowProj (NatWitnessPow.instStep s)

theorem reachesHPow : Admits hPowPrior hPowContext := by
  witnessFamily reachesPowInst (NatWitnessHPow.familyStep _ _ (by readWitnessOut) (by decide))
private theorem hpSlots : NatWitnessHPow.Slots hPowContext := NatWitnessHPow.publishedSlots _ _
theorem reachesHPowProj : Admits hPowProjPrior hPowProjContext := by
  witnessPoint reachesHPow (NatWitnessHPow.projStep (by readWitnessOut) hpSlots)
theorem reachesHPowInst : Admits hPowInstPrior hPowInstContext := by
  have f := pSlots.former
  have p : powProjContext.1.constType 324 2 NatWitnessPow.projType 0 := .inr ⟨rfl,rfl,rfl⟩
  have s : NatWitnessHPow.InstSlots 324 hPowProjContext :=
    ⟨hpSlots.point (by decide),by readWitnessOut,by keepWitnessRead,by keepWitnessRead⟩
  witnessPoint reachesHPowProj (NatWitnessHPow.instStep s)

abbrev finPrior := .family NatWitnessFin.block :: hPowInstPrior
abbrev finContext := published (Reserved.roles (canonical hPowInstPrior)) hPowInstContext NatWitnessFin.block
abbrev finValPrior := .point NatWitnessFin.projPoint :: finPrior
abbrev finValContext := publishPoint finContext NatWitnessFin.projPoint
abbrev bitVecPrior := .family NatWitnessBitVec.block :: finValPrior
abbrev bitVecContext := published (Reserved.roles (canonical finValPrior)) finValContext NatWitnessBitVec.block

theorem reachesFin : Admits finPrior finContext := by
  witnessFamily reachesHPowInst (NatWitnessFin.familyStep _ _ (by readWitnessFinNeeds) (by decide) (by decide))
theorem finSlots : NatWitnessFin.Slots finContext :=
  NatWitnessFin.publishedSlots _ _ (by have := natAfterPow; keepWitnessRead)
theorem reachesFinVal : Admits finValPrior finValContext := by
  witnessPoint reachesFin (NatWitnessFin.projStep finSlots)

scoped macro "readWitnessPow" g:term : tactic => `(tactic| (
  have num : NatWitnessOfNat.NumeralSlots $g := by readWitnessNumerals
  have hp : hPowProjContext.1.constType 321 3 NatWitnessHPow.projType 0 := .inr ⟨rfl,rfl,rfl⟩
  have hi : hPowInstContext.1.constType 322 2 NatWitnessHPow.instType 0 := .inr ⟨rfl,rfl,rfl⟩
  have pi : powInstContext.1.constType 317 1 NatWitnessPow.instType 0 := .inr ⟨rfl,rfl,rfl⟩
  have ni : natPowInstContext.1.constType 313 0 NatWitnessNatPow.instType 0 := .inr ⟨rfl,rfl,rfl⟩
  exact ⟨num.basis.nat.former,by readWitnessOut,numeralTyped num rfl rfl rfl 2 NaturalLiteral.boundedTwo,
    by keepWitnessRead,by keepWitnessRead,by keepWitnessRead,by keepWitnessRead⟩))

theorem reachesBitVec : Admits bitVecPrior bitVecContext := by
  let roles := Reserved.roles (canonical finValPrior)
  have read : NatWitnessBitVec.Needs roles finValContext := by
    refine ⟨by have := natAfterPow; keepWitnessRead,.inl finSlots.former,?_⟩
    intro es
    exact NatWitnessBitVec.powTyped (by readWitnessPow
      (withTypes (withColumns finValContext NatWitnessBitVec.block roles) NatWitnessBitVec.block roles es))
  witnessFamily reachesFinVal (NatWitnessBitVec.familyStep _ _ read (by decide) (by decide))

abbrev toFinPrior := .point toFinPoint :: bitVecPrior
abbrev toFinContext := publishPoint bitVecContext toFinPoint
abbrev toNatPrior := .point toNatPoint :: toFinPrior
abbrev toNatContext := publishPoint toFinContext toNatPoint
abbrev u32Prior := .family NatWitnessUInt32.block :: toNatPrior
abbrev u32Context := published (Reserved.roles (canonical toNatPrior)) toNatContext NatWitnessUInt32.block
abbrev bitsPrior := .point toBitVecPoint :: u32Prior
abbrev bitsContext := publishPoint u32Context toBitVecPoint
abbrev u32NatPrior := .point u32ToNatPoint :: bitsPrior
abbrev u32NatContext := publishPoint bitsContext u32ToNatPoint
theorem bvSlots : BvSlots bitVecContext :=
  BvSlots.published _ _ (by have := finSlots.nat; keepWitnessRead)

theorem reachesToFin : Admits toFinPrior toFinContext := by
  have t := finSlots.former
  witnessPoint reachesBitVec (toFinStep bvSlots (by readWitnessPow bitVecContext) (by keepWitnessRead))
theorem reachesToNat : Admits toNatPrior toNatContext := by
  have f := finSlots.former
  have v : finValContext.1.constType 292 0 NatWitnessFin.projType 0 := .inr ⟨rfl,rfl,rfl⟩
  have s : ToNatSlots toFinContext :=
    ⟨by readWitnessPow toFinContext,by keepWitnessRead,by keepWitnessRead,.inl bvSlots.former,
      toFin_published bitVecContext⟩
  witnessPoint reachesToFin (toNatStep s)
local macro "readWitnessNum32" g:term : tactic => `(tactic| (
  have num : NatWitnessOfNat.NumeralSlots $g := by readWitnessNumerals
  exact numeralTyped num rfl rfl rfl 32 (by unfold natBounded; decide)))

private theorem bvAt32 : toNatContext.1.constType 280 0 NatWitnessBitVec.formerType 0 := by
  have := bvSlots.former
  keepWitnessRead

theorem reachesUInt32 : Admits u32Prior u32Context := by
  let roles := Reserved.roles (canonical toNatPrior)
  have read : NatWitnessUInt32.Needs roles toNatContext := by
    refine ⟨bvAt32,?_⟩
    intro es
    readWitnessNum32
      (withTypes (withColumns toNatContext NatWitnessUInt32.block roles) NatWitnessUInt32.block roles es)
  witnessFamily reachesToNat (NatWitnessUInt32.familyStep _ _ read (by decide))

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
theorem readU32Nat : u32NatContext.1.constType 332 0 u32ToNatType 0 := .inr ⟨rfl,rfl,rfl⟩
theorem readU32 : u32NatContext.1.constType 214 0 NatWitnessUInt32.formerType 0 := by
  have := u32Slots.former
  keepWitnessRead

abbrev orPrior := .family NatWitnessOr.block :: u32NatPrior
abbrev orContext := published (Reserved.roles (canonical u32NatPrior)) u32NatContext NatWitnessOr.block
abbrev validNatPrior := .point natPoint :: orPrior
abbrev validNatContext := publishPoint orContext natPoint
abbrev validUIntPrior := .point u32Point :: validNatPrior
abbrev validUIntContext := publishPoint validNatContext u32Point
abbrev charPrior := .family (WitnessStringFamilies.block true) :: validUIntPrior
abbrev charContext := published (Reserved.roles (canonical validUIntPrior))
  validUIntContext (WitnessStringFamilies.block true)

theorem reachesOr : Admits orPrior orContext := by
  witnessFamily reachesUIntToNat (NatWitnessOr.familyStep _ _)
theorem reachesValidNat : Admits validNatPrior validNatContext := by
  have n : NatAddWitnessCases.NatSlots orContext := by readWitnessNat
  have facts : Core.NatSlots orContext.1 := ⟨⟨1,0,_,rfl,n.zero⟩,⟨2,0,_,rfl,n.succ⟩⟩
  have a : NatDivRealBasis.andContext.1.constType 334 0 NatWitnessAnd.formerType 0 := .inr ⟨_,.head _,rfl,rfl,rfl⟩
  have o : orContext.1.constType 337 0 NatWitnessOr.formerType 0 := .inr ⟨_,.head _,rfl,rfl,rfl⟩
  have s : NatWitnessValidChar.NatSlots orContext :=
    ⟨by readWitnessFinNeeds,by readWitnessNumerals,rfl,facts,o,by keepWitnessRead⟩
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


abbrev listPrior := .family Example.ListStringSlots.block :: charPrior
abbrev listContext := published (Reserved.roles (canonical charPrior)) charContext Example.ListStringSlots.block

theorem reachesList : Admits listPrior listContext := by
  open Example.ListStringSlots in
  witnessFamily reachesChar (.recursive member (certificate (by decide)) (by decide) (by decide) rfl typeBounds ruleBounds)

end VLean.TermAdmission.StringRealCharPrefix
