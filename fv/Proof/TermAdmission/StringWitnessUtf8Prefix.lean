/- A concrete admitted history for the byte constructors and UTF-8 character
   encoder. It extends the existing character and canonical List history. -/
import Proof.TermAdmission.StringWitnessListPrefix
import Proof.TermAdmission.StringWitnessUInt8Family
import Proof.TermAdmission.StringWitnessUInt8Points

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000
namespace VLean.TermAdmission.StringWitnessUtf8Prefix
open Core Core.Admission Core.Families
open Core.Families.Example.Natural (N L)
open StringWitnessListPrefix (brecContext brecPrior reachesBrec)
open scoped StringWitnessNatPrefix StringWitnessFinPrefix StringWitnessListPrefix
  NatWitnessFixPrefix
open StringWitnessUInt8Points
open StringWitnessUtf8Char (B)
open StringWitnessUIntPrefix (readU32 readU32Nat)

abbrev valPrior := .point StringWitnessCharVal.point :: brecPrior
abbrev valContext := publishPoint brecContext StringWitnessCharVal.point
abbrev bytePrior := .family StringWitnessUInt8Family.block :: valPrior
abbrev byteContext := published (Reserved.roles (canonical valPrior)) valContext StringWitnessUInt8Family.block

abbrev modProxyPrior := .point modWitness :: bytePrior
abbrev modProxyContext := publishPoint byteContext modWitness
abbrev modPrior := .point modPoint :: modProxyPrior
abbrev modContext := publishPoint modProxyContext modPoint
abbrev finPrior := .point finPoint :: modPrior
abbrev finContext := publishPoint modContext finPoint
abbrev powerProxyPrior := .point proofWitness :: finPrior
abbrev powerProxyContext := publishPoint finContext proofWitness
abbrev powerPrior := .point proofPoint :: powerProxyPrior
abbrev powerContext := publishPoint powerProxyContext proofPoint
abbrev bitPrior := .point bitPoint :: powerPrior
abbrev bitContext := publishPoint powerContext bitPoint
abbrev ofNatPrior := .point bytePoint :: bitPrior
abbrev ofNatContext := publishPoint bitContext bytePoint
abbrev utf8Prior := .point StringWitnessUtf8Char.point :: ofNatPrior
abbrev utf8Context := publishPoint ofNatContext StringWitnessUtf8Char.point

private abbrev charMember := WitnessStringFamilies.member true
private abbrev charCtor := WitnessStringFamilies.ctor true
private abbrev chr := StringWitnessCharPrefix.charContext

theorem charTy : chr.1.constType 201 0 (.sort L) 0 :=
  .inr ⟨_,.head _,rfl,rfl,rfl⟩
private theorem charMk : chr.1.constType 212 0 (WitnessStringFamilies.ctorType true) 0 :=
  .inr ⟨_,.tail _ (.head _),rfl,rfl,rfl⟩
private theorem charData : chr.2.indData 201 0 0 1 0 :=
  .inr ⟨charMember,.head _,rfl,rfl,rfl,rfl,rfl⟩
private theorem charParent : chr.2.ctorOf 212 201 0 :=
  .inr ⟨charMember,.head _,charCtor,rfl,rfl,rfl⟩
private theorem charFields : chr.2.ctorData 212 0 2 0 :=
  .inr ⟨charMember,.head _,charCtor,.head _,rfl,rfl,rfl⟩

theorem reachesVal : Admits valPrior valContext := by
  have s : StringWitnessCharVal.Slots brecContext :=
    ⟨by have := charData; keepWitnessRead,by have := charParent; keepWitnessRead,
      by have := charFields; keepWitnessRead,rfl,by have := charTy; keepWitnessRead,
      by have := charMk; keepWitnessRead,by have := readU32; keepWitnessRead⟩
  witnessPoint reachesBrec (StringWitnessCharVal.step s)

private theorem bvTy : StringWitnessFinPrefix.bitVecContext.1.constType 280 0 NatWitnessBitVec.formerType 0 :=
  .inr ⟨_,.head _,rfl,rfl,rfl⟩
private theorem bvCtor : StringWitnessFinPrefix.bitVecContext.1.constType 293 0 NatWitnessBitVec.ctorType 0 :=
  .inr ⟨_,.tail _ (.head _),rfl,rfl,rfl⟩
private theorem finTy : StringWitnessFinPrefix.finContext.1.constType 289 0 NatWitnessFin.formerType 0 :=
  StringWitnessFinPrefix.finSlots.former
private theorem finCtor : StringWitnessFinPrefix.finContext.1.constType 290 0 NatWitnessFin.ctorType 0 :=
  StringWitnessFinPrefix.finSlots.ctor

scoped macro "readWitnessNumeral" "(" g:term "," k:term ")" : tactic => `(tactic|
  (have n : NatAddWitnessCases.NatSlots $g := by readWitnessNat
   have support : Core.NatSlots ($g).1 := ⟨⟨1,0,_,rfl,n.zero⟩,⟨2,0,_,rfl,n.succ⟩⟩
   have s : NatWitnessOfNat.NumeralSlots $g := by readWitnessNumerals
   exact NatWitnessOfNat.numeralTyped (n := $k) s (by unfold natBounded; decide) rfl support))

theorem reachesByte : Admits bytePrior byteContext := by
  let roles := Reserved.roles (canonical valPrior)
  have s : StringWitnessUInt8Family.Needs roles valContext := by
    refine ⟨by have := bvTy; keepWitnessRead,?_⟩
    intro es
    exact NatWitnessOfNat.numeralTyped (n := 8) (by readWitnessNumerals)
      (by unfold natBounded; decide) rfl
      ⟨⟨1,0,_,rfl,(by have := NatDivisionWitness.matchNat.zero; keepWitnessRead)⟩,
        ⟨2,0,_,rfl,(by have := NatDivisionWitness.matchNat.succ; keepWitnessRead)⟩⟩
  witnessFamily reachesVal (StringWitnessUInt8Family.familyStep _ _ s (by decide))

theorem byteTy : byteContext.1.constType 284 0 (.sort L) 0 := .inr ⟨_,.head _,rfl,rfl,rfl⟩
theorem byteCtor : byteContext.1.constType 285 0 StringWitnessUInt8Family.ctorType 0 :=
  .inr ⟨_,.tail _ (.head _),rfl,rfl,rfl⟩

local macro "modSlots" g:term : tactic => `(tactic|
  exact ⟨by readWitnessNat,by readWitnessFinNeeds,by readMod,by readWitnessNumeral($g,0)⟩)
local macro "powSlots" g:term : tactic => `(tactic|
  exact ⟨by readWitnessNat,by readWitnessFinNeeds,by readWitnessPow $g,by readWitnessNumeral($g,0)⟩)

theorem reachesModProxy : Admits modProxyPrior modProxyContext := by
  witnessPoint reachesByte (modWitnessStep (by modSlots byteContext))
theorem reachesMod : Admits modPrior modContext := by
  have source : modProxyContext.1.constType 375 0 modType 0 := .inr ⟨rfl,rfl,rfl⟩
  witnessPoint reachesModProxy (modStep (by modSlots modProxyContext) source)
theorem reachesFin : Admits finPrior finContext := by
  have s : FinSlots modContext := ⟨by modSlots modContext,by have := finTy; keepWitnessRead,
    by have := finCtor; keepWitnessRead,.inr ⟨rfl,rfl,rfl⟩⟩
  witnessPoint reachesMod (finStep s)
theorem reachesPowerProxy : Admits powerProxyPrior powerProxyContext := by
  witnessPoint reachesFin (proofWitnessStep (by powSlots finContext))
theorem reachesPower : Admits powerPrior powerContext := by
  have source : powerProxyContext.1.constType 378 0 proofType 0 := .inr ⟨rfl,rfl,rfl⟩
  witnessPoint reachesPowerProxy (proofStep (by powSlots powerProxyContext) source)
theorem reachesBit : Admits bitPrior bitContext := by
  have f : finContext.1.constType 376 0 finType 0 := .inr ⟨rfl,rfl,rfl⟩
  have s : BitSlots powerContext := ⟨by powSlots powerContext,by have := bvTy; keepWitnessRead,
    by have := bvCtor; keepWitnessRead,by keepWitnessRead,.inr ⟨rfl,rfl,rfl⟩⟩
  witnessPoint reachesPower (bitStep s)
theorem reachesOfNat : Admits ofNatPrior ofNatContext := by
  have s : ByteSlots bitContext := ⟨by readWitnessNat,by readWitnessNumeral(bitContext,8),
    by have := byteTy; keepWitnessRead,by have := byteCtor; keepWitnessRead,.inr ⟨rfl,rfl,rfl⟩⟩
  witnessPoint reachesBit (byteStep s)

theorem reachesUtf8 : Admits utf8Prior utf8Context := by
  have v : valContext.1.constType 371 0 StringWitnessCharVal.type 0 := .inr ⟨rfl,rfl,rfl⟩
  have i : NatDivisionModPrefix.iteContext.1.constType 132 1 NatModuloBranch.iteType 0 :=
    .inr ⟨rfl,rfl,rfl⟩
  have n : NatAddWitnessCases.NatSlots ofNatContext := by readWitnessNat
  have nr : Core.NatSlots ofNatContext.1 := ⟨⟨1,0,_,rfl,n.zero⟩,⟨2,0,_,rfl,n.succ⟩⟩
  let cls := NatDivisionWitness.matchAdd
  have add := NatDivTheoremPrefix.typedAddAt (G := ofNatContext) (by have := cls.hProjType; keepWitnessRead)
      (by have := cls.hInstType; keepWitnessRead) (by have := cls.instType; keepWitnessRead)
      (by readClass)
  have slots : StringWitnessUtf8Char.Slots ofNatContext := ⟨n,by readWitnessNumerals,rfl,nr,by orderReads,
    add,by readDiv,by readMod,by have := charTy; keepWitnessRead,by keepWitnessRead,
    by have := readU32Nat; keepWitnessRead,by have := byteTy; keepWitnessRead,.inr ⟨rfl,rfl,rfl⟩,
    by have := StringWitnessListPrefix.listFormer; keepWitnessRead,
    by have := StringWitnessListPrefix.listNil; keepWitnessRead,
    by have := StringWitnessListPrefix.listCons; keepWitnessRead,by keepWitnessRead⟩
  witnessPoint reachesOfNat (StringWitnessUtf8Char.step slots)

theorem names : canonical utf8Prior 284 = some StringWitnessUInt8Family.name ∧
    canonical utf8Prior 373 = some StringWitnessUtf8Char.name := by decide

end VLean.TermAdmission.StringWitnessUtf8Prefix
