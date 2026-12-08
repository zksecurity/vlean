/- A concrete admitted history for the byte constructors and UTF-8 character
   encoder. It extends the existing character and canonical List history. -/
import Proof.TermAdmission.StringRealOrder6
import Proof.TermAdmission.HistoryExactReads
import Proof.TermAdmission.NatWitnessFixPrefix
import Proof.TermAdmission.StringWitnessUInt8Family
import Proof.TermAdmission.StringWitnessUInt8Points

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000
namespace VLean.TermAdmission.StringRealUtf8Prefix
open Core Core.Admission Core.Families
open Core.Families.Example.Natural (N L)
open StringRealOrder6 (bitvecofnat_proof_1Prior bitvecofnat_proof_1Context reachesBitvecofnat_proof_1)
open Core.Recursive (baseFull)
open NatAddWitness (freshIndex freshName)
open scoped StringRealNatPrefix StringRealCharPrefix StringRealListPrefix StringRealReadSupport
open StringWitnessUInt8Points
open StringWitnessUtf8Char (B)
open StringRealCharPrefix (readU32 readU32Nat)

local notation "prior" => bitvecofnat_proof_1Prior
local notation "G₀" => bitvecofnat_proof_1Context

abbrev valPrior := .point StringWitnessCharVal.point :: prior
abbrev valContext := publishPoint G₀ StringWitnessCharVal.point
abbrev bytePrior := .family StringWitnessUInt8Family.block :: valPrior
abbrev byteContext := published (Reserved.roles (canonical valPrior)) valContext StringWitnessUInt8Family.block

abbrev finPrior := .point finPoint :: bytePrior
abbrev finContext := publishPoint byteContext finPoint
abbrev bitPrior := .point bitPoint :: finPrior
abbrev bitContext := publishPoint finContext bitPoint
abbrev ofNatPrior := .point bytePoint :: bitPrior
abbrev ofNatContext := publishPoint bitContext bytePoint
abbrev utf8Prior := .point StringWitnessUtf8Char.point :: ofNatPrior
abbrev utf8Context := publishPoint ofNatContext StringWitnessUtf8Char.point

private abbrev charMember := WitnessStringFamilies.member true
private abbrev charCtor := WitnessStringFamilies.ctor true
private abbrev chr := StringRealCharPrefix.charContext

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
  have s : StringWitnessCharVal.Slots G₀ :=
    ⟨by have := charData; keepWitnessRead,by have := charParent; keepWitnessRead,
      by have := charFields; keepWitnessRead,rfl,by have := charTy; keepWitnessRead,
      by have := charMk; keepWitnessRead,by have := readU32; keepWitnessRead⟩
  witnessPoint reachesBitvecofnat_proof_1 (StringWitnessCharVal.step s)

private theorem bvTy : StringRealCharPrefix.bitVecContext.1.constType 280 0 NatWitnessBitVec.formerType 0 :=
  .inr ⟨_,.head _,rfl,rfl,rfl⟩
private theorem bvCtor : StringRealCharPrefix.bitVecContext.1.constType 293 0 NatWitnessBitVec.ctorType 0 :=
  .inr ⟨_,.tail _ (.head _),rfl,rfl,rfl⟩
private theorem finTy : StringRealCharPrefix.finContext.1.constType 289 0 NatWitnessFin.formerType 0 :=
  StringRealCharPrefix.finSlots.former
private theorem finCtor : StringRealCharPrefix.finContext.1.constType 290 0 NatWitnessFin.ctorType 0 :=
  StringRealCharPrefix.finSlots.ctor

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
      ⟨⟨1,0,_,rfl,(by have := NatAddWitnessCases.natSlotsBefore.zero; keepWitnessRead)⟩,
        ⟨2,0,_,rfl,(by have := NatAddWitnessCases.natSlotsBefore.succ; keepWitnessRead)⟩⟩
  witnessFamily reachesVal (StringWitnessUInt8Family.familyStep _ _ s (by decide))

theorem byteTy : byteContext.1.constType 284 0 (.sort L) 0 := .inr ⟨_,.head _,rfl,rfl,rfl⟩
theorem byteCtor : byteContext.1.constType 285 0 StringWitnessUInt8Family.ctorType 0 :=
  .inr ⟨_,.tail _ (.head _),rfl,rfl,rfl⟩

local macro "levelZero" : tactic => `(tactic|
  repeat' first
  | exact .linsts_skip _ _ rfl rfl
  | exact .lget_last [] _ _ rfl
  | exact .lget_last [_] _ _ rfl
  | exact .lget_last [_,_] _ _ rfl
  | exact .lget_prev [_] _ _ 0 (by decide) (.lget_last [] _ _ rfl)
  | exact .lget_prev [_,_] _ _ 0 (by decide) (.lget_prev [_] _ _ 0 (by decide) (.lget_last [] _ _ rfl))
  | exact .lget_prev [_,_] _ _ 1 (by decide) (.lget_last [_] _ _ rfl)
  | apply LInstS.linsts_pi <;> try rfl
  | apply LInstS.linsts_sort <;> try rfl
  | apply LInstS.linsts_app <;> try rfl
  | apply LInstS.linsts_const <;> try rfl
  | refine LInstAS.linstas_snoc [] [] _ _ _ (.linstas_nil _) ?_
  | refine LInstAS.linstas_snoc [_] [_] _ _ _ ?_ ?_
  | refine LInstAS.linstas_snoc [_,_] [_,_] _ _ _ ?_ ?_
  | apply LInstLS.linstls_succ
  | apply LInstLS.linstls_param)

private theorem divOpLevels :
    LInstS NatWitnessHDiv.projType [.zero,.zero,.zero] (NatShiftHelper.operatorType 145 81) := by levelZero
private theorem divInstLevels :
    LInstS NatWitnessHDiv.instType [.zero] (NatShiftHelper.adapterType 140 145) := by levelZero
private theorem modOpLevels :
    LInstS NatWitnessHMod.projType [.zero,.zero,.zero] (NatShiftHelper.operatorType 305 81) := by levelZero
private theorem modInstLevels :
    LInstS NatWitnessHMod.instType [.zero] (NatShiftHelper.adapterType 300 305) := by levelZero

local macro "readDiv" "(" h:term ")" : tactic => `(tactic|
  exact ⟨baseFull (.check_const _ _ 0 _ _ _ rfl (HistoryExactReads.typeAt $h rfl) divOpLevels ⟨rfl,rfl⟩),
    baseFull (.check_const _ _ 0 _ _ _ rfl (HistoryExactReads.typeAt $h rfl) divInstLevels ⟨rfl,rfl⟩),
    NatAddWitnessCases.fixedConst (HistoryExactReads.typeAt $h rfl) rfl rfl rfl,
    NatWitnessOutParam.outConv ⟨HistoryExactReads.typeAt $h rfl,HistoryExactReads.valueAt $h rfl,rfl,rfl⟩ .zero⟩)

local macro "readMod" "(" h:term ")" : tactic => `(tactic|
  exact ⟨baseFull (.check_const _ _ 0 _ _ _ rfl (HistoryExactReads.typeAt $h rfl) modOpLevels ⟨rfl,rfl⟩),
    baseFull (.check_const _ _ 0 _ _ _ rfl (HistoryExactReads.typeAt $h rfl) modInstLevels ⟨rfl,rfl⟩),
    NatAddWitnessCases.fixedConst (HistoryExactReads.typeAt $h rfl) rfl rfl rfl,
    NatWitnessOutParam.outConv ⟨HistoryExactReads.typeAt $h rfl,HistoryExactReads.valueAt $h rfl,rfl,rfl⟩ .zero⟩)

local macro "modSlots" g:term : tactic => `(tactic|
  exact ⟨by readWitnessNat,by readWitnessFinNeeds,by readMod(reachesByte),by readWitnessNumeral($g,0)⟩)
local macro "powSlots" g:term : tactic => `(tactic|
  exact ⟨by readWitnessNat,by readWitnessFinNeeds,by readWitnessPow $g,by readWitnessNumeral($g,0)⟩)

theorem reachesFin : Admits finPrior finContext := by
  have t : StringRealOrder5.natmod_ltContext.1.constType 374 0 modType 0 := .inr ⟨rfl,rfl,rfl⟩
  have s : FinSlots byteContext := ⟨by modSlots byteContext,by have := finTy; keepWitnessRead,
    by have := finCtor; keepWitnessRead,by keepWitnessRead⟩
  witnessPoint reachesByte (finStep s)

theorem reachesBit : Admits bitPrior bitContext := by
  have f : finContext.1.constType 376 0 finType 0 := .inr ⟨rfl,rfl,rfl⟩
  have q : G₀.1.constType 377 0 proofType 0 := .inr ⟨rfl,rfl,rfl⟩
  have s : BitSlots finContext := ⟨by powSlots finContext,by have := bvTy; keepWitnessRead,
    by have := bvCtor; keepWitnessRead,f,by keepWitnessRead⟩
  witnessPoint reachesFin (bitStep s)

theorem reachesOfNat : Admits ofNatPrior ofNatContext := by
  have s : ByteSlots bitContext := ⟨by readWitnessNat,by readWitnessNumeral(bitContext,8),
    by have := byteTy; keepWitnessRead,by have := byteCtor; keepWitnessRead,.inr ⟨rfl,rfl,rfl⟩⟩
  witnessPoint reachesBit (byteStep s)

local macro "utf8Ty" : term => `(HistoryExactReads.typeAt reachesOfNat rfl)
local macro "utf8Val" : term => `(HistoryExactReads.valueAt reachesOfNat rfl)

theorem reachesUtf8 : Admits utf8Prior utf8Context := by
  have n : NatAddWitnessCases.NatSlots ofNatContext := ⟨utf8Ty,utf8Ty,utf8Ty,utf8Ty⟩
  have nr : Core.NatSlots ofNatContext.1 := ⟨⟨1,0,_,rfl,n.zero⟩,⟨2,0,_,rfl,n.succ⟩⟩
  have add := NatDivTheoremPrefix.typedAddAt (G := ofNatContext) utf8Ty utf8Ty utf8Ty
    ⟨utf8Ty,utf8Val,rfl,rfl⟩
  let old := StringRealOrder6.bitvecofnat_proof_1Reads.basic
  have readLe : NatWitnessLE.Slots ofNatContext :=
    ⟨.inl old.le.data,.inl old.le.parent,.inl old.le.fields,rfl,utf8Ty,utf8Ty⟩
  have readLt : NatWitnessLT.Slots ofNatContext :=
    ⟨.inl old.lt.data,.inl old.lt.parent,.inl old.lt.fields,rfl,utf8Ty,utf8Ty⟩
  have reads : NatDec.LtSlots 21 ofNatContext :=
    ⟨⟨⟨utf8Ty,utf8Ty,utf8Ty,utf8Ty,utf8Ty,utf8Ty⟩,utf8Ty,utf8Ty,utf8Ty⟩,
      utf8Ty,utf8Ty,utf8Ty,
      ⟨readLe,utf8Ty,utf8Val,rfl,rfl,utf8Ty,utf8Val,rfl,rfl⟩,
      ⟨readLt,utf8Ty,utf8Val,rfl,rfl,utf8Ty,utf8Val,rfl,rfl⟩,
      utf8Val,utf8Ty,rfl,rfl,rfl,rfl,rfl,rfl,utf8Ty⟩
  have nums : NatWitnessOfNat.NumeralSlots ofNatContext :=
    ⟨⟨n,.inl old.ofnat.data,.inl old.ofnat.parent,.inl old.ofnat.fields,rfl,utf8Ty,utf8Ty⟩,
      utf8Ty,utf8Ty,utf8Val,utf8Val,rfl,rfl,rfl,rfl⟩
  have slots : StringWitnessUtf8Char.Slots ofNatContext := ⟨n,nums,rfl,nr,reads,
    add,by readDiv(reachesOfNat),by readMod(reachesOfNat),utf8Ty,utf8Ty,
    utf8Ty,utf8Ty,utf8Ty,utf8Ty,utf8Ty,utf8Ty,utf8Ty⟩
  witnessPoint reachesOfNat (StringWitnessUtf8Char.step slots)

theorem names : canonical utf8Prior 284 = some StringWitnessUInt8Family.name ∧
    canonical utf8Prior 373 = some StringWitnessUtf8Char.name := by decide

end VLean.TermAdmission.StringRealUtf8Prefix
