/- A complete admitted history of the exact Char and Char.ofNat records. -/
import Proof.TermAdmission.StringWitnessCharTheoremPrefix
import Proof.TermAdmission.NatWitnessCharSize
import Proof.StringCertificate.Coverage

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000
namespace VLean.TermAdmission.StringWitnessCharCompletion
open Core Core.Admission Core.Families
open Core.Families.Example.Natural (N L)
open scoped StringWitnessNatPrefix StringWitnessFinPrefix StringWitnessCharTheoremPrefix
open StringWitnessCharTheoremPrefix (p2Prior p2Context reachesP2)
open StringWitnessFinPrefix
open StringWitnessUIntPrefix
open StringWitnessCharPrefix (charContext validNatContext validUIntContext andContext orContext)
open NatWitnessCharOfNat (ofNatPoint auxType)

local macro "collectDelta" "(" g:term "," i:term "," n:term "," v:term "," t:term ")" : tactic => `(tactic| (
  have hv : ($g).1.constValue $i $v 0 := .inr ⟨rfl,rfl⟩
  have ht : ($g).1.constType $i $n $t 0 := .inr ⟨rfl,rfl,rfl⟩
  exact ⟨rfl,rfl,by keepWitnessRead,by keepWitnessRead⟩))

local macro "readProofs" : tactic => `(tactic| (
  have vt : validNatContext.1.constType 333 0 NatWitnessValidChar.natType 0 := .inr ⟨rfl,rfl,rfl⟩
  have vv : validNatContext.1.constValue 333 NatWitnessValidChar.natValue 0 := .inr ⟨rfl,rfl⟩
  have ut : validUIntContext.1.constType 215 0 NatWitnessValidChar.u32Type 0 := .inr ⟨rfl,rfl,rfl⟩
  have uv : validUIntContext.1.constValue 215 NatWitnessValidChar.u32Value 0 := .inr ⟨rfl,rfl⟩
  exact ⟨⟨rfl,rfl,by keepWitnessRead,by keepWitnessRead,rfl,rfl,rfl,rfl⟩,
    rfl,rfl,by keepWitnessRead,by keepWitnessRead⟩))

private theorem sizeSlots : NatWitnessCharSize.SizeReads p2Context := by
  let hp := NatWitnessHPow.publishedSlots (Reserved.roles (canonical powInstPrior)) powInstContext
  let p := NatWitnessPow.publishedSlots (Reserved.roles (canonical natPowInstPrior)) natPowInstContext
  let np := NatWitnessNatPow.publishedSlots (Reserved.roles (canonical StringWitnessNatPrefix.powPrior))
    StringWitnessNatPrefix.powContext
    (show StringWitnessNatPrefix.powContext.1.constType 0 0 (.sort L) 0 from
      (show NatAddWitnessCases.NatSlots StringWitnessNatPrefix.powContext from by readWitnessNat).former)
  have readHP : NatWitnessHPow.Slots p2Context :=
    ⟨by have := hp.data; keepWitnessRead,by have := hp.parent; keepWitnessRead,
      by have := hp.fields; keepWitnessRead,rfl,by have := hp.former; keepWitnessRead,by have := hp.ctor; keepWitnessRead⟩
  have readP : NatWitnessPow.Slots p2Context :=
    ⟨by have := p.data; keepWitnessRead,by have := p.parent; keepWitnessRead,
      by have := p.fields; keepWitnessRead,rfl,by have := p.former; keepWitnessRead,by have := p.ctor; keepWitnessRead⟩
  have readNP : NatWitnessNatPow.Slots p2Context :=
    ⟨by have := np.nat; keepWitnessRead,by have := np.data; keepWitnessRead,
      by have := np.parent; keepWitnessRead,by have := np.fields; keepWitnessRead,rfl,
      by have := np.former; keepWitnessRead,by have := np.ctor; keepWitnessRead⟩
  have ops : NatWitnessCharSize.PowReads p2Context :=
    ⟨by collectDelta (hPowProjContext,321,3,NatWitnessHPow.projValue,NatWitnessHPow.projType),
      by collectDelta (hPowInstContext,322,2,(NatWitnessHPow.instValue 324),NatWitnessHPow.instType),
      by collectDelta (powProjContext,324,2,NatWitnessPow.projValue,NatWitnessPow.projType),
      by collectDelta (powInstContext,317,1,(NatWitnessPow.instValue 323),NatWitnessPow.instType),
      by collectDelta (natPowProjContext,323,1,NatWitnessNatPow.projValue,NatWitnessNatPow.projType),
      by collectDelta (natPowInstContext,313,0,(NatWitnessNatPow.instValue 44),NatWitnessNatPow.instType),
      readHP,readP,readNP⟩
  have pw : StringWitnessNatPrefix.powContext.1.constType 44 0 NatAddPoint.addType 0 := .inr ⟨rfl,rfl,rfl⟩
  exact ⟨ops,⟨by readWitnessNumerals,rfl,by keepWitnessRead⟩,
    by collectDelta (sizeContext,330,0,NatWitnessBitVecOps.sizeValue,N),rfl,rfl⟩

private theorem chainSlots : NatWitnessCharConv.ChainReads p2Context := by
  let fs := finSlots
  let bs := bvSlots
  let us := u32Slots
  have fi : NatWitnessFin.Slots p2Context :=
    ⟨by have := fs.nat; keepWitnessRead,by have := fs.data; keepWitnessRead,
      by have := fs.parent; keepWitnessRead,by have := fs.fields; keepWitnessRead,rfl,
      by have := fs.former; keepWitnessRead,by have := fs.ctor; keepWitnessRead⟩
  have bv : NatWitnessBitVecOps.BvSlots p2Context :=
    ⟨by have := bs.nat; keepWitnessRead,by have := bs.data; keepWitnessRead,
      by have := bs.parent; keepWitnessRead,by have := bs.fields; keepWitnessRead,rfl,
      by have := bs.former; keepWitnessRead,by have := bs.ctor; keepWitnessRead⟩
  have u32 : NatWitnessBitVecOps.U32Slots p2Context :=
    ⟨by have := us.data; keepWitnessRead,by have := us.parent; keepWitnessRead,
      by have := us.fields; keepWitnessRead,rfl,by have := us.former; keepWitnessRead,
      by have := us.ctor; keepWitnessRead,by have := us.bv; keepWitnessRead,by
        open scoped StringWitnessUIntPrefix in readWitnessNum32 p2Context⟩
  exact ⟨by readProofs,
    by collectDelta (u32NatContext,332,0,NatWitnessBitVecOps.u32ToNatValue,NatWitnessBitVecOps.u32ToNatType),
    by collectDelta (toNatContext,328,0,NatWitnessBitVecOps.toNatValue,NatWitnessBitVecOps.toNatType),
    by collectDelta (finValContext,292,0,NatWitnessFin.projValue,NatWitnessFin.projType),
    by collectDelta (toFinContext,327,0,NatWitnessBitVecOps.toFinValue,NatWitnessBitVecOps.toFinType),
    by collectDelta (bitsContext,331,0,NatWitnessBitVecOps.toBitVecValue,NatWitnessBitVecOps.toBitVecType),
    by collectDelta (ofNatLTContext,329,0,NatWitnessBitVecOps.ofNatLTValue,NatWitnessBitVecOps.ofNatLTType),
    fi,bv,u32⟩

private theorem charTy : charContext.1.constType 201 0 WitnessStringFamilies.formerType 0 :=
  .inr ⟨_,.head _,rfl,rfl,rfl⟩
private theorem charMk : charContext.1.constType 212 0 (WitnessStringFamilies.ctorType true) 0 :=
  .inr ⟨_,.tail _ (.head _),rfl,rfl,rfl⟩
private theorem bvBound : ofNatLTContext.1.constType 329 0 NatWitnessBitVecOps.ofNatLTType 0 := .inr ⟨rfl,rfl,rfl⟩

abbrev auxPrior := .point NatWitnessCharAux.auxPoint :: p2Prior
abbrev auxContext := publishPoint p2Context NatWitnessCharAux.auxPoint
abbrev charOfNatPrior := .point ofNatPoint :: auxPrior
abbrev charOfNatContext := publishPoint auxContext ofNatPoint

theorem reachesAux : Admits auxPrior auxContext := by
  have v := chainSlots.valid.valid.valT
  have c := u32Slots.ctor
  have pr : StringWitnessCharTheoremPrefix.privContext.1.constType 349 0 NatWitnessCharOfNat.auxPrivateType 0 :=
    .inr ⟨rfl,rfl,rfl⟩
  have s : NatWitnessCharAux.AuxSlots p2Context :=
    ⟨by readWitnessFinNeeds,by readWitnessNumerals,rfl,by witnessNatSupport p2Context,v,
      by have := charTy; keepWitnessRead,by have := charMk; keepWitnessRead,
      by keepWitnessRead,by have := bvBound; keepWitnessRead,by keepWitnessRead,
      NatWitnessCharSize.convSize sizeSlots,NatWitnessCharConv.convValid chainSlots⟩
  witnessPoint reachesP2 (NatWitnessCharAux.auxStep s)

theorem reachesCharOfNat : Admits charOfNatPrior charOfNatContext := by
  have pp : NatWitnessCharConv.ProofReads auxContext := by readProofs
  have ct := u32Slots.ctor
  have d : NatDivPrefix.diteContext.1.constType 166 1 (DiteWitness.diteType 155) 0 :=
    .inr ⟨rfl,rfl,rfl⟩
  have df : NatDivPrefix.decContext.1.constType 162 0 DecidableClass.formerType 0 :=
    .inr ⟨_,.head _,rfl,rfl,rfl⟩
  have nt : NatDivPrefix.notContext.1.constType 155 0 (.pi (.sort .zero) (.sort .zero)) 0 :=
    .inr ⟨rfl,rfl,rfl⟩
  have lt : NatDivDeciderPrefix.decLtContext.1.constType 178 0 NatDec.decLtType 0 :=
    .inr ⟨rfl,rfl,rfl⟩
  have a : andContext.1.constType 334 0 NatWitnessAnd.formerType 0 := .inr ⟨_,.head _,rfl,rfl,rfl⟩
  have o : orContext.1.constType 337 0 NatWitnessOr.formerType 0 := .inr ⟨_,.head _,rfl,rfl,rfl⟩
  have ci : StringWitnessCharTheoremPrefix.decOrContext.1.constType 346 0 NatWitnessCharOfNat.orInstType 0 :=
    .inr ⟨rfl,rfl,rfl⟩
  have ai : StringWitnessCharTheoremPrefix.decAndContext.1.constType 343 0 NatWitnessCharOfNat.andInstType 0 :=
    .inr ⟨rfl,rfl,rfl⟩
  have p1 : StringWitnessCharTheoremPrefix.p1Context.1.constType 351 0 NatWitnessCharOfNat.proof1Type 0 :=
    .inr ⟨rfl,rfl,rfl⟩
  have s : NatWitnessCharOfNat.Needs auxContext :=
    ⟨by readWitnessFinNeeds,by readWitnessNumerals,rfl,by witnessNatSupport auxContext,
      by have := charTy; keepWitnessRead,by have := charMk; keepWitnessRead,
      by keepWitnessRead,by have := bvBound; keepWitnessRead,pp.valid.valT,
      by keepWitnessRead,by keepWitnessRead,by keepWitnessRead,by keepWitnessRead,by keepWitnessRead,
      by keepWitnessRead,by keepWitnessRead,by keepWitnessRead,.inr ⟨rfl,rfl,rfl⟩,by keepWitnessRead,
      .inl (.inr ⟨rfl,rfl,rfl⟩),NatWitnessCharConv.convDec pp.valid,NatWitnessCharConv.convProof pp⟩
  witnessPoint reachesAux (NatWitnessCharOfNat.ofNatStep s)

theorem names : canonical charOfNatPrior 201 = some ConLeche.charName ∧
    canonical charOfNatPrior 211 = some ConLeche.charOfNatName := by decide

private local instance (d : Declaration) : Decidable (Covered d) := by
  cases d <;> unfold Covered <;> infer_instance
private local instance (d : Declaration) : Decidable (ArithmeticCovered d) := by
  cases d <;> unfold ArithmeticCovered <;> infer_instance
private local instance (d : Declaration) : Decidable (StringCovered d) := by
  cases d <;> unfold StringCovered <;> infer_instance

theorem covered : ∀ d ∈ charOfNatPrior, StringCovered d := by decide

end VLean.TermAdmission.StringWitnessCharCompletion
