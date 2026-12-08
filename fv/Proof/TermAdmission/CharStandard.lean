/- An authentic Char family admitted without any object-language axioms.
   This history deliberately stops before the exported Char.ofNat definition. -/
import Proof.TermAdmission.NatPowWitness
import Proof.TermAdmission.NatLeFamily
import Proof.TermAdmission.NatWitnessBitVecOps
import Proof.TermAdmission.NatWitnessValidChar
import Proof.TermAdmission.StringInstallation
import Proof.TermAdmission.PublicAxiomCorollaries

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000
namespace VLean.TermAdmission.CharStandard
open Core Core.Admission Core.Families
open Core.Families.Example.Natural (N L)
open NatPowWitness (powPrior powContext reachesPow)
open NatAddWitness (freshIndex freshName)
open NatWitnessBitVecOps
open NatWitnessValidChar (natPoint u32Point natStep u32Step)

theorem freshFamily {G : Context} {prior : List Declaration} (reached : Admits prior G)
    {b : Block} (ok : b.entries.all
      (fun e => !(historyEntries prior |>.map Prod.fst).contains e.constant.index) = true) :
    ∀ e ∈ b.entries, Fresh G e.constant.index := by
  intro e mem
  apply freshIndex reached
  intro hit
  have off := List.all_eq_true.mp ok e mem
  rw [List.contains_iff_mem.mpr hit] at off
  contradiction

theorem newFamily {prior : List Declaration} {b : Block} (ok :
    (Declaration.family b).constants.all
      (fun p => !(historyEntries prior |>.map Prod.snd).contains p.2) = true) :
    NewNames prior (.family b) := by
  intro x hx d hd y hy equal
  have a : y ∈ historyEntries prior := List.mem_flatMap.mpr ⟨d,hd,hy⟩
  have yes := List.mem_map_of_mem (f := Prod.snd) a
  have off := List.all_eq_true.mp ok x hx
  rw [equal,List.contains_iff_mem.mpr yes] at off
  contradiction

local macro "witnessFamily" r:ident step:term : tactic => `(tactic|
  exact .family $r (freshFamily $r (by decide)) (newFamily (by decide)) (fun _ _ _ => by decide) $step)
local macro "witnessPoint" r:ident step:term : tactic => `(tactic|
  exact .point $r (freshName (by decide)) ($step (freshIndex $r (by decide)) (by decide)))

private theorem numeralTyped {G : Context} (s : NatWitnessOfNat.NumeralSlots G)
    (addr : G.1.natAddress 0 = true) (low : G.1.natCtorAddress 1 = some false)
    (high : G.1.natCtorAddress 2 = some true)
    (n : Nat) (bounded : natBounded n) : Core.Check G.1 G.2 (NatWitnessOfNat.numeral n) N :=
  NatWitnessOfNat.numeralTyped s bounded addr
    ⟨⟨1,0,_,low,s.basis.nat.zero⟩,⟨2,0,_,high,s.basis.nat.succ⟩⟩

local macro "keepWitnessRead" : tactic => `(tactic| repeat' first | assumption | apply Or.inl)

local macro "readWitnessNat" : tactic => `(tactic|
  (let raw := NatAddWitnessCases.natSlotsBefore
   exact ⟨by have := raw.former; keepWitnessRead,by have := raw.zero; keepWitnessRead,
     by have := raw.succ; keepWitnessRead,by have := raw.recursor; keepWitnessRead⟩))

local macro "readWitnessNumerals" : tactic => `(tactic|
  (let s := NatMulWitness.mulNumeralSlots
   exact ⟨⟨by readWitnessNat,by have := s.basis.data; keepWitnessRead,by have := s.basis.parent; keepWitnessRead,
       by have := s.basis.fields; keepWitnessRead,rfl,by have := s.basis.former; keepWitnessRead,
       by have := s.basis.ctor; keepWitnessRead⟩,
     by have := s.projTypeAt; keepWitnessRead,by have := s.instTypeAt; keepWitnessRead,
     by have := s.projValueAt; keepWitnessRead,by have := s.instValueAt; keepWitnessRead,rfl,rfl,rfl,rfl⟩))

abbrev lePrior := .family NatLeFamily.block :: powPrior
abbrev leRoles := Reserved.roles (canonical powPrior)
abbrev leContext := published leRoles powContext NatLeFamily.block
abbrev ltPrior := .point NatLt.ltPoint :: lePrior
abbrev ltContext := publishPoint leContext NatLt.ltPoint
abbrev ltClassPrior := .family NatWitnessLT.block :: ltPrior
abbrev ltClassContext := published (Reserved.roles (canonical ltPrior)) ltContext NatWitnessLT.block
abbrev ltProjPrior := .point NatWitnessLT.projPoint :: ltClassPrior
abbrev ltProjContext := publishPoint ltClassContext NatWitnessLT.projPoint
abbrev ltInstPrior := .point NatWitnessLT.instPoint :: ltProjPrior
abbrev ltInstContext := publishPoint ltProjContext NatWitnessLT.instPoint
abbrev opPrior := .point NatWitnessOutParam.opPoint :: ltInstPrior
abbrev opContext := publishPoint ltInstContext NatWitnessOutParam.opPoint

private theorem natBeforeLe : NatAddWitnessCases.NatSlots powContext := by readWitnessNat

theorem reachesLe : Admits lePrior leContext := by
  witnessFamily reachesPow (NatLeFamily.familyStep natBeforeLe.former natBeforeLe.succ (by decide) (by decide))

theorem reachesLt : Admits ltPrior ltContext := by
  have n := natBeforeLe.published leRoles NatLeFamily.block
  have f : leContext.1.constType 65 0 NatLeFamily.formerType 0 := NatLeFamily.storedF (roles := leRoles) (.head _)
  witnessPoint reachesLe (NatLt.step ⟨n.former,n.succ,f⟩)

theorem reachesLtClass : Admits ltClassPrior ltClassContext := by
  witnessFamily reachesLt (NatWitnessLT.familyStep _ _)

private theorem ltClassSlots : NatWitnessLT.Slots ltClassContext := NatWitnessLT.publishedSlots _ _

theorem reachesLtProj : Admits ltProjPrior ltProjContext := by
  witnessPoint reachesLtClass (NatWitnessLT.projStep ltClassSlots)

theorem reachesLtInst : Admits ltInstPrior ltInstContext := by
  have t : ltContext.1.constType 70 0 NatLt.ltType 0 := .inr ⟨rfl,rfl,rfl⟩
  have s : NatWitnessLT.InstSlots ltProjContext :=
    ⟨ltClassSlots.point (by decide),by have := natBeforeLe.former; keepWitnessRead,by keepWitnessRead⟩
  witnessPoint reachesLtProj (NatWitnessLT.instStep s)

theorem reachesOut : Admits opPrior opContext := by
  witnessPoint reachesLtInst (NatWitnessOutParam.step)

local macro "readWitnessOut" : tactic => `(tactic|
  (let a := NatWitnessOutParam.publishedSlots ltInstContext
   exact ⟨by have := a.type; keepWitnessRead,by have := a.value; keepWitnessRead,rfl,rfl⟩))

private theorem natAfterPow : powContext.1.constType 0 0 (.sort L) 0 :=
  (show NatAddWitnessCases.NatSlots powContext from by readWitnessNat).former
private theorem ltp : ltProjContext.1.constType 79 1 NatWitnessLT.projType 0 := .inr ⟨rfl,rfl,rfl⟩
private theorem lti : ltInstContext.1.constType 80 0 NatWitnessLT.instType 0 := .inr ⟨rfl,rfl,rfl⟩

local macro "readWitnessFinNeeds" : tactic => `(tactic|
  exact ⟨by have := natAfterPow; keepWitnessRead,by have := ltp; keepWitnessRead,by have := lti; keepWitnessRead⟩)

abbrev natPowPrior := .family NatWitnessNatPow.block :: opPrior
abbrev natPowContext := published (Reserved.roles (canonical opPrior)) opContext NatWitnessNatPow.block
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
  witnessFamily reachesOut (NatWitnessNatPow.familyStep _ _ (by have := natAfterPow; keepWitnessRead))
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

local macro "readWitnessPow" g:term : tactic => `(tactic| (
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

abbrev andPrior := .family NatWitnessAnd.block :: u32NatPrior
abbrev andContext := published (Reserved.roles (canonical u32NatPrior)) u32NatContext NatWitnessAnd.block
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
  witnessFamily reachesUIntToNat (NatWitnessAnd.familyStep _ _)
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

private local instance (d : Declaration) : Decidable (Covered d) := by
  cases d <;> unfold Covered <;> infer_instance
private local instance (d : Declaration) : Decidable (ArithmeticCovered d) := by
  cases d <;> unfold ArithmeticCovered <;> infer_instance
private local instance (d : Declaration) : Decidable (StringCovered d) := by
  cases d <;> unfold StringCovered <;> infer_instance

theorem covered : ∀ d ∈ charPrior, StringCovered d := by decide

private def axiomFree : Declaration → Bool
  | .point ⟨_,_,_,_,.axiomDecl⟩ => false
  | _ => true

private theorem noObjectAxioms (p : Point) (mem : Declaration.point p ∈ charPrior) :
    p.value ≠ .axiomDecl := by
  have all : charPrior.all axiomFree = true := by decide
  have h := List.all_eq_true.mp all _ mem
  intro eq
  cases p with
  | mk i name us type value =>
    change value = .axiomDecl at eq
    subst value
    cases h

theorem standard : StandardAxiomsOnly charPrior := by
  intro later p prior hyp ax
  have mem : Declaration.point p ∈ charPrior := hyp ▸ List.mem_append_right _ (.head _)
  exact (noObjectAxioms p mem ax).elim

theorem model (V : Type _) [ConLeche.SetTheory V] (accepted : StringCertificate.Accepted) :
    ∃ model, ConLeche.IsModel V model (· ∈ ConLeche.constantsOf (translate charPrior)) :=
  StringCertificate.soundnessWithCheckedPrelude V charContext ⟨charPrior,reachesChar⟩ covered
    (standardAxiomsOnly_hypothesis V standard) accepted

/-- The extra String coverage is exercised by the exact Char block even
without nonstandard axioms. This prefix does not admit Char.ofNat or String. -/
theorem witness (V : Type _) [ConLeche.SetTheory V] :
    ∃ (Γ : Context) (h : Admitted Γ) (b : Block) (m : Member),
      Declaration.family b ∈ h.declarations ∧ b.members = [m] ∧
      m.former.name = ConLeche.charName ∧
      canonical h.declarations m.former.index = some ConLeche.charName ∧
      Γ.1.stringAddress m.former.index = some .charType ∧
      ¬ ArithmeticCovered (.family b) ∧ (∀ d ∈ h.declarations, StringCovered d) ∧
      StandardAxiomsOnly h.declarations ∧
      (StringCertificate.Accepted →
        ∃ model, ConLeche.IsModel V model (· ∈ ConLeche.constantsOf (translate h.declarations))) :=
  ⟨_,⟨charPrior,reachesChar⟩,WitnessStringFamilies.block true,WitnessStringFamilies.member true,
    .head _,rfl,rfl,authenticated.1,rfl,by decide,covered,standard,model V⟩

end VLean.TermAdmission.CharStandard
