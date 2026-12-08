/- The admitted theorem dependencies of Nat.div. The successor inequality
   uses the exported proof chain. The no-confusion and division-fuel proofs
   still use separately named object-language axioms. -/
import Proof.TermAdmission.NatDivisionClassPrefix
import Proof.TermAdmission.NatDivisionFuel
import Proof.TermAdmission.NatDivisionNoConfusion
import Proof.TermAdmission.NatDivisionLtSuccReal
import Proof.TermAdmission.NatAddOneUnfold

set_option autoImplicit false
set_option maxRecDepth 100000
namespace VLean.TermAdmission.NatDivTheoremPrefix
open Core Core.Admission Core.Families
open Core.Recursive (baseFull)
open Core.Families.Example.Natural (N L)
open NatAddWitness (freshIndex freshName)
open NatDivClassPrefix (hsubInstPrior hsubInstContext reachesHSubInst)
open NatShiftHelper (operatorType adapterType)
open Core.Families.Example.Equality.Relocated renaming block → eqBlock, member → eqMember, constructor → eqCtor

local macro "keepRead" : tactic => `(tactic| repeat' first | assumption | apply Or.inl)

abbrev eqPrior := .family eqBlock :: hsubInstPrior
abbrev eqContext := published (Reserved.roles (canonical hsubInstPrior)) hsubInstContext eqBlock

private abbrev eqEntries : List Entry :=
  [⟨eqMember.former,.former 0,1⟩,⟨eqCtor.toConstant,.ctor 0 0,1⟩,⟨eqMember.recursor,.recursor 0,2⟩]

theorem reachesEq : Admits eqPrior eqContext := by
  refine .family reachesHSubInst ?_ ?_ (fun _ _ _ => by decide) (Core.Families.Example.Equality.Relocated.admission _ _ _)
  · intro e mem
    change e ∈ eqEntries at mem
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at mem
    rcases mem with rfl | rfl | rfl <;> exact freshIndex reachesHSubInst (by decide)
  · apply NatBleWitness.freshFamilyNames
    intro e mem
    change e ∈ eqEntries at mem
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at mem
    rcases mem with rfl | rfl | rfl <;> decide

theorem nat : NatAddWitnessCases.NatSlots eqContext := by
  let ns := NatDivComparePrefix.natAtBeq
  exact ⟨by have := ns.former; keepRead,by have := ns.zero; keepRead,by have := ns.succ; keepRead,
    by have := ns.recursor; keepRead⟩

private theorem eqType : eqContext.1.constType 170 1 QuotientPackage.eqType 0 := .inr ⟨_,.head _,rfl,rfl,rfl⟩
private theorem falseType : eqContext.1.constType 153 0 (.sort .zero) 0 := by
  have : NatDivPrefix.falseContext.1.constType 153 0 (.sort .zero) 0 := .inr ⟨_,.head _,rfl,rfl,rfl⟩
  keepRead
private theorem trueType : eqContext.1.constType 150 0 (.sort .zero) 0 := by
  have : NatDivPrefix.trueContext.1.constType 150 0 (.sort .zero) 0 := .inr ⟨_,.head _,rfl,rfl,rfl⟩
  keepRead

private theorem eqBool : NatBoolCases.Slots eqContext := by
  let s := NatDivPrefix.boolReads
  exact ⟨by have := s.choiceType; keepRead,by have := s.low; keepRead,
    by have := s.high; keepRead,by have := s.recursor; keepRead⟩
private theorem beqType : eqContext.1.constType 26 0 NatBeqPoint.beqType 0 := by
  have : NatDivComparePrefix.beqContext.1.constType 26 0 NatBeqPoint.beqType 0 := .inr ⟨rfl,rfl,rfl⟩
  keepRead

private theorem noConfusionNeeds : NatDivNoConfusion.Slots eqContext :=
  ⟨nat,eqType,eqBool,beqType,falseType,trueType⟩

abbrev noConfProxyPrior := .point NatDivNoConfusion.proxy :: eqPrior
abbrev noConfProxyContext := publishPoint eqContext NatDivNoConfusion.proxy
abbrev noConfPrior := .point NatDivNoConfusion.point :: noConfProxyPrior
abbrev noConfContext := publishPoint noConfProxyContext NatDivNoConfusion.point

theorem reachesNoConfProxy : Admits noConfProxyPrior noConfProxyContext :=
  .point reachesEq (freshName (by decide))
    (NatDivNoConfusion.proxyStep noConfusionNeeds (freshIndex reachesEq (by decide))
      (fun h => ((by decide : NatDivNoConfusion.proxy.name ∉ Reserved.protectedNames) h).elim))
theorem reachesNoConf : Admits noConfPrior noConfContext := by
  let d := NatDivNoConfusion.proxy
  let s := noConfusionNeeds
  have read : NatDivNoConfusion.Slots noConfProxyContext :=
    ⟨s.nat.point d,.inl s.eq,⟨.inl s.bool.choiceType,.inl s.bool.low,.inl s.bool.high,.inl s.bool.recursor⟩,
      .inl s.beq,.inl s.falseTy,.inl s.trueTy⟩
  exact .point reachesNoConfProxy (freshName (by decide))
    (NatDivNoConfusion.step read (freshIndex reachesNoConfProxy (by decide)) (.inr ⟨rfl,rfl,rfl⟩)
       (fun h => ((by decide : NatDivNoConfusion.point.name ∉ Reserved.protectedNames) h).elim))

private theorem natAfter : NatAddWitnessCases.NatSlots noConfContext :=
  (nat.point NatDivNoConfusion.proxy).point NatDivNoConfusion.point

private theorem liftedLe : NatDec.LeSlots 21 noConfContext := by
  let s := NatDivDeciderPrefix.ltFacts.dec.le
  exact ⟨natAfter.former,by have := s.bool; keepRead,by have := s.refl; keepRead,
    by have := s.ble; keepRead,by have := s.leFormer; keepRead,by have := s.leInst; keepRead⟩

private theorem liftedLeUnfold : NatOrderUnfold.LeUnfold noConfContext := by
  let s := NatDivDeciderPrefix.ltFacts.leUnfold
  have cl : NatWitnessLE.Slots noConfContext :=
    ⟨by have := s.cls.data; keepRead,by have := s.cls.parent; keepRead,by have := s.cls.fields; keepRead,rfl,
      by have := s.cls.former; keepRead,by have := s.cls.ctor; keepRead⟩
  exact ⟨cl,liftedLe.leFormer,by have := s.projValue; keepRead,rfl,rfl,liftedLe.leInst,
    by have := s.instValue; keepRead,rfl,rfl⟩

private theorem liftedLtUnfold : NatOrderUnfold.LtUnfold noConfContext := by
  let s := NatDivDeciderPrefix.ltFacts.ltUnfold
  have cl : NatWitnessLT.Slots noConfContext :=
    ⟨by have := s.cls.data; keepRead,by have := s.cls.parent; keepRead,by have := s.cls.fields; keepRead,rfl,
      by have := s.cls.former; keepRead,by have := s.cls.ctor; keepRead⟩
  exact ⟨cl,by have := s.projType; keepRead,by have := s.projValue; keepRead,rfl,rfl,
    by have := s.instType; keepRead,by have := s.instValue; keepRead,rfl,rfl⟩

theorem order : NatDec.LtSlots 21 noConfContext := by
  let s := NatDivDeciderPrefix.ltFacts
  exact ⟨⟨liftedLe,by have := s.dec.decF; keepRead,by have := s.dec.decC; keepRead,
    by have := s.dec.proof; keepRead⟩,by have := s.decLe; keepRead,
    liftedLtUnfold.projType,liftedLtUnfold.instType,liftedLeUnfold,liftedLtUnfold,
    by have := s.natLtValue; keepRead,by have := s.natLtType; keepRead,
    rfl,rfl,rfl,rfl,rfl,rfl,natAfter.succ⟩

private theorem numeralSlots : NatWitnessOfNat.NumeralSlots noConfContext := by
  let s := NatPredWitness.numeralSlots
  exact ⟨⟨natAfter,by have := s.basis.data; keepRead,by have := s.basis.parent; keepRead,
    by have := s.basis.fields; keepRead,rfl,by have := s.basis.former; keepRead,by have := s.basis.ctor; keepRead⟩,
    by have := s.projTypeAt; keepRead,by have := s.instTypeAt; keepRead,
    by have := s.projValueAt; keepRead,by have := s.instValueAt; keepRead,rfl,rfl,rfl,rfl⟩

theorem numeral (n : Nat) (bounded : natBounded n) :
    Core.Check noConfContext.1 noConfContext.2 (NatWitnessOfNat.numeral n) N :=
  NatWitnessOfNat.numeralTyped numeralSlots bounded rfl
    ⟨⟨1,0,_,rfl,natAfter.zero⟩,⟨2,0,_,rfl,natAfter.succ⟩⟩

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

private theorem addLevel : LInstS NatWitnessHAdd.projType [.zero,.zero,.zero] (operatorType 97 81) := by
  levelZero
private theorem addInstLevel : LInstS NatWitnessHAdd.instType [.zero] (adapterType 92 97) := by
  levelZero
private theorem subLevel : LInstS NatWitnessHSub.projType [.zero,.zero,.zero] (operatorType 107 81) := by
  levelZero
private theorem subInstLevel : LInstS NatWitnessHSub.instType [.zero] (adapterType 102 107) := by
  levelZero

private theorem outParam : NatWitnessOutParam.Slots noConfContext := by
  let s := NatWitnessOutParam.publishedSlots NatDivDeciderPrefix.decLtContext
  exact ⟨by have := s.type; keepRead,by have := s.value; keepRead,rfl,rfl⟩

private theorem hAddTy : noConfContext.1.constType 100 3 NatWitnessHAdd.projType 0 := by
  have : NatDivClassPrefix.haddProjContext.1.constType 100 3 NatWitnessHAdd.projType 0 := .inr ⟨rfl,rfl,rfl⟩
  keepRead
private theorem hAddInstTy : noConfContext.1.constType 101 1 NatWitnessHAdd.instType 0 := by
  have : NatDivClassPrefix.haddInstContext.1.constType 101 1 NatWitnessHAdd.instType 0 := .inr ⟨rfl,rfl,rfl⟩
  keepRead
private theorem addInstTy : noConfContext.1.constType 96 0 NatWitnessAdd.instType 0 := by
  have : NatDivClassPrefix.addInstContext.1.constType 96 0 NatWitnessAdd.instType 0 := .inr ⟨rfl,rfl,rfl⟩
  keepRead
private theorem hSubTy : noConfContext.1.constType 110 3 NatWitnessHSub.projType 0 := by
  have : NatDivClassPrefix.hsubProjContext.1.constType 110 3 NatWitnessHSub.projType 0 := .inr ⟨rfl,rfl,rfl⟩
  keepRead
private theorem hSubInstTy : noConfContext.1.constType 111 1 NatWitnessHSub.instType 0 := by
  have : NatDivClassPrefix.hsubInstContext.1.constType 111 1 NatWitnessHSub.instType 0 := .inr ⟨rfl,rfl,rfl⟩
  keepRead
private theorem subInstTy : noConfContext.1.constType 106 0 NatWitnessSub.instType 0 := by
  have : NatDivClassPrefix.subInstContext.1.constType 106 0 NatWitnessSub.instType 0 := .inr ⟨rfl,rfl,rfl⟩
  keepRead

theorem typedAddAt {G : Context} (h : G.1.constType 100 3 NatWitnessHAdd.projType 0)
    (i : G.1.constType 101 1 NatWitnessHAdd.instType 0) (m : G.1.constType 96 0 NatWitnessAdd.instType 0)
    (op : NatWitnessOutParam.Slots G) : NatWitnessBinary.Slots G NatDivFuel.addPin 92 97 81 :=
  ⟨baseFull (.check_const _ _ 0 _ _ _ rfl h addLevel ⟨rfl,rfl⟩),
    baseFull (.check_const _ _ 0 _ _ _ rfl i addInstLevel ⟨rfl,rfl⟩),
    NatAddWitnessCases.fixedConst m rfl rfl rfl,NatWitnessOutParam.outConv op .zero⟩

theorem typedSubAt {G : Context} (h : G.1.constType 110 3 NatWitnessHSub.projType 0)
    (i : G.1.constType 111 1 NatWitnessHSub.instType 0) (m : G.1.constType 106 0 NatWitnessSub.instType 0)
    (op : NatWitnessOutParam.Slots G) : NatWitnessBinary.Slots G NatDivFuel.subPin 102 107 81 :=
  ⟨baseFull (.check_const _ _ 0 _ _ _ rfl h subLevel ⟨rfl,rfl⟩),
    baseFull (.check_const _ _ 0 _ _ _ rfl i subInstLevel ⟨rfl,rfl⟩),
    NatAddWitnessCases.fixedConst m rfl rfl rfl,NatWitnessOutParam.outConv op .zero⟩

-- All read components here survive publishing a point at the witness slots.
-- The surrounding concrete goal fixes the context and resolves the untouched columns.
local macro "keepOrder" : tactic => `(tactic|
  (let s := order
   let leS := s.leUnfold
   let ltS := s.ltUnfold
   refine ⟨⟨⟨?_,?_,?_,?_,?_,?_⟩,?_,?_,?_⟩,?_,?_,?_,
     ⟨⟨?_,?_,?_,rfl,?_,?_⟩,?_,?_,rfl,rfl,?_,?_,rfl,rfl⟩,
     ⟨⟨?_,?_,?_,rfl,?_,?_⟩,?_,?_,rfl,rfl,?_,?_,rfl,rfl⟩,
     ?_,?_,rfl,rfl,rfl,rfl,rfl,rfl,?_⟩
   · have := s.dec.le.nat; keepRead
   · have := s.dec.le.bool; keepRead
   · have := s.dec.le.refl; keepRead
   · have := s.dec.le.ble; keepRead
   · have := s.dec.le.leFormer; keepRead
   · have := s.dec.le.leInst; keepRead
   · have := s.dec.decF; keepRead
   · have := s.dec.decC; keepRead
   · have := s.dec.proof; keepRead
   · have := s.decLe; keepRead
   · have := s.ltFormer; keepRead
   · have := s.ltInst; keepRead
   · have := leS.cls.data; keepRead
   · have := leS.cls.parent; keepRead
   · have := leS.cls.fields; keepRead
   · have := leS.cls.former; keepRead
   · have := leS.cls.ctor; keepRead
   · have := leS.projType; keepRead
   · have := leS.projValue; keepRead
   · have := leS.instType; keepRead
   · have := leS.instValue; keepRead
   · have := ltS.cls.data; keepRead
   · have := ltS.cls.parent; keepRead
   · have := ltS.cls.fields; keepRead
   · have := ltS.cls.former; keepRead
   · have := ltS.cls.ctor; keepRead
   · have := ltS.projType; keepRead
   · have := ltS.projValue; keepRead
   · have := ltS.instType; keepRead
   · have := ltS.instValue; keepRead
   · have := s.natLtValue; keepRead
   · have := s.natLtType; keepRead
   · have := s.succTy; keepRead))

local macro "keepNat" : tactic => `(tactic|
  (refine ⟨?_,?_,?_,?_⟩
   · have := natAfter.former; keepRead
   · have := natAfter.zero; keepRead
   · have := natAfter.succ; keepRead
   · have := natAfter.recursor; keepRead))

local macro "keepNumeral" t:term : tactic => `(tactic|
  (let s := numeralSlots
   exact ⟨⟨$t,by have := s.basis.data; keepRead,by have := s.basis.parent; keepRead,
       by have := s.basis.fields; keepRead,rfl,by have := s.basis.former; keepRead,
       by have := s.basis.ctor; keepRead⟩,by have := s.projTypeAt; keepRead,by have := s.instTypeAt; keepRead,
     by have := s.projValueAt; keepRead,by have := s.instValueAt; keepRead,rfl,rfl,rfl,rfl⟩))

local macro "fuelSupport" g:ident : tactic => `(tactic|
  (have n : NatAddWitnessCases.NatSlots $g :=  by keepNat
   have r : NatWitnessOfNat.NumeralSlots $g := by keepNumeral n
   have op : NatWitnessOutParam.Slots $g :=
     ⟨by have := outParam.type; keepRead,by have := outParam.value; keepRead,rfl,rfl⟩
   have f : ∀ i, natBounded i → Core.Check ($g).1 ($g).2 (NatWitnessOfNat.numeral i) N := fun i b =>
     NatWitnessOfNat.numeralTyped r b rfl ⟨⟨1,0,_,rfl,n.zero⟩,⟨2,0,_,rfl,n.succ⟩⟩
   exact ⟨n,by keepOrder,f 0 (by unfold natBounded; decide),f 1 NaturalLiteral.boundedOne,
     typedAddAt (by have := hAddTy; keepRead) (by have := hAddInstTy; keepRead)
       (by have := addInstTy; keepRead) op,
     typedSubAt (by have := hSubTy; keepRead) (by have := hSubInstTy; keepRead)
       (by have := subInstTy; keepRead) op⟩))

private theorem leReflexiveCtor : NatDivOrderPrefix.leContext.1.constType 66 0 NatLeFamily.reflType 0 :=
  .inr ⟨_,.tail _ (.head _),rfl,rfl,rfl⟩

private theorem addClassSlots : NatWitnessAdd.Slots NatDivClassPrefix.addContext :=
  NatWitnessAdd.publishedSlots _ _
private theorem hAddClassSlots : NatWitnessHAdd.Slots NatDivClassPrefix.haddContext :=
  NatWitnessHAdd.publishedSlots _ _

local macro "keepPlain" "(" g:term "," i:term "," n:term "," v:term "," t:term ")" : tactic => `(tactic|
  (have hv : ($g).1.constValue $i $v 0 := .inr ⟨rfl,rfl⟩
   have ht : ($g).1.constType $i $n $t 0 := .inr ⟨rfl,rfl,rfl⟩
   exact ⟨rfl,rfl,by keepRead,by keepRead⟩))

local macro "realLtReads" g:ident : tactic => `(tactic|
  (have nat : NatAddWitnessCases.NatSlots $g := by keepNat
   have lit : NaturalLiteral.NatColumns ($g).1 := ⟨rfl,nat.former,rfl,nat.zero,rfl,nat.succ⟩
   let r := NatAddWitness.matchRecFacts
   let z := NatAddWitness.matchZeroFacts
   have recf : NatAddGo.RecFacts $g :=
     ⟨nat,rfl,rfl,rfl,rfl,rfl,rfl,by have := r.recData; keepRead,
       by have := r.recItem; keepRead,by have := r.ctorOf; keepRead,by have := r.ctorData; keepRead,rfl,rfl⟩
   have zerof : NatAddGo.ZeroFacts $g :=
     ⟨rfl,rfl,rfl,by have := z.recItem; keepRead,by have := z.ctorOf; keepRead,
       by have := z.ctorData; keepRead,by decide⟩
   have ps : WitnessPProd.Slots $g := ⟨by have := NatAddWitness.helperSlots.prodTy; keepRead,
     by have := NatAddWitness.pprodMkType; keepRead,rfl,
     by have := NatAddWitness.pprodParent; keepRead,by have := NatAddWitness.pprodFields; keepRead,
     by have := NatAddWitness.pprodIndData; keepRead⟩
   have addV : NatDivAddPrefix.addContext.1.constValue 50 (NatAddPoint.binaryBrecValue 49) 0 :=
     .inr ⟨rfl,rfl⟩
   have addT : NatDivAddPrefix.addContext.1.constType 50 0 NatAddPoint.addType 0 :=
     .inr ⟨rfl,rfl,rfl⟩
   have fv : NatDivAddPrefix.addContext.1.constValue 49 NatAddHelper.helperValue 0 :=
     .inl (.inr ⟨rfl,rfl⟩)
   have ft : NatDivAddPrefix.addContext.1.constType 49 0 NatAddPoint.helperType 0 :=
     .inl (.inr ⟨rfl,rfl,rfl⟩)
   have u : NatAddOne.Slots $g :=
     ⟨lit,by keepNumeral nat,recf,zerof,ps,rfl,by keepRead,by keepRead,
       ⟨rfl,rfl,by keepRead,by keepRead⟩,
       by keepPlain (NatAddWitness.brecContext,14,1,NatAddBrecOn.brecVal,NatAddBrecOn.brecType),
       by keepPlain (NatAddWitness.goContext,13,1,NatAddGo.goValue,NatAddGo.goType),
       by keepPlain (NatAddWitness.matchContext,12,1,NatAddWitnessCases.MatchOne.matchValue,NatAddWitnessCases.MatchOne.matchType),
       by keepPlain (NatAddWitness.casesContext,11,1,NatAddWitnessCases.casesValue,NatAddWitnessCases.casesType)⟩
   let a := addClassSlots
   let h := hAddClassSlots
   have ca : NatWitnessAdd.Slots $g := ⟨by have := a.data; keepRead,by have := a.parent; keepRead,
     by have := a.fields; keepRead,rfl,by have := a.former; keepRead,by have := a.ctor; keepRead⟩
   have ch : NatWitnessHAdd.Slots $g := ⟨by have := h.data; keepRead,by have := h.parent; keepRead,
     by have := h.fields; keepRead,rfl,by have := h.former; keepRead,by have := h.ctor; keepRead⟩
   let prop := (show NatAddOne.Plain $g 95 1 NatWitnessAdd.projValue NatWitnessAdd.projType from
     by keepPlain (NatDivClassPrefix.addProjContext,95,1,NatWitnessAdd.projValue,NatWitnessAdd.projType))
   let inst := (show NatAddOne.Plain $g 96 0 (NatWitnessAdd.instValue 50) NatWitnessAdd.instType from
     by keepPlain (NatDivClassPrefix.addInstContext,96,0,(NatWitnessAdd.instValue 50),NatWitnessAdd.instType))
   let hprop := (show NatAddOne.Plain $g 100 3 NatWitnessHAdd.projValue NatWitnessHAdd.projType from
     by keepPlain (NatDivClassPrefix.haddProjContext,100,3,NatWitnessHAdd.projValue,NatWitnessHAdd.projType))
   let hinst := (show NatAddOne.Plain $g 101 1 NatWitnessHAdd.instValue NatWitnessHAdd.instType from
     by keepPlain (NatDivClassPrefix.haddInstContext,101,1,NatWitnessHAdd.instValue,NatWitnessHAdd.instType))
   exact ⟨by fuelSupport $g,by have := leReflexiveCtor; keepRead,
     ⟨ca,ch,prop.decl,prop.value,inst.decl,inst.value,hprop.decl,hprop.value,hinst.decl,hinst.value,
       rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,NatAddOne.addOne u⟩))

def leReflPoint := NatDivLtSucc.leReflPoint 190
abbrev leReflPrior := .point leReflPoint :: noConfPrior
abbrev leReflContext := publishPoint noConfContext leReflPoint

theorem reachesLeRefl : Admits leReflPrior leReflContext := by
  have s : NatDivLtSucc.Reads noConfContext := by realLtReads noConfContext
  exact .point reachesNoConf (freshName (by decide)) (NatDivLtSucc.leReflStep s
    (freshIndex reachesNoConf (by decide)) (by decide))

def ltAddPoint := NatDivLtSucc.ltAddPoint 930 190
abbrev ltAddPrior := .point ltAddPoint :: leReflPrior
abbrev ltAddContext := publishPoint leReflContext ltAddPoint

theorem reachesLtAdd : Admits ltAddPrior ltAddContext := by
  have s : NatDivLtSucc.Reads leReflContext := by realLtReads leReflContext
  exact .point reachesLeRefl (freshName (by decide)) (NatDivLtSucc.ltAddStep s
    (freshIndex reachesLeRefl (by decide)) (.inr ⟨rfl,rfl,rfl⟩) (by decide))

def ltPoint := NatDivLtSucc.ltSuccPoint 188 930
abbrev ltPrior := .point ltPoint :: ltAddPrior
abbrev ltContext := publishPoint ltAddContext ltPoint

theorem reachesLt : Admits ltPrior ltContext := by
  have s : NatDivLtSucc.Reads ltAddContext := by realLtReads ltAddContext
  exact .point reachesLtAdd (freshName (by decide)) (NatDivLtSucc.ltSuccStep s
    (freshIndex reachesLtAdd (by decide)) (.inr ⟨rfl,rfl,rfl⟩) (by decide))

abbrev fuelProxyPrior := .point NatDivFuel.proxy :: ltPrior
abbrev fuelProxyContext := publishPoint ltContext NatDivFuel.proxy
abbrev fuelPrior := .point NatDivFuel.point :: fuelProxyPrior
abbrev fuelContext := publishPoint fuelProxyContext NatDivFuel.point

theorem reachesFuelProxy : Admits fuelProxyPrior fuelProxyContext := by
  have s : NatDivFuel.Slots ltContext := by fuelSupport ltContext
  exact .point reachesLt (freshName (by decide))
    (NatDivFuel.proxyStep s (freshIndex reachesLt (by decide))
      (fun h => ((by decide : NatDivFuel.proxy.name ∉ Reserved.protectedNames) h).elim))

theorem reachesFuel : Admits fuelPrior fuelContext := by
  have s : NatDivFuel.Slots fuelProxyContext := by fuelSupport fuelProxyContext
  exact .point reachesFuelProxy (freshName (by decide))
    (NatDivFuel.step s (freshIndex reachesFuelProxy (by decide)) (.inr ⟨rfl,rfl,rfl⟩)
      (fun h => ((by decide : NatDivFuel.point.name ∉ Reserved.protectedNames) h).elim))

theorem fuelSupportAt : NatDivFuel.Slots fuelContext := by fuelSupport fuelContext

theorem names : canonical fuelPrior 192 = some NatDivNoConfusion.key ∧
    canonical fuelPrior 188 = some (ConLeche.natName.str "lt_succ_self") ∧
    canonical fuelPrior 189 = some NatDivFuel.key := by decide

end VLean.TermAdmission.NatDivTheoremPrefix
