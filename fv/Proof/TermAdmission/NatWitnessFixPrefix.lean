/- The admitted prelude through the theorem dependencies of Nat.fix.go.
   The witness copies proof types, not proof terms, at theorem addresses. -/
import Proof.TermAdmission.PointStepLift
import Proof.TermAdmission.NatWitnessDeciderPrefix
import Proof.TermAdmission.NatWitnessFixProofs
import Proof.TermAdmission.NatWitnessGcd
import Proof.TermAdmission.NatWitnessLogic
import Proof.TermAdmission.NatWitnessFixGo

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000
namespace VLean.TermAdmission.NatWitnessFixPrefix
open Core Core.Admission Core.Families
open Core.Recursive (baseFull)
open Core.Families.Example.Natural (N L)
open NatAddWitness (freshIndex freshName)
open NatDivisionWitness (numeralTyped)
open NatWitnessDeciderPrefix (EagerPrior EagerContext reachesEager)

scoped macro "keepRead" : tactic => `(tactic| repeat' first | assumption | apply Or.inl)

abbrev pairPrior := .family PSigmaBlock.block :: EagerPrior
abbrev pairContext := published (Reserved.roles (canonical EagerPrior)) EagerContext PSigmaBlock.block
abbrev casesPrior := .point PSigmaCasesOn.casesPoint :: pairPrior
abbrev casesContext := publishPoint pairContext PSigmaCasesOn.casesPoint

theorem reachesPair : Admits pairPrior pairContext := by
  refine .family reachesEager ?_ ?_ (fun _ _ _ => PSigmaBlock.matched _) (PSigmaBlock.familyStep _ _ _)
  · intro e mem
    change e ∈ [PSigmaBlock.fe,PSigmaBlock.ce,PSigmaBlock.re] at mem
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at mem
    rcases mem with rfl | rfl | rfl <;> exact freshIndex reachesEager (by decide)
  · apply NatBleWitness.freshFamilyNames
    intro e mem
    change e ∈ [PSigmaBlock.fe,PSigmaBlock.ce,PSigmaBlock.re] at mem
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at mem
    rcases mem with rfl | rfl | rfl <;> decide

theorem pairFormer : pairContext.1.constType 230 2 PSigmaBlock.psigmaFormer 0 :=
  .inr ⟨_,.head _,rfl,rfl,rfl⟩
theorem pairCtor : pairContext.1.constType 231 2 (PSigmaBlock.psigmaCtor 230) 0 :=
  .inr ⟨_,.tail _ (.head _),rfl,rfl,rfl⟩
theorem pairRec : pairContext.1.constType 232 3 PSigmaBlock.recTy 0 :=
  .inr ⟨_,.tail _ (.tail _ (.head _)),rfl,rfl,rfl⟩

theorem reachesCases : Admits casesPrior casesContext :=
  .point reachesPair (freshName (by decide))
    (VLean.Core.Admission.PointStep.dispatch (PSigmaCasesOn.casesStepFor pairPrior pairFormer pairCtor pairRec (freshIndex reachesPair (by decide))))

scoped macro "orderReads" : tactic => `(tactic|
  (let s := NatDivTheoremPrefix.fuelSupportAt.order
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

local macro "numeralReads" n:term : tactic => `(tactic|
  (let s := NatPredWitness.numeralSlots
   exact ⟨⟨$n,by have := s.basis.data; keepRead,by have := s.basis.parent; keepRead,
       by have := s.basis.fields; keepRead,rfl,by have := s.basis.former; keepRead,by have := s.basis.ctor; keepRead⟩,
     by have := s.projTypeAt; keepRead,by have := s.instTypeAt; keepRead,
     by have := s.projValueAt; keepRead,by have := s.instValueAt; keepRead,rfl,rfl,rfl,rfl⟩))

private theorem eagerTy : EagerContext.1.constType 235 0 (.pi N N) 0 := .inr ⟨rfl,rfl,rfl⟩
private theorem falseTy : NatDivPrefix.falseContext.1.constType 153 0 (.sort .zero) 0 :=
  .inr ⟨_,.head _,rfl,rfl,rfl⟩
private theorem invTy : NatWitnessDeciderPrefix.InvImageContext.1.constType 234 2
    (NatWitnessInvImage.typeAt (.param 0) (.param 1)) 0 := .inr ⟨rfl,rfl,rfl⟩

local macro "fixReads" g:ident : tactic => `(tactic|
  (let raw := NatDivisionWitness.matchNat
   have n : NatAddWitnessCases.NatSlots $g :=
     ⟨by have := raw.former; keepRead,by have := raw.zero; keepRead,
       by have := raw.succ; keepRead,by have := raw.recursor; keepRead⟩
   have num : NatWitnessOfNat.NumeralSlots $g := by numeralReads n
   let os := NatWitnessOutParam.publishedSlots NatDivDeciderPrefix.decLtContext
   have out : NatWitnessOutParam.Slots $g := ⟨by have := os.type; keepRead,by have := os.value; keepRead,rfl,rfl⟩
   let cls := NatDivisionWitness.matchAdd
   exact ⟨⟨n,by orderReads,by have := invTy; keepRead⟩,by have := falseTy; keepRead,
     by have := eagerTy; keepRead,numeralTyped num rfl rfl rfl 1 NaturalLiteral.boundedOne,
     NatDivTheoremPrefix.typedAddAt (by have := cls.hProjType; keepRead) (by have := cls.hInstType; keepRead)
       (by have := cls.instType; keepRead) out⟩))

open NatWitnessFixProofs (zeroProof stepProof startProof zeroProxy stepProxy startProxy)

abbrev zeroProxyPrior := .point zeroProxy :: casesPrior
abbrev zeroProxyContext := publishPoint casesContext zeroProxy

theorem reachesZeroProxy : Admits zeroProxyPrior zeroProxyContext := by
  let r := reachesCases
  have slots : NatWitnessFixProofs.Slots casesContext := by fixReads casesContext
  exact .point r (freshName (by decide)) (VLean.Core.Admission.PointStep.dispatch (WitnessTheoremProxy.assumptionStep
    (freshIndex r (by decide)) ⟨rfl,rfl,by decide⟩ (NatWitnessFixProofs.zeroFormed slots)
    (fun h => ((by decide : zeroProxy.name ∉ Reserved.protectedNames) h).elim)))

abbrev zeroProofPrior := .point zeroProof :: zeroProxyPrior
abbrev zeroProofContext := publishPoint zeroProxyContext zeroProof

theorem reachesZeroProof : Admits zeroProofPrior zeroProofContext := by
  let r := reachesZeroProxy
  have slots : NatWitnessFixProofs.Slots zeroProxyContext := by fixReads zeroProxyContext
  exact .point r (freshName (by decide)) (VLean.Core.Admission.PointStep.dispatch (WitnessTheoremProxy.theoremStep
    (freshIndex r (by decide)) ⟨rfl,rfl,by decide⟩ (NatWitnessFixProofs.zeroFormed slots) rfl (.inr ⟨rfl,rfl,rfl⟩) NatWitnessFixProofs.zeroLevels ⟨rfl,rfl,by decide⟩
    (fun h => ((by decide : zeroProof.name ∉ Reserved.protectedNames) h).elim)))

abbrev stepProxyPrior := .point stepProxy :: zeroProofPrior
abbrev stepProxyContext := publishPoint zeroProofContext stepProxy

theorem reachesStepProxy : Admits stepProxyPrior stepProxyContext := by
  let r := reachesZeroProof
  have slots : NatWitnessFixProofs.Slots zeroProofContext := by fixReads zeroProofContext
  exact .point r (freshName (by decide)) (VLean.Core.Admission.PointStep.dispatch (WitnessTheoremProxy.assumptionStep
    (freshIndex r (by decide)) ⟨rfl,rfl,by decide⟩ (NatWitnessFixProofs.stepFormed slots)
    (fun h => ((by decide : stepProxy.name ∉ Reserved.protectedNames) h).elim)))

abbrev stepProofPrior := .point stepProof :: stepProxyPrior
abbrev stepProofContext := publishPoint stepProxyContext stepProof

theorem reachesStepProof : Admits stepProofPrior stepProofContext := by
  let r := reachesStepProxy
  have slots : NatWitnessFixProofs.Slots stepProxyContext := by fixReads stepProxyContext
  exact .point r (freshName (by decide)) (VLean.Core.Admission.PointStep.dispatch (WitnessTheoremProxy.theoremStep
    (freshIndex r (by decide)) ⟨rfl,rfl,by decide⟩ (NatWitnessFixProofs.stepFormed slots) rfl (.inr ⟨rfl,rfl,rfl⟩) NatWitnessFixProofs.stepLevels ⟨rfl,rfl,by decide⟩
    (fun h => ((by decide : stepProof.name ∉ Reserved.protectedNames) h).elim)))

abbrev startProxyPrior := .point startProxy :: stepProofPrior
abbrev startProxyContext := publishPoint stepProofContext startProxy

theorem reachesStartProxy : Admits startProxyPrior startProxyContext := by
  let r := reachesStepProof
  have slots : NatWitnessFixProofs.Slots stepProofContext := by fixReads stepProofContext
  exact .point r (freshName (by decide)) (VLean.Core.Admission.PointStep.dispatch (WitnessTheoremProxy.assumptionStep
    (freshIndex r (by decide)) ⟨rfl,rfl,by decide⟩ (NatWitnessFixProofs.startFormed slots)
    (fun h => ((by decide : startProxy.name ∉ Reserved.protectedNames) h).elim)))

abbrev startProofPrior := .point startProof :: startProxyPrior
abbrev startProofContext := publishPoint startProxyContext startProof

theorem reachesStartProof : Admits startProofPrior startProofContext := by
  let r := reachesStartProxy
  have slots : NatWitnessFixProofs.Slots startProxyContext := by fixReads startProxyContext
  exact .point r (freshName (by decide)) (VLean.Core.Admission.PointStep.dispatch (WitnessTheoremProxy.theoremStep
    (freshIndex r (by decide)) ⟨rfl,rfl,by decide⟩ (NatWitnessFixProofs.startFormed slots) rfl (.inr ⟨rfl,rfl,rfl⟩) NatWitnessFixProofs.startLevels ⟨rfl,rfl,by decide⟩
    (fun h => ((by decide : startProof.name ∉ Reserved.protectedNames) h).elim)))

theorem finalReads : NatWitnessFixProofs.Slots startProofContext := by fixReads startProofContext

theorem proofNames :
    canonical startProofPrior 236 = some NatWitnessFixProofs.zeroKey ∧
    canonical startProofPrior 238 = some NatWitnessFixProofs.stepKey ∧
    canonical startProofPrior 240 = some NatWitnessFixProofs.startKey ∧
    canonical startProofPrior 233 = some PSigmaCasesOn.casesName := by decide

abbrev goPrior := .point NatWitnessFixGo.goPoint :: startProofPrior
abbrev goContext := publishPoint startProofContext NatWitnessFixGo.goPoint
abbrev fixPrior := .point NatWitnessFixPoint.point :: goPrior
abbrev fixContext := publishPoint goContext NatWitnessFixPoint.point

private theorem falseElimTy : NatDivPrefix.elimContext.1.constType 156 1 NatDivMatch.feType 0 :=
  .inr ⟨rfl,rfl,rfl⟩
private theorem zeroProofTy : zeroProofContext.1.constType 236 1 NatWitnessFixProofs.zeroType 0 :=
  .inr ⟨rfl,rfl,rfl⟩
private theorem stepProofTy : stepProofContext.1.constType 238 1 NatWitnessFixProofs.stepType 0 :=
  .inr ⟨rfl,rfl,rfl⟩
private theorem startProofTy : startProofContext.1.constType 240 1 NatWitnessFixProofs.startType 0 :=
  .inr ⟨rfl,rfl,rfl⟩

theorem reachesGo : Admits goPrior goContext := by
  let r := reachesStartProof
  have slots : NatWitnessFixGo.Slots startProofContext :=
    ⟨finalReads.basis,by have := falseElimTy; keepRead,by have := zeroProofTy; keepRead,
      by have := stepProofTy; keepRead⟩
  exact .point r (freshName (by decide)) (VLean.Core.Admission.PointStep.dispatch (NatWitnessFixGo.goStep slots (freshIndex r (by decide))
    (fun h => ((by decide : NatWitnessFixGo.goPoint.name ∉ Reserved.protectedNames) h).elim)))

theorem reachesFix : Admits fixPrior fixContext := by
  let r := reachesGo
  have slots : NatWitnessFixPoint.Slots goContext :=
    ⟨by fixReads goContext,.inr ⟨rfl,rfl,rfl⟩,.inl startProofTy⟩
  exact .point r (freshName (by decide)) (VLean.Core.Admission.PointStep.dispatch (NatWitnessFixPoint.step slots (freshIndex r (by decide))
    (fun h => ((by decide : NatWitnessFixPoint.point.name ∉ Reserved.protectedNames) h).elim)))

theorem fixNames : canonical fixPrior 242 = some NatWitnessFixGo.goPoint.name ∧
    canonical fixPrior 243 = some NatWitnessFixPoint.point.name := by decide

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

scoped macro "readClass" : tactic => `(tactic| (
  let t := NatWitnessOutParam.publishedSlots NatDivDeciderPrefix.decLtContext
  exact ⟨by have := t.type; keepRead,by have := t.value; keepRead,rfl,rfl⟩))

scoped macro "readDiv" : tactic => `(tactic| (
  have op : NatWitnessModDivClasses.Div.hprojContext.1.constType 148 3 NatWitnessHDiv.projType 0 :=
    .inr ⟨rfl,rfl,rfl⟩
  have adapt : NatWitnessModDivClasses.Div.hinstContext.1.constType 149 1 NatWitnessHDiv.instType 0 :=
    .inr ⟨rfl,rfl,rfl⟩
  have inst : NatWitnessModDivClasses.Div.instDivContext.1.constType 144 0 NatWitnessDiv.instType 0 :=
    .inr ⟨rfl,rfl,rfl⟩
  exact ⟨baseFull (.check_const _ _ 0 _ _ _ rfl (by keepRead) divOpLevels ⟨rfl,rfl⟩),
    baseFull (.check_const _ _ 0 _ _ _ rfl (by keepRead) divInstLevels ⟨rfl,rfl⟩),
    NatAddWitnessCases.fixedConst (by keepRead) rfl rfl rfl,NatWitnessOutParam.outConv (by readClass) .zero⟩))

scoped macro "readMod" : tactic => `(tactic| (
  have op : NatWitnessModDivClasses.hprojContext.1.constType 308 3 NatWitnessHMod.projType 0 :=
    .inr ⟨rfl,rfl,rfl⟩
  have adapt : NatWitnessModDivClasses.hinstContext.1.constType 309 1 NatWitnessHMod.instType 0 :=
    .inr ⟨rfl,rfl,rfl⟩
  have inst : NatWitnessModDivClasses.instModContext.1.constType 304 0 NatWitnessMod.instType 0 :=
    .inr ⟨rfl,rfl,rfl⟩
  exact ⟨baseFull (.check_const _ _ 0 _ _ _ rfl (by keepRead) modOpLevels ⟨rfl,rfl⟩),
    baseFull (.check_const _ _ 0 _ _ _ rfl (by keepRead) modInstLevels ⟨rfl,rfl⟩),
    NatAddWitnessCases.fixedConst (by keepRead) rfl rfl rfl,NatWitnessOutParam.outConv (by readClass) .zero⟩))

local macro "readPair" : tactic => `(tactic| exact
  ⟨by
    let r := NatDivisionWitness.matchNat
    exact ⟨by have := r.former; keepRead,by have := r.zero; keepRead,by have := r.succ; keepRead,
      by have := r.recursor; keepRead⟩,
    by have := pairFormer; keepRead,by have := pairCtor; keepRead,
    by
      have : casesContext.1.constType 233 3 PSigmaCasesOn.casesType 0 := .inr ⟨rfl,rfl,rfl⟩
      keepRead,
    rfl,rfl⟩)

local macro "readRecursion" g:ident : tactic => `(tactic| (
  have f : NatWitnessFixProofs.Slots $g := by fixReads $g
  have pair : NatWitnessPSigmaNat.Slots $g := by readPair
  have num : NatWitnessOfNat.NumeralSlots $g := by numeralReads pair.nat
  have fixTy : fixContext.1.constType 243 2 (NatWitnessFixTypes.fixTypeAt (.param 0) (.param 1)) 0 := .inr ⟨rfl,rfl,rfl⟩
  have eq : NatDivTheoremPrefix.eqContext.1.constType 170 1 QuotientPackage.eqType 0 := .inr ⟨_,.head _,rfl,rfl,rfl⟩
  have nt : NatDivPrefix.notContext.1.constType 155 0 (.pi (.sort .zero) (.sort .zero)) 0 := .inr ⟨rfl,rfl,rfl⟩
  have dt : NatDivPrefix.diteContext.1.constType 166 1 (DiteWitness.diteType 155) 0 :=
    .inr ⟨rfl,rfl,rfl⟩
  have dn : NatWitnessDeciderPrefix.NatInstContext.1.constType 194 0
      (NatWitnessDecEqAlias.instanceType false) 0 := .inr ⟨rfl,rfl,rfl⟩
  have read : NatWitnessDecEqAlias.InstanceSlots false $g := by
    have aty : NatWitnessDeciderPrefix.AliasContext.1.constType 131 1
        (NatWitnessDecEqAlias.typeAt (.param 0)) 0 := .inr ⟨rfl,rfl,rfl⟩
    have aval : NatWitnessDeciderPrefix.AliasContext.1.constValue 131
        (NatWitnessDecEqAlias.valueAt (.param 0)) 0 := .inr ⟨rfl,rfl⟩
    have dnTy : NatWitnessDeciderPrefix.NatDecContext.1.constType 127 0 (NatWitnessDecEq.decType false) 0 :=
      .inr ⟨rfl,rfl,rfl⟩
    exact ⟨by keepRead,by keepRead,rfl,rfl,pair.nat.former,by keepRead⟩
  exact ⟨⟨pair,by keepRead⟩,f.basis,by readDiv,by readMod,
    numeralTyped num rfl rfl rfl 0 (by unfold natBounded; decide),
    numeralTyped num rfl rfl rfl 2 NaturalLiteral.boundedTwo,
    by keepRead,by keepRead,by keepRead,read,by keepRead⟩))

open NatWitnessPairRecursion (proofPoint proxyPoint proofType proofFormed)

private local instance (d : Declaration) : Decidable (Covered d) := by
  cases d <;> unfold Covered <;> infer_instance
private local instance (d : Declaration) : Decidable (ArithmeticCovered d) := by
  cases d <;> unfold ArithmeticCovered <;> infer_instance

abbrev gcdProxyPrior := .point (proxyPoint false) :: fixPrior
abbrev gcdProxyContext := publishPoint fixContext (proxyPoint false)
abbrev gcdProofPrior := .point (proofPoint false) :: gcdProxyPrior
abbrev gcdProofContext := publishPoint gcdProxyContext (proofPoint false)
abbrev gcdWorkerPrior := .point NatWitnessGcd.unary :: gcdProofPrior
abbrev gcdWorkerContext := publishPoint gcdProofContext NatWitnessGcd.unary
abbrev gcdPrior := .point NatWitnessGcd.point :: gcdWorkerPrior
abbrev gcdContext := publishPoint gcdWorkerContext NatWitnessGcd.point

theorem reachesGcdProxy : Admits gcdProxyPrior gcdProxyContext := by
  let r := reachesFix
  have slots : NatWitnessPairRecursion.Slots fixContext := by readRecursion fixContext
  exact .point r (freshName (by decide)) (VLean.Core.Admission.PointStep.dispatch (WitnessTheoremProxy.assumptionStep
    (freshIndex r (by decide)) ⟨rfl,rfl,by decide⟩ (proofFormed slots false)
    (fun h => ((by decide : (proxyPoint false).name ∉ Reserved.protectedNames) h).elim)))

theorem reachesGcdProof : Admits gcdProofPrior gcdProofContext := by
  let r := reachesGcdProxy
  have slots : NatWitnessPairRecursion.Slots gcdProxyContext := by readRecursion gcdProxyContext
  exact .point r (freshName (by decide)) (VLean.Core.Admission.PointStep.dispatch (WitnessTheoremProxy.theoremStep
    (freshIndex r (by decide)) ⟨rfl,rfl,by decide⟩ (proofFormed slots false) rfl (.inr ⟨rfl,rfl,rfl⟩)
    (.linsts_skip _ _ rfl rfl) ⟨rfl,rfl,by decide⟩
    (fun h => ((by decide : (proofPoint false).name ∉ Reserved.protectedNames) h).elim)))

theorem reachesGcdWorker : Admits gcdWorkerPrior gcdWorkerContext := by
  let r := reachesGcdProof
  have slots : NatWitnessGcd.Slots gcdProofContext := ⟨by readRecursion gcdProofContext,.inr ⟨rfl,rfl,rfl⟩⟩
  exact .point r (freshName (by decide)) (VLean.Core.Admission.PointStep.dispatch (NatWitnessGcd.unaryStep slots (freshIndex r (by decide))
    (fun _ => by decide)))

theorem reachesGcd : Admits gcdPrior gcdContext := by
  let r := reachesGcdWorker
  exact .point r (freshName (by decide)) (VLean.Core.Admission.PointStep.dispatch (NatWitnessGcd.step (by readPair) (.inr ⟨rfl,rfl,rfl⟩)
    (freshIndex r (by decide)) (fun _ => by decide)))

theorem gcdName : canonical gcdPrior 247 = some ConLeche.natGcdName := by decide
theorem gcdCovered : ∀ d ∈ gcdPrior, ArithmeticCovered d := by decide

abbrev bitProxyPrior := .point (proxyPoint true) :: gcdPrior
abbrev bitProxyContext := publishPoint gcdContext (proxyPoint true)
abbrev bitProofPrior := .point (proofPoint true) :: bitProxyPrior
abbrev bitProofContext := publishPoint bitProxyContext (proofPoint true)
abbrev bitWorkerPrior := .point NatWitnessBitwise.unaryPoint :: bitProofPrior
abbrev bitWorkerContext := publishPoint bitProofContext NatWitnessBitwise.unaryPoint
abbrev bitPrior := .point NatWitnessLogic.bitwise :: bitWorkerPrior
abbrev bitContext := publishPoint bitWorkerContext NatWitnessLogic.bitwise
abbrev landPrior := .point (NatWitnessLogic.logic false) :: bitPrior
abbrev landContext := publishPoint bitContext (NatWitnessLogic.logic false)
abbrev lorPrior := .point (NatWitnessLogic.logic true) :: landPrior
abbrev lorContext := publishPoint landContext (NatWitnessLogic.logic true)

theorem reachesBitProxy : Admits bitProxyPrior bitProxyContext := by
  let r := reachesGcd
  have slots : NatWitnessPairRecursion.Slots gcdContext := by readRecursion gcdContext
  exact .point r (freshName (by decide)) (VLean.Core.Admission.PointStep.dispatch (WitnessTheoremProxy.assumptionStep
    (freshIndex r (by decide)) ⟨rfl,rfl,by decide⟩ (proofFormed slots true)
    (fun h => ((by decide : (proxyPoint true).name ∉ Reserved.protectedNames) h).elim)))

theorem reachesBitProof : Admits bitProofPrior bitProofContext := by
  let r := reachesBitProxy
  have slots : NatWitnessPairRecursion.Slots bitProxyContext := by readRecursion bitProxyContext
  exact .point r (freshName (by decide)) (VLean.Core.Admission.PointStep.dispatch (WitnessTheoremProxy.theoremStep
    (freshIndex r (by decide)) ⟨rfl,rfl,by decide⟩ (proofFormed slots true) rfl (.inr ⟨rfl,rfl,rfl⟩)
    (.linsts_skip _ _ rfl rfl) ⟨rfl,rfl,by decide⟩
    (fun h => ((by decide : (proofPoint true).name ∉ Reserved.protectedNames) h).elim)))

private theorem bitSlots : NatWitnessBitwise.Slots bitProofContext := by
  have recs : NatWitnessPairRecursion.Slots bitProofContext := by readRecursion bitProofContext
  have num : NatWitnessOfNat.NumeralSlots bitProofContext := by numeralReads recs.fix.pairs.nat
  let b := NatDivPrefix.boolReads
  let cls := NatDivisionWitness.matchAdd
  have decB : NatWitnessDeciderPrefix.BoolInstContext.1.constType 195 0
      (NatWitnessDecEqAlias.instanceType true) 0 := .inr ⟨rfl,rfl,rfl⟩
  have d : NatDivPrefix.decideContext.1.constType 165 0 DecidableClass.projType 0 :=
    .inr ⟨rfl,rfl,rfl⟩
  have read : NatWitnessDecEqAlias.InstanceSlots true bitProofContext := by
    have aty : NatWitnessDeciderPrefix.AliasContext.1.constType 131 1
        (NatWitnessDecEqAlias.typeAt (.param 0)) 0 := .inr ⟨rfl,rfl,rfl⟩
    have aval : NatWitnessDeciderPrefix.AliasContext.1.constValue 131
        (NatWitnessDecEqAlias.valueAt (.param 0)) 0 := .inr ⟨rfl,rfl⟩
    have dbTy : NatWitnessDeciderPrefix.BoolDecContext.1.constType 130 0 (NatWitnessDecEq.decType true) 0 :=
      .inr ⟨rfl,rfl,rfl⟩
    exact ⟨by keepRead,by keepRead,rfl,rfl,by have := b.choiceType; keepRead,by keepRead⟩
  exact ⟨recs,NatDivTheoremPrefix.typedAddAt (by have := cls.hProjType; keepRead)
      (by have := cls.hInstType; keepRead) (by have := cls.instType; keepRead) (by readClass),
    numeralTyped num rfl rfl rfl 1 NaturalLiteral.boundedOne,
    by have := b.choiceType; keepRead,by have := b.low; keepRead,by have := b.high; keepRead,
    by keepRead,read,by keepRead,.inr ⟨rfl,rfl,rfl⟩⟩

theorem reachesBitWorker : Admits bitWorkerPrior bitWorkerContext := by
  let r := reachesBitProof
  exact .point r (freshName (by decide)) (VLean.Core.Admission.PointStep.dispatch (NatWitnessBitwise.unaryStep bitSlots (freshIndex r (by decide))
    (fun _ => by decide)))

theorem reachesBit : Admits bitPrior bitContext := by
  let r := reachesBitWorker
  exact .point r (freshName (by decide)) (VLean.Core.Admission.PointStep.dispatch (NatWitnessLogic.bitwiseStep (by readPair) (.inl bitSlots.bool)
    (.inr ⟨rfl,rfl,rfl⟩) (freshIndex r (by decide)) (fun _ => by decide)))

theorem reachesLand : Admits landPrior landContext := by
  let r := reachesBit
  have p : NatWitnessPSigmaNat.Slots bitContext := by readPair
  have b : NatWitnessDeciderPrefix.AndContext.1.constType 199 0 NatWitnessBitwise.opT 0 :=
    .inr ⟨rfl,rfl,rfl⟩
  exact .point r (freshName (by decide)) (VLean.Core.Admission.PointStep.dispatch (NatWitnessLogic.logicStep false p.nat (by keepRead)
    (.inr ⟨rfl,rfl,rfl⟩) (freshIndex r (by decide)) (fun _ => by decide)))

theorem reachesLor : Admits lorPrior lorContext := by
  let r := reachesLand
  have p : NatWitnessPSigmaNat.Slots landContext := by readPair
  have b : NatWitnessDeciderPrefix.OrContext.1.constType 220 0 NatWitnessBitwise.opT 0 :=
    .inr ⟨rfl,rfl,rfl⟩
  exact .point r (freshName (by decide)) (VLean.Core.Admission.PointStep.dispatch (NatWitnessLogic.logicStep true p.nat (by keepRead)
    (.inl (.inr ⟨rfl,rfl,rfl⟩)) (freshIndex r (by decide)) (fun _ => by decide)))

theorem landName : canonical landPrior 253 = some ConLeche.natLandName := by decide
theorem lorName : canonical lorPrior 254 = some ConLeche.natLorName := by decide
theorem landCovered : ∀ d ∈ landPrior, ArithmeticCovered d := by decide
theorem lorCovered : ∀ d ∈ lorPrior, ArithmeticCovered d := by decide

end VLean.TermAdmission.NatWitnessFixPrefix
