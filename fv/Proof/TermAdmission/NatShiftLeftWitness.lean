/- An admitted history containing the exact exported shift-left definition.
The only new slots after Nat.mul are the authenticated typeclass records,
the compiler's match and fold helper, and the protected operation itself. -/
import Proof.TermAdmission.PointStepLift
import Proof.TermAdmission.NatClassWitness
import Proof.TermAdmission.NatMulWitness
import Proof.TermAdmission.NatShiftLeftWitnessRows
import Proof.TermAdmission.NatShiftLeftWitnessTypes

set_option autoImplicit false
namespace VLean.TermAdmission.NatShiftWitness
open Core Core.Admission Core.Families Core.Primitive
open Core.Recursive (baseFull)
open Core.Families.Example.Natural (N L)
open NatMulWitness (mulContext mulPrior reachesMul mulPoint)
open NatWitnessOutParam (opPoint)
open NatClassWitness (mulEntries hmEntries)
open NatAddWitness (helperBelowSucc freshName freshIndex)

private abbrev opPrior : List Declaration := .point opPoint :: mulPrior
private abbrev opContext := publishPoint mulContext opPoint
private abbrev classPrior : List Declaration := .family NatWitnessMul.block :: opPrior
private abbrev classContext := published (Reserved.roles (canonical opPrior)) opContext NatWitnessMul.block
private abbrev projPrior : List Declaration := .point NatWitnessMul.projPoint :: classPrior
private abbrev projContext := publishPoint classContext NatWitnessMul.projPoint
private def mulInst := NatWitnessMul.instPoint 35
private abbrev miPrior : List Declaration := .point mulInst :: projPrior
private abbrev miContext := publishPoint projContext mulInst
private abbrev hmPrior : List Declaration := .family NatWitnessHMul.block :: miPrior
private abbrev hmContext := published (Reserved.roles (canonical miPrior)) miContext NatWitnessHMul.block
private abbrev hpPrior : List Declaration := .point NatWitnessHMul.projPoint :: hmPrior
private abbrev hpContext := publishPoint hmContext NatWitnessHMul.projPoint
private abbrev instPrior : List Declaration := .point NatWitnessHMul.instPoint :: hpPrior
private abbrev instContext := publishPoint hpContext NatWitnessHMul.instPoint
private abbrev matchPrior : List Declaration := .point matchPoint :: instPrior
private abbrev matchContext := publishPoint instContext matchPoint

private def classSlots : NatShiftHelper.ClassSlots := ⟨90,91,86⟩
private def fPoint := NatShiftHelper.point classSlots
private abbrev helperPrior : List Declaration := .point fPoint :: matchPrior
private abbrev helperContext := publishPoint matchContext fPoint
private abbrev shiftPrior : List Declaration := .point shiftPoint :: helperPrior
private abbrev shiftContext := publishPoint helperContext shiftPoint

local macro "keepPublished" : tactic => `(tactic| repeat' first | assumption | apply Or.inl)

private theorem reachesOp : Admits opPrior opContext :=
  .point reachesMul (freshName (by decide)) (NatWitnessOutParam.step (freshIndex reachesMul (by decide))
    (fun _ => by decide))

private theorem reachesClass : Admits classPrior classContext := by
  refine .family reachesOp ?_ ?_ (fun _ _ _ => by decide) (NatWitnessMul.familyStep _ _)
  · intro e mem
    rw [mulEntries] at mem
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at mem
    rcases mem with rfl | rfl | rfl <;> exact freshIndex reachesOp (by decide)
  · apply NatBleWitness.freshFamilyNames
    intro e mem
    rw [mulEntries] at mem
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at mem
    rcases mem with rfl | rfl | rfl <;> decide

private theorem mulSlots : NatWitnessMul.Slots classContext := NatWitnessMul.publishedSlots _ _

private theorem reachesProj : Admits projPrior projContext :=
  .point reachesClass (freshName (by decide))
    (NatWitnessMul.projStep mulSlots (freshIndex reachesClass (by decide)) (fun _ => by decide))

private theorem reachesMi : Admits miPrior miContext := by
  have n := NatMulWitness.mulRecFacts.nat.former
  have m : mulContext.1.constType 35 0 NatAddPoint.addType 0 := .inr ⟨rfl,rfl,rfl⟩
  have slots : NatWitnessMul.InstSlots 35 projContext :=
    ⟨mulSlots.point (by decide),by keepPublished,by keepPublished⟩
  exact .point reachesProj (freshName (by decide))
    (NatWitnessMul.instStep slots (freshIndex reachesProj (by decide)) (fun _ => by decide))

private theorem opBeforeHm : NatWitnessOutParam.Slots miContext := by
  have s := NatWitnessOutParam.publishedSlots mulContext
  exact ⟨by have := s.type; keepPublished,by have := s.value; keepPublished,rfl,rfl⟩

private theorem reachesHm : Admits hmPrior hmContext := by
  refine .family reachesMi ?_ ?_ (fun _ _ _ => by decide)
    (NatWitnessHMul.familyStep _ _ opBeforeHm (by decide))
  · intro e mem
    rw [hmEntries] at mem
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at mem
    rcases mem with rfl | rfl | rfl <;> exact freshIndex reachesMi (by decide)
  · apply NatBleWitness.freshFamilyNames
    intro e mem
    rw [hmEntries] at mem
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at mem
    rcases mem with rfl | rfl | rfl <;> decide

private theorem hmSlots : NatWitnessHMul.Slots hmContext := NatWitnessHMul.publishedSlots _ _

private theorem opAtHm : NatWitnessOutParam.Slots hmContext :=
  ⟨.inl opBeforeHm.type,opBeforeHm.value,rfl,rfl⟩

private theorem reachesHp : Admits hpPrior hpContext :=
  .point reachesHm (freshName (by decide))
    (NatWitnessHMul.projStep opAtHm hmSlots (freshIndex reachesHm (by decide)) (fun _ => by decide))

private theorem reachesInst : Admits instPrior instContext := by
  have mp : projContext.1.constType 85 1 NatWitnessMul.projType 0 := .inr ⟨rfl,rfl,rfl⟩
  have mf := mulSlots.former
  have slots : NatWitnessHMul.InstSlots hpContext :=
    ⟨hmSlots.point (by decide),opAtHm.point (by decide),by keepPublished,by keepPublished⟩
  exact .point reachesHp (freshName (by decide))
    (NatWitnessHMul.instStep slots (freshIndex reachesHp (by decide)) (fun _ => by decide))

private theorem keepMul {i u : Nat} {t : Expr} {q : Nat}
    (h : mulContext.1.constType i u t q) : instContext.1.constType i u t q := by keepPublished

private theorem instNatSlots : NatAddWitnessCases.NatSlots instContext :=
  let n := NatMulWitness.mulRecFacts.nat
  ⟨keepMul n.former,keepMul n.zero,keepMul n.succ,keepMul n.recursor⟩

private theorem instNumerals : NatWitnessOfNat.NumeralSlots instContext := by
  let s := NatMulWitness.mulNumeralSlots
  refine ⟨⟨instNatSlots,.inl (.inl s.basis.data),.inl (.inl s.basis.parent),.inl (.inl s.basis.fields),rfl,
    keepMul s.basis.former,keepMul s.basis.ctor⟩,keepMul s.projTypeAt,keepMul s.instTypeAt,?_,?_,rfl,rfl,rfl,rfl⟩
  · have := s.projValueAt; keepPublished
  · have := s.instValueAt; keepPublished

private theorem support : Core.NatSlots instContext.1 :=
  ⟨⟨1,0,_,rfl,instNatSlots.zero⟩,⟨2,0,_,rfl,instNatSlots.succ⟩⟩

private theorem matchSlots : NatMulMatch.Slots instContext :=
  ⟨instNatSlots,keepMul (NatMulWitness.keepBrecType (.inl (.inl (.inl (NatAddWitnessCases.casesAfter NatAddWitness.belowContext))))),
    instNumerals,rfl,support,rfl,rfl⟩

private theorem reachesMatch : Admits matchPrior matchContext :=
  .point reachesInst (freshName (by decide)) (matchStep matchSlots (freshIndex reachesInst (by decide))).dispatch

private theorem natAfterMatch : NatAddWitnessCases.NatSlots matchContext := instNatSlots.point matchPoint

private theorem matchNumerals : NatWitnessOfNat.NumeralSlots matchContext :=
  ⟨instNumerals.basis.point (by decide),.inl instNumerals.projTypeAt,.inl instNumerals.instTypeAt,
    .inl instNumerals.projValueAt,.inl instNumerals.instValueAt,rfl,rfl,rfl,rfl⟩

private theorem matchSupport : Core.NatSlots matchContext.1 :=
  ⟨⟨1,0,_,rfl,natAfterMatch.zero⟩,⟨2,0,_,rfl,natAfterMatch.succ⟩⟩

private theorem matchRec : NatAddGo.RecFacts matchContext :=
  let r := NatMulWitness.mulRecFacts
  ⟨natAfterMatch,rfl,rfl,rfl,rfl,rfl,rfl,.inl (.inl r.recData),.inl (.inl r.recItem),
    .inl (.inl r.ctorOf),.inl (.inl r.ctorData),rfl,rfl⟩

private theorem matchBelow : NatAddGo.BelowFacts matchContext := by
  let b := NatMulWitness.mulBelowFacts
  exact ⟨.inl (keepMul b.declared),by have := b.value; keepPublished,rfl,rfl⟩

local macro "levelZero" : tactic => `(tactic|
  repeat' first
  | exact .linsts_skip _ _ rfl rfl
  | exact .linstls_skip _ _ rfl
  | exact .linstas_nil _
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

private theorem operatorLevels :
    LInstS NatWitnessHMul.projType [.zero,.zero,.zero] (NatShiftHelper.operatorType 87 81) := by
  levelZero

private theorem adapterLevels :
    LInstS NatWitnessHMul.instType [.zero] (NatShiftHelper.adapterType 82 87) := by
  levelZero

private theorem pickNumeral (n : Nat) (bounded : Core.natBounded n) :
    Core.Check matchContext.1 matchContext.2 (NatWitnessOfNat.numeral n) N :=
  NatWitnessOfNat.numeralTyped matchNumerals bounded rfl matchSupport

private theorem typedClasses : NatShiftHelper.TypedClassSlots matchContext classSlots 82 87 81 := by
  have h : hpContext.1.constType 90 3 NatWitnessHMul.projType 0 := .inr ⟨rfl,rfl,rfl⟩
  have m : miContext.1.constType 86 0 NatWitnessMul.instType 0 := .inr ⟨rfl,rfl,rfl⟩
  have ops : NatWitnessOutParam.Slots matchContext :=
    ⟨by have := opAtHm.type; keepPublished,by have := opAtHm.value; keepPublished,rfl,rfl⟩
  exact ⟨baseFull (.check_const _ _ 0 _ _ _ rfl (.inl (.inl h)) operatorLevels ⟨rfl,rfl⟩),
    baseFull (.check_const _ _ 0 _ _ _ rfl (.inl (.inr ⟨rfl,rfl,rfl⟩)) adapterLevels ⟨rfl,rfl⟩),
    NatAddWitnessCases.fixedConst (by have := m; keepPublished) rfl rfl rfl,
    NatWitnessOutParam.outConv ops .zero,pickNumeral 2 NaturalLiteral.boundedTwo⟩

private theorem helperSlots : NatShiftHelper.Slots matchContext classSlots := by
  let b := NatAddWitness.helperSlots
  have keep {i n : Nat} {t : Expr} {q : Nat} (hit : NatAddWitness.brecContext.1.constType i n t q) :
      matchContext.1.constType i n t q := .inl (keepMul (NatMulWitness.keepBrecType hit))
  exact ⟨⟨natAfterMatch,keep b.belowTy,keep b.matchTy,keep b.prodTy,keep b.mkTy,rfl,
    .inl (.inl (.inl b.parent)),.inl (.inl (.inl b.fields)),.inl (.inl (.inl b.ind))⟩,
    .inr ⟨rfl,rfl,rfl⟩,pickNumeral 0 (by unfold natBounded; decide),
    fun _ => NatShiftHelper.twiceTyped natAfterMatch typedClasses⟩

private theorem reachesHelper : Admits helperPrior helperContext :=
  .point reachesMatch (freshName (by decide))
    (NatShiftHelper.step helperSlots (helperBelowSucc matchRec matchBelow) (freshIndex reachesMatch (by decide))).dispatch

set_option maxRecDepth 100000 in
private theorem shiftAuthenticated : Reserved.pointMatches (canonical helperPrior) shiftPoint = true := by decide

private theorem reachesShift : Admits shiftPrior shiftContext :=
  .point reachesHelper (freshName (by decide))
    (shiftStep (natAfterMatch.point fPoint)
      (.inl (.inl (keepMul (NatMulWitness.keepBrecType (.inr ⟨rfl,rfl,rfl⟩)))))
      (.inr ⟨rfl,rfl,rfl⟩) (freshIndex reachesHelper (by decide)) shiftAuthenticated).dispatch

private theorem covered : ∀ d ∈ shiftPrior, Covered d := by
  intro d mem
  simp only [shiftPrior,helperPrior,matchPrior,instPrior,hpPrior,hmPrior,miPrior,projPrior,classPrior,opPrior,
    List.mem_cons] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | old
  · intro _; decide
  · intro h; exact ((by decide : fPoint.name ∉ Reserved.protectedNames) h).elim
  · intro h; exact ((by decide : matchPoint.name ∉ Reserved.protectedNames) h).elim
  · intro h; exact ((by decide : NatWitnessHMul.instPoint.name ∉ Reserved.protectedNames) h).elim
  · intro h; exact ((by decide : NatWitnessHMul.projPoint.name ∉ Reserved.protectedNames) h).elim
  · left
    intro e mem
    rw [hmEntries] at mem
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at mem
    rcases mem with rfl | rfl | rfl <;> decide
  · intro h; exact ((by decide : mulInst.name ∉ Reserved.protectedNames) h).elim
  · intro h; exact ((by decide : NatWitnessMul.projPoint.name ∉ Reserved.protectedNames) h).elim
  · left
    intro e mem
    rw [mulEntries] at mem
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at mem
    rcases mem with rfl | rfl | rfl <;> decide
  · intro _; decide
  · apply NatMulWitness.mulCovered _
    simpa only [mulPrior,NatMulWitness.mulHelperPrior,NatMulWitness.mulMatchPrior,NatMulWitness.instPrior,
      NatMulWitness.projPrior,NatMulWitness.ofNatPrior,NatAddWitness.addPrior,NatAddWitness.helperPrior,
      NatAddWitness.brecPrior,NatAddWitness.goPrior,NatAddWitness.matchPrior,NatAddWitness.casesPrior,
      NatAddWitness.belowPrior,NatAddWitness.pprodPrior,NatAddWitness.punitPrior,NatAddWitness.natPrior,
      List.mem_cons] using old

private theorem modeled (V : Type _) [ConLeche.SetTheory V] :
    ∃ model, ConLeche.IsModel V model (· ∈ ConLeche.constantsOf (translate shiftPrior)) := by
  have ax : AxiomHypothesis V shiftPrior := noAxioms_hypothesis V (by
    intro p mem
    simp only [shiftPrior,helperPrior,matchPrior,instPrior,hpPrior,hmPrior,miPrior,projPrior,classPrior,opPrior,
      NatMulWitness.mulPrior,NatMulWitness.mulHelperPrior,NatMulWitness.mulMatchPrior,NatMulWitness.instPrior,
      NatMulWitness.projPrior,NatMulWitness.ofNatPrior,NatAddWitness.addPrior,NatAddWitness.helperPrior,
      NatAddWitness.brecPrior,NatAddWitness.goPrior,NatAddWitness.matchPrior,NatAddWitness.casesPrior,
      NatAddWitness.belowPrior,NatAddWitness.pprodPrior,NatAddWitness.punitPrior,NatAddWitness.natPrior,
      List.mem_cons,List.mem_nil_iff,or_false] at mem
    rcases mem with eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq |
      eq | eq | eq | eq | eq | eq | eq | eq | eq | eq
    all_goals cases eq <;> intro impossible <;> cases impossible)
  exact coveredSoundness V shiftContext ⟨shiftPrior,reachesShift⟩ covered ax

theorem reservedNatShiftLeftWitness (V : Type _) [ConLeche.SetTheory V] :
    ∃ (Γ : Families.Context) (h : Admitted Γ) (p : Point),
      Declaration.point p ∈ h.declarations ∧ p.name = ConLeche.natShiftLeftName ∧
      canonical h.declarations p.index = some ConLeche.natShiftLeftName ∧
      Γ.1.natOpClass p.index = 13 ∧ (∀ d ∈ h.declarations, Covered d) ∧
      Core.Red Γ.1 Γ.2 (app₂ p.index (.natLit 1) (.natLit 1)) (.natLit 2) ∧
      Core.Red Γ.1 Γ.2 (app₂ p.index (.natLit 0) (.natLit (2^48))) (.natLit 0) ∧
      ∃ model, ConLeche.IsModel V model (· ∈ ConLeche.constantsOf (translate h.declarations)) :=
  ⟨_,⟨shiftPrior,reachesShift⟩,shiftPoint,.head _,rfl,by decide,rfl,covered,
    oneRow _,zeroRow _,modeled V⟩

end VLean.TermAdmission.NatShiftWitness
