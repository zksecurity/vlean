/- An admitted Nat.mul history. Add and OfNat are the real exported
dependencies, not axioms at their types. -/
import Proof.TermAdmission.PointStepLift
import Proof.TermAdmission.NatAddWitnessCompletion
import Proof.TermAdmission.NatMulHelper

set_option autoImplicit false
namespace VLean.TermAdmission.NatMulWitness
open Core Core.Admission Core.Families
open Core.Recursive (baseFull)
open Core.Families.Example.Natural (N L)
open NatAddWitness
open NatAddWitnessCases (NatSlots)
open NatAddGo (RecFacts BelowFacts goPoint)

abbrev ofNatPrior : List Declaration := .family NatWitnessOfNat.block :: addPrior
abbrev ofNatContext := published (Reserved.roles (canonical addPrior)) addContext NatWitnessOfNat.block
abbrev projPrior : List Declaration := .point NatWitnessOfNat.projPoint :: ofNatPrior
abbrev projContext := publishPoint ofNatContext NatWitnessOfNat.projPoint
abbrev instPrior : List Declaration := .point NatWitnessOfNat.instPoint :: projPrior
abbrev instContext := publishPoint projContext NatWitnessOfNat.instPoint
abbrev mulMatchPrior : List Declaration := .point NatMulMatch.point :: instPrior
abbrev mulMatchContext := publishPoint instContext NatMulMatch.point
abbrev mulHelperPrior : List Declaration := .point NatMulHelper.point :: mulMatchPrior
abbrev mulHelperContext := publishPoint mulMatchContext NatMulHelper.point

def mulPoint : Point :=
  ⟨35,ConLeche.natMulName,0,NatAddPoint.addType,.definition (NatAddPoint.binaryBrecValue 34)⟩
abbrev mulPrior : List Declaration := .point mulPoint :: mulHelperPrior
abbrev mulContext := publishPoint mulHelperContext mulPoint

private theorem natAdd : NatSlots addContext := (helperSlots.nat.point NatAddHelper.point).point NatAddPoint.addPoint

private theorem ofNatFresh : ∀ e ∈ NatWitnessOfNat.block.entries, Fresh addContext e.constant.index := by
  intro e mem
  apply freshIndex (reachesAdd goStep)
  have yes : NatWitnessOfNat.block.entries.all
      (fun e => !(historyEntries addPrior |>.map Prod.fst).contains e.constant.index) = true := by decide
  intro bad
  have off := List.all_eq_true.mp yes e mem
  rw [List.contains_iff_mem.mpr bad] at off
  contradiction

private theorem ofNatNew : NewNames addPrior (.family NatWitnessOfNat.block) := by
  intro x hx d hd y hy equal
  have yes : (Declaration.family NatWitnessOfNat.block).constants.all
      (fun p => !(historyEntries addPrior |>.map Prod.snd).contains p.2) = true := by decide
  have hit : y ∈ historyEntries addPrior := List.mem_flatMap.mpr ⟨d,hd,hy⟩
  have bad := List.mem_map_of_mem (f := Prod.snd) hit
  have off := List.all_eq_true.mp yes x hx
  rw [equal,List.contains_iff_mem.mpr bad] at off
  contradiction

theorem reachesOfNat : Admits ofNatPrior ofNatContext :=
  NatWitnessOfNat.reached (reachesAdd goStep) natAdd (by decide) ofNatFresh ofNatNew

private theorem ofNatSlots : NatWitnessOfNat.Slots ofNatContext := NatWitnessOfNat.publishedSlots _ natAdd
private theorem projSlots : NatWitnessOfNat.Slots projContext := ofNatSlots.point (by decide)
private theorem instSlots : NatWitnessOfNat.Slots instContext := projSlots.point (by decide)

theorem reachesProj : Admits projPrior projContext :=
  .point reachesOfNat (freshName (by decide))
    (NatWitnessOfNat.projStep ofNatSlots (freshIndex reachesOfNat (by decide))
      (fun _ => by decide))

theorem reachesInst : Admits instPrior instContext :=
  .point reachesProj (freshName (by decide))
    (NatWitnessOfNat.instStep projSlots (freshIndex reachesProj (by decide))
      (fun _ => by decide))

private theorem casesAtInst : instContext.1.constType 11 1 NatAddWitnessCases.casesType 0 :=
  .inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (NatAddWitnessCases.casesAfter belowContext))))))))

private theorem natSupport : Core.NatSlots instContext.1 :=
  ⟨⟨1,0,_,rfl,instSlots.nat.zero⟩,⟨2,0,_,rfl,instSlots.nat.succ⟩⟩

private theorem numeralSlots : NatWitnessOfNat.NumeralSlots instContext :=
  ⟨instSlots,.inl (.inr ⟨rfl,rfl,rfl⟩),.inr ⟨rfl,rfl,rfl⟩,.inl (.inr ⟨rfl,rfl⟩),.inr ⟨rfl,rfl⟩,
    rfl,rfl,rfl,rfl⟩

private theorem matchSlots : NatMulMatch.Slots instContext :=
  ⟨instSlots.nat,casesAtInst,numeralSlots,rfl,natSupport,rfl,rfl⟩

theorem reachesMatch : Admits mulMatchPrior mulMatchContext :=
  .point reachesInst (freshName (by decide)) (NatMulMatch.step matchSlots
    (freshIndex reachesInst (by decide)) (fun _ => by decide))

private theorem keepsType {i n : Nat} {t : Expr} {q : Nat}
    (h : brecContext.1.constType i n t q) : mulMatchContext.1.constType i n t q :=
  .inl (.inl (.inl (.inl (.inl (.inl h)))))

private theorem natAtMatch : NatSlots mulMatchContext := instSlots.nat.point NatMulMatch.point

private theorem mulHelperSlots : NatMulHelper.Slots mulMatchContext := by
  refine ⟨⟨natAtMatch,keepsType helperSlots.belowTy,keepsType helperSlots.matchTy,keepsType helperSlots.prodTy,
    keepsType helperSlots.mkTy,rfl,?_,?_,?_⟩,.inr ⟨rfl,rfl,rfl⟩,?_,?_⟩
  · exact .inl helperSlots.parent
  · exact .inl helperSlots.fields
  · exact .inl helperSlots.ind
  · exact .inl (.inl (.inl (.inl (.inr ⟨rfl,rfl,rfl⟩))))
  · have reads : NatWitnessOfNat.NumeralSlots mulMatchContext :=
      ⟨instSlots.point (by decide),.inl numeralSlots.projTypeAt,.inl numeralSlots.instTypeAt,
        .inl numeralSlots.projValueAt,.inl numeralSlots.instValueAt,rfl,rfl,rfl,rfl⟩
    exact NatWitnessOfNat.numeralTyped (n := 0) reads (by unfold natBounded; decide) rfl
      ⟨⟨1,0,_,rfl,natAtMatch.zero⟩,⟨2,0,_,rfl,natAtMatch.succ⟩⟩

private theorem recFactsOfNat (h : RecFacts addContext) : RecFacts ofNatContext :=
  ⟨h.nat.published _ _,h.kindRec,h.kindCtor,h.privRec,h.privCtor,h.privRhs,h.univRec,
    .inl h.recData,.inl h.recItem,.inl h.ctorOf,.inl h.ctorData,h.succClass,h.succElim⟩

private theorem belowFactsOfNat (h : BelowFacts addContext) : BelowFacts ofNatContext :=
  ⟨.inl h.declared,h.value,h.plain,h.noElim⟩

theorem matchRecFacts : RecFacts mulMatchContext := by
  have a := (NatAddWitness.matchRecFacts.point goPoint (by decide) (by decide)).point NatAddBrecOn.point
    (by decide) (by decide)
  have b := a.point NatAddHelper.point (by decide) (by decide)
  have c := recFactsOfNat (b.point NatAddPoint.addPoint (by decide) (by decide))
  have p := c.point NatWitnessOfNat.projPoint (by decide) (by decide)
  have i := p.point NatWitnessOfNat.instPoint (by decide) (by decide)
  exact i.point NatMulMatch.point (by decide) (by decide)

theorem matchBelowFacts : BelowFacts mulMatchContext := by
  have x := (NatAddWitness.matchBelowFacts.point goPoint (by decide)).point NatAddBrecOn.point (by decide)
  have y := belowFactsOfNat ((x.point NatAddHelper.point (by decide)).point NatAddPoint.addPoint (by decide))
  have q := (y.point NatWitnessOfNat.projPoint (by decide)).point NatWitnessOfNat.instPoint (by decide)
  exact q.point NatMulMatch.point (by decide)

private theorem belowAtMatch : NatAddHelper.BelowSuccAt mulMatchContext :=
  helperBelowSucc matchRecFacts matchBelowFacts

theorem reachesHelper : Admits mulHelperPrior mulHelperContext :=
  .point reachesMatch (freshName (by decide))
    (NatMulHelper.step mulHelperSlots belowAtMatch (freshIndex reachesMatch (by decide))).dispatch

theorem mulAuthenticated : Reserved.pointMatches (canonical mulHelperPrior) mulPoint = true := by decide

private theorem mulBody : Core.Check mulHelperContext.1 mulHelperContext.2
    (NatAddPoint.binaryBrecValue 34) NatAddPoint.addType := by
  apply NatAddPoint.checkedBinaryBrec (natAtMatch.point NatMulHelper.point)
  · exact .inl (keepsType (.inr ⟨rfl,rfl,rfl⟩))
  · exact .inr ⟨rfl,rfl,rfl⟩

theorem reachesMul : Admits mulPrior mulContext := by
  refine .point reachesHelper (freshName (by decide)) (.admit
    (freshIndex reachesHelper (by decide)) (fun _ => mulAuthenticated)
    ⟨rfl,rfl,by decide⟩ L (NatAddPoint.formed (natAtMatch.point NatMulHelper.point)) ?_ ?_)
  · intro v h
    obtain rfl := Option.some.inj h
    exact ⟨⟨rfl,rfl,by decide⟩,_,mulBody,.inl rfl⟩
  · intro _ h
    cases h

theorem mulRecFacts : RecFacts mulContext :=
  (matchRecFacts.point NatMulHelper.point (by decide) (by decide)).point mulPoint (by decide) (by decide)

theorem mulBelowFacts : BelowFacts mulContext :=
  (matchBelowFacts.point NatMulHelper.point (by decide)).point mulPoint (by decide)

theorem keepAddType {i n : Nat} {t : Expr} {q : Nat}
    (h : addContext.1.constType i n t q) : mulContext.1.constType i n t q :=
  .inl (.inl (.inl (.inl (.inl (.inl h)))))

theorem keepBrecType {i n : Nat} {t : Expr} {q : Nat}
    (h : brecContext.1.constType i n t q) : mulContext.1.constType i n t q :=
  .inl (.inl (keepsType h))

theorem mulNumeralSlots : NatWitnessOfNat.NumeralSlots mulContext :=
  ⟨((instSlots.point (by decide)).point (by decide)).point (by decide),
    .inl (.inl (.inl numeralSlots.projTypeAt)),.inl (.inl (.inl numeralSlots.instTypeAt)),
    .inl (.inl (.inl numeralSlots.projValueAt)),.inl (.inl (.inl numeralSlots.instValueAt)),rfl,rfl,rfl,rfl⟩

theorem mulCanonical : canonical mulPrior 35 = some ConLeche.natMulName := by decide

theorem mulCovered : ∀ d ∈ mulPrior, Covered d := by
  intro d mem
  simp only [mulPrior,mulHelperPrior,mulMatchPrior,instPrior,projPrior,ofNatPrior,
    List.mem_cons] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rest
  · intro _; decide
  · intro h; exact ((by decide : NatMulHelper.point.name ∉ Reserved.protectedNames) h).elim
  · intro h; exact ((by decide : NatMulMatch.point.name ∉ Reserved.protectedNames) h).elim
  · intro h; exact ((by decide : NatWitnessOfNat.instPoint.name ∉ Reserved.protectedNames) h).elim
  · intro h; exact ((by decide : NatWitnessOfNat.projPoint.name ∉ Reserved.protectedNames) h).elim
  · exact .inl NatWitnessOfNat.unprotected
  · exact addCovered _ (by simpa only [List.mem_cons] using rest)

open Core.Arithmetic Core.Primitive
open NaturalLiteral (oneLiteral boundedOne)

private theorem oneProduct : NatProduct oneLiteral.digits oneLiteral.digits oneLiteral.digits := by
  refine .nat_product_small (by decide) (by decide) (by decide) ?_
  exact ⟨1,0,1,0,0,0,0,by decide,by decide,by decide,by decide,by decide,by decide,by decide,
    by decide,by decide,rfl,rfl,rfl,rfl,rfl⟩

theorem reducesOneOne : Core.Red mulContext.1 mulContext.2 (app₂ 35 (.natLit 1) (.natLit 1)) (.natLit 1) := by
  let absent : ReadFlags := ⟨false,false⟩
  have ty : mulContext.1.constType 35 0 NatAddPoint.addType 0 := .inr ⟨rfl,rfl,rfl⟩
  have none : absent.steps (Core.Red mulContext.1 mulContext.2) (.natLit 1) oneLiteral.expr (.natLit 1) := by
    intro bit hit
    cases bit <;> contradiction
  have same : absent.skips (.natLit 1) oneLiteral.expr (.natLit 1) := by
    intro bit _
    cases bit <;> rfl
  exact baseFull (.red_nat_mul 35 0 NatAddPoint.addType (.natLit 1) (.natLit 1) (.natLit 1) (.natLit 1)
    oneLiteral oneLiteral oneLiteral boundedOne rfl ty absent absent none same none same
    oneProduct ⟨rfl,rfl⟩)

theorem mulModel (V : Type _) [ConLeche.SetTheory V] :
    ∃ model, ConLeche.IsModel V model (· ∈ ConLeche.constantsOf (translate mulPrior)) := by
  have ax : AxiomHypothesis V mulPrior := noAxioms_hypothesis V (by
    intro p mem
    simp only [mulPrior,mulHelperPrior,mulMatchPrior,instPrior,projPrior,ofNatPrior,addPrior,helperPrior,
      brecPrior,goPrior,matchPrior,casesPrior,belowPrior,pprodPrior,punitPrior,natPrior,
      List.mem_cons,List.mem_nil_iff,or_false] at mem
    rcases mem with eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq
    all_goals cases eq <;> intro impossible <;> cases impossible)
  exact coveredSoundness V mulContext ⟨mulPrior,reachesMul⟩ mulCovered ax

theorem reservedNatMulWitness (V : Type _) [ConLeche.SetTheory V] :
    ∃ (Γ : Families.Context) (h : Admitted Γ) (p : Point),
      Declaration.point p ∈ h.declarations ∧ p.name = ConLeche.natMulName ∧
      canonical h.declarations p.index = some ConLeche.natMulName ∧
      Γ.1.natOpClass p.index = 3 ∧ (∀ d ∈ h.declarations, Covered d) ∧
      Core.Red Γ.1 Γ.2 (Core.Primitive.app₂ p.index (.natLit 1) (.natLit 1)) (.natLit 1) ∧
      ∃ model, ConLeche.IsModel V model (· ∈ ConLeche.constantsOf (translate h.declarations)) := by
  let h : Admitted mulContext := ⟨mulPrior,reachesMul⟩
  exact ⟨_,h,mulPoint,.head _,rfl,mulCanonical,rfl,mulCovered,reducesOneOne,mulModel V⟩

end VLean.TermAdmission.NatMulWitness
