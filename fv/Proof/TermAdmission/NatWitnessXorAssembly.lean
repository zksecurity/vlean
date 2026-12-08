/- The admitted Nat.xor suffix, sharing the previously checked arithmetic prefix. -/
import Proof.TermAdmission.NatWitnessFixPrefix
import Proof.TermAdmission.NatWitnessBEqOps

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000
namespace VLean.TermAdmission.NatWitnessXorAssembly
open Core Core.Admission Core.Families
open Core.Families.Example.Natural (L)
open NatAddWitness (freshIndex freshName)
open NatWitnessFixPrefix (lorPrior lorContext reachesLor bitContext)
open NatWitnessBEqOps (instPoint bnePoint xorPoint)

local macro "keepRead" : tactic => `(tactic| repeat' first | assumption | apply Or.inl)

abbrev clsPrior := .family NatWitnessBEq.block :: lorPrior
abbrev clsContext := published (Reserved.roles (canonical lorPrior)) lorContext NatWitnessBEq.block
abbrev projPrior := .point NatWitnessBEq.projPoint :: clsPrior
abbrev projContext := publishPoint clsContext NatWitnessBEq.projPoint
abbrev instPrior := .point instPoint :: projPrior
abbrev instContext := publishPoint projContext instPoint
abbrev bnePrior := .point bnePoint :: instPrior
abbrev bneContext := publishPoint instContext bnePoint
abbrev xorPrior := .point xorPoint :: bnePrior
abbrev xorContext := publishPoint bneContext xorPoint

private theorem boolTy : lorContext.1.constType 15 0 (.sort L) 0 := by
  have := NatDivPrefix.boolReads.choiceType
  keepRead

private def entries : List Entry :=
  let m := NatWitnessBEq.member
  [⟨m.former,.former 0,1⟩,⟨NatWitnessBEq.ctor.toConstant,.ctor 0 0,1⟩,⟨m.recursor,.recursor 0,2⟩]

theorem reachesClass : Admits clsPrior clsContext := by
  let r := reachesLor
  refine .family r ?_ ?_ (fun _ _ _ => by decide) (NatWitnessBEq.familyStep _ _ boolTy)
  · intro e mem
    change e ∈ entries at mem
    simp only [entries,List.mem_cons,List.mem_nil_iff,or_false] at mem
    rcases mem with rfl | rfl | rfl <;> exact freshIndex r (by decide)
  · apply NatBleWitness.freshFamilyNames
    intro e mem
    change e ∈ entries at mem
    simp only [entries,List.mem_cons,List.mem_nil_iff,or_false] at mem
    rcases mem with rfl | rfl | rfl <;> decide

private theorem cls : NatWitnessBEq.Slots clsContext := NatWitnessBEq.publishedSlots _ _ boolTy
private theorem clsProj : NatWitnessBEq.Slots projContext := cls.point (by decide)
private theorem clsInst : NatWitnessBEq.Slots instContext := clsProj.point (by decide)
private theorem projTy : projContext.1.constType 263 1 NatWitnessBEq.projType 0 := .inr ⟨rfl,rfl,rfl⟩

theorem reachesProj : Admits projPrior projContext := by
  let r := reachesClass
  exact .point r (freshName (by decide)) (NatWitnessBEq.projStep cls (freshIndex r (by decide))
    (fun _ => by decide))

theorem reachesInst : Admits instPrior instContext := by
  let r := reachesProj
  have e : NatDivTheoremPrefix.eqContext.1.constType 170 1 QuotientPackage.eqType 0 :=
    .inr ⟨_,.head _,rfl,rfl,rfl⟩
  have dc : NatDivPrefix.decContext.1.constType 162 0 DecidableClass.formerType 0 :=
    .inr ⟨_,.head _,rfl,rfl,rfl⟩
  have dp : NatDivPrefix.decideContext.1.constType 165 0 DecidableClass.projType 0 := .inr ⟨rfl,rfl,rfl⟩
  have a : NatWitnessDeciderPrefix.AliasContext.1.constType 131 1
      (NatWitnessDecEqAlias.typeAt (.param 0)) 0 := .inr ⟨rfl,rfl,rfl⟩
  have av : NatWitnessDeciderPrefix.AliasContext.1.constValue 131
      (NatWitnessDecEqAlias.valueAt (.param 0)) 0 := .inr ⟨rfl,rfl⟩
  exact .point r (freshName (by decide)) (NatWitnessBEqOps.instStep
    ⟨clsProj,by keepRead,by keepRead,by keepRead,by keepRead,rfl,rfl,by keepRead⟩
    (freshIndex r (by decide)) (fun _ => by decide))

theorem reachesBne : Admits bnePrior bneContext := by
  let r := reachesInst
  have nt : NatWitnessDeciderPrefix.NotContext.1.constType 196 0 NatWitnessBoolOps.unaryType 0 :=
    .inr ⟨rfl,rfl,rfl⟩
  exact .point r (freshName (by decide)) (NatWitnessBEqOps.bneStep
    ⟨clsInst,.inl projTy,by keepRead⟩ (freshIndex r (by decide)) (fun _ => by decide))

theorem reachesXor : Admits xorPrior xorContext := by
  let r := reachesBne
  let n := NatDivisionWitness.matchNat
  have slots : NatAddWitnessCases.NatSlots bneContext :=
    ⟨by have := n.former; keepRead,by have := n.zero; keepRead,by have := n.succ; keepRead,
      by have := n.recursor; keepRead⟩
  have dc : NatWitnessDeciderPrefix.BoolInstContext.1.constType 195 0
      (NatWitnessDecEqAlias.instanceType true) 0 := .inr ⟨rfl,rfl,rfl⟩
  have bw : bitContext.1.constType 252 0 NatWitnessLogic.bitwiseType 0 := .inr ⟨rfl,rfl,rfl⟩
  exact .point r (freshName (by decide)) (NatWitnessBEqOps.xorStep
    ⟨slots,.inl clsInst.bool,by keepRead,.inl (.inr ⟨rfl,rfl,rfl⟩),.inr ⟨rfl,rfl,rfl⟩,by keepRead⟩
    (freshIndex r (by decide)) (fun _ => by decide))

private local instance (d : Declaration) : Decidable (Covered d) := by
  cases d <;> unfold Covered <;> infer_instance
private local instance (d : Declaration) : Decidable (ArithmeticCovered d) := by
  cases d <;> unfold ArithmeticCovered <;> infer_instance

theorem xorName : canonical xorPrior 266 = some ConLeche.natXorName := by decide
theorem xorCovered : ∀ d ∈ xorPrior, ArithmeticCovered d := by decide

end VLean.TermAdmission.NatWitnessXorAssembly
