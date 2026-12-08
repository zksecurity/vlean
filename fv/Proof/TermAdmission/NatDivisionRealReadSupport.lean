/- The common fixed-slot reads used by the recorded Nat proof workers.
   Appending a point above the basis leaves these columns available. -/
import Proof.TermAdmission.NatDivisionRealNoConfusionPrefix
import Proof.TermAdmission.RecordedAndProjection

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace VLean.TermAdmission.NatDivRealReadSupport
open Core Core.Admission Core.Families
open NatDivRealNoConfusionPrefix (noConfContext)

structure Reads (G : Context) : Prop where
  literals : NaturalLiteral.NatColumns G.1
  recf : NatAddGo.RecFacts G
  zerof : NatAddGo.ZeroFacts G
  fam : NatAddGo.FamilyFacts G
  pprod : WitnessPProd.Slots G
  bool : NatReflectsReduction.BoolColumns G
  ofnat : NatWitnessOfNat.Slots G
  le : NatWitnessLE.Slots G
  lt : NatWitnessLT.Slots G
  add : NatWitnessAdd.Slots G
  hadd : NatWitnessHAdd.Slots G
  sub : NatWitnessSub.Slots G
  hsub : NatWitnessHSub.Slots G

theorem Reads.proj {G : Context} (s : Reads G) : StringListBelowAt.ProdSlots G :=
  ⟨s.pprod.prodTy,s.pprod.mkTy,s.pprod.univs,s.pprod.parent,s.pprod.fields,s.pprod.ind⟩

private theorem boolPoint {G : Context} (h : NatReflectsReduction.BoolColumns G) (d : Point)
    (hi : 108 < d.index) : NatReflectsReduction.BoolColumns (publishPoint G d) := by
  have n16 : 16 ≠ d.index := by omega
  have n17 : 17 ≠ d.index := by omega
  have n18 : 18 ≠ d.index := by omega
  refine ⟨?_,h.privR,?_,h.privB,h.privRhs,?_,?_,h.data,h.item,h.parent,h.fields,.inl h.former,.inl h.recursor⟩
  · show (if 18 = d.index then d.value.kind else G.1.kind 18) = .recursorSlot
    rw [if_neg n18]
    exact h.kindR
  · intro b
    cases b
    · show (if 16 = d.index then d.value.kind else G.1.kind 16) = .ctorSlot
      rw [if_neg n16]
      exact h.kindB false
    · show (if 17 = d.index then d.value.kind else G.1.kind 17) = .ctorSlot
      rw [if_neg n17]
      exact h.kindB true
  · intro b
    have old := h.natClass b
    cases b
    · change (if 16 = d.index then ((binaryNames.idxOf? d.name).map (·+1)).getD 0 else G.1.natOpClass 16) ≠ 15
      rw [if_neg n16]
      exact old
    · change (if 17 = d.index then ((binaryNames.idxOf? d.name).map (·+1)).getD 0 else G.1.natOpClass 17) ≠ 15
      rw [if_neg n17]
      exact old
  · show (if 18 = d.index then d.universes else G.2.universeCount 18) = 1
    rw [if_neg n18]
    exact h.arity

theorem Reads.point {G : Context} (s : Reads G) (d : Point) (hi : 108 < d.index) :
    Reads (publishPoint G d) := by
  let l := s.literals
  let p := s.pprod
  have univ : (publishPoint G d).2.universeCount 7 = 2 := by
    change (if 7 = d.index then d.universes else G.2.universeCount 7) = 2
    rw [if_neg (by omega : 7 ≠ d.index)]
    exact p.univs
  exact ⟨⟨l.former,.inl l.formerType,l.zero,.inl l.zeroType,l.succ,.inl l.succType⟩,
    s.recf.point d (by omega) (by omega),s.zerof.point d (by omega) (by omega),s.fam.point d (by omega),
    ⟨.inl p.prodTy,.inl p.mkTy,univ,p.parent,p.fields,p.ind⟩,boolPoint s.bool d hi,
    s.ofnat.point (by omega),s.le.point (by omega),s.lt.point (by omega),s.add.point (by omega),
    s.hadd.point (by omega),s.sub.point (by omega),s.hsub.point (by omega)⟩

local macro "readSlot" : tactic => `(tactic|
  repeat' first
  | assumption | rfl
  | exact .inr ⟨rfl,rfl,rfl⟩
  | exact .inr ⟨rfl,rfl⟩
  | exact .inr ⟨_,.head _,rfl,rfl,rfl⟩
  | exact .inr ⟨_,.tail _ (.head _),rfl,rfl,rfl⟩
  | exact .inr ⟨_,.tail _ (.tail _ (.head _)),rfl,rfl,rfl⟩
  | exact .inr ⟨_,.tail _ (.tail _ (.tail _ (.head _))),rfl,rfl,rfl⟩
  | apply Or.inl)

local macro "classReads" src:term : tactic => `(tactic| (
  let s := $src
  have := s.data
  have := s.parent
  have := s.fields
  exact ⟨by readSlot,by readSlot,by readSlot,rfl,by readSlot,by readSlot⟩))

theorem basis : Reads noConfContext := by
  let rr := NatAddWitness.matchRecFacts
  let zr := NatAddWitness.matchZeroFacts
  let fr := NatAddWitness.matchFamilyFacts
  let br := NatDivPrefix.boolColumns
  let of := NatPredWitness.numeralSlots.basis
  have nat : NatAddWitnessCases.NatSlots noConfContext := by constructor <;> readSlot
  refine ⟨⟨rfl,by readSlot,rfl,by readSlot,rfl,by readSlot⟩,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · have := rr.recData
    have := rr.recItem
    have := rr.ctorOf
    have := rr.ctorData
    exact ⟨nat,rfl,rfl,rfl,rfl,rfl,rfl,by readSlot,by readSlot,by readSlot,by readSlot,rfl,rfl⟩
  · have := zr.recItem
    have := zr.ctorOf
    have := zr.ctorData
    exact ⟨rfl,rfl,rfl,by readSlot,by readSlot,by readSlot,by decide⟩
  · have := fr.indData
    exact ⟨rfl,rfl,by readSlot⟩
  · have := NatAddWitness.pprodIndData
    have := NatAddWitness.pprodFields
    have := NatAddWitness.pprodParent
    exact ⟨by readSlot,by readSlot,rfl,by readSlot,by readSlot,by readSlot⟩
  · refine ⟨rfl,rfl,?_,?_,?_,?_,rfl,?_,?_,?_,?_,?_,?_⟩
    · intro b; cases b <;> rfl
    · intro b; cases b <;> rfl
    · intro b; cases b <;> rfl
    · intro b; cases b <;> decide
    · have := br.data; readSlot
    · intro b; have := br.item b; readSlot
    · intro b; have := br.parent b; readSlot
    · intro b; have := br.fields b; readSlot
    · readSlot
    · readSlot
  · have := of.data
    have := of.parent
    have := of.fields
    exact ⟨nat,by readSlot,by readSlot,by readSlot,rfl,by readSlot,by readSlot⟩
  · classReads NatDivOrderPrefix.leClassSlots
  · classReads NatDivOrderPrefix.ltClassSlots
  · classReads (NatWitnessAdd.publishedSlots (roles := Reserved.roles (canonical NatDivRealClasses.opPrior)) NatDivRealClasses.opContext)
  · classReads (NatWitnessHAdd.publishedSlots (roles := Reserved.roles (canonical NatDivRealClasses.addInstPrior)) NatDivRealClasses.addInstContext)
  · classReads (NatWitnessSub.publishedSlots (roles := Reserved.roles (canonical NatDivRealClasses.haddInstPrior)) NatDivRealClasses.haddInstContext)
  · classReads (NatWitnessHSub.publishedSlots (roles := Reserved.roles (canonical NatDivRealClasses.subInstPrior)) NatDivRealClasses.subInstContext)

end VLean.TermAdmission.NatDivRealReadSupport
