/- Fixed reads shared by the recorded modulus and positivity proof steps in
   the string history. No replay depends on a proxy theorem or axiom. -/
import Proof.TermAdmission.StringRealMulClasses

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
namespace VLean.TermAdmission.StringRealReadSupport
open Core Core.Admission Core.Families
open StringRealMulClasses (hmulInstContext)

structure Reads (G : Context) : Prop where
  basic : NatDivRealReadSupport.Reads G
  decidable : DecidableClass.Slots G
  mul : NatWitnessMul.Slots G
  hmul : NatWitnessHMul.Slots G
  mod : NatWitnessMod.Slots G
  hmod : NatWitnessHMod.Slots G
  natpow : NatWitnessNatPow.Slots G
  pow : NatWitnessPow.Slots G
  hpow : NatWitnessHPow.Slots G

theorem Reads.point {G : Context} (s : Reads G) (d : Point) (hi : 350 < d.index) :
    Reads (publishPoint G d) :=
  ⟨s.basic.point d (by omega),s.decidable.point (by omega),s.mul.point (by omega),
    s.hmul.point (by omega),s.mod.point (by omega),s.hmod.point (by omega),
    s.natpow.point (by omega),s.pow.point (by omega),s.hpow.point (by omega)⟩

scoped macro "recordedSlot" : tactic => `(tactic|
  repeat' first
  | assumption | rfl
  | exact .inr ⟨rfl,rfl,rfl⟩
  | exact .inr ⟨rfl,rfl⟩
  | exact .inr ⟨_,.head _,rfl,rfl,rfl⟩
  | exact .inr ⟨_,.tail _ (.head _),rfl,rfl,rfl⟩
  | exact .inr ⟨_,.tail _ (.tail _ (.head _)),rfl,rfl,rfl⟩
  | exact .inr ⟨_,.tail _ (.tail _ (.tail _ (.head _))),rfl,rfl,rfl⟩
  | exact .inr ⟨_,.head _,rfl,rfl,rfl,rfl,rfl⟩
  | exact .inr ⟨_,.head _,_,rfl,rfl,rfl⟩
  | exact .inr ⟨_,.head _,_,.head _,rfl,rfl,rfl⟩
  | exact .inr ⟨_,.head _,_,.tail _ (.head _),rfl,rfl,rfl⟩
  | apply Or.inl
  | (first | (intro h; cases h; done))
  | decide)

local macro "readRec" s:term : tactic => `(tactic| (
  let r := $s
  have := r.recData
  have := r.recItem
  have := r.ctorOf
  have := r.ctorData
  constructor <;> first | (recordedSlot; done) | (constructor <;> recordedSlot)))

local macro "classReads" s:term : tactic => `(tactic| (
  let r := $s
  have := r.data
  have := r.parent
  have := r.fields
  have := r.former
  have := r.ctor
  constructor <;> recordedSlot))

private theorem basic : NatDivRealReadSupport.Reads hmulInstContext := by
  let s := NatDivRealReadSupport.basis
  have l := s.literals
  have r := s.recf
  have z := s.zerof
  have f := s.fam
  have p := s.pprod
  have b := s.bool
  have o := s.ofnat
  constructor
  · have := l.formerType
    have := l.zeroType
    have := l.succType
    constructor <;> recordedSlot
  · readRec r
  · have := z.recItem
    have := z.ctorOf
    have := z.ctorData
    constructor <;> recordedSlot
  · have := f.indData
    constructor <;> recordedSlot
  · have := p.parent
    have := p.fields
    have := p.ind
    constructor <;> recordedSlot
  · refine ⟨rfl,rfl,?_,?_,?_,?_,rfl,?_,?_,?_,?_,?_,?_⟩
    · intro t; cases t <;> rfl
    · intro t; cases t <;> rfl
    · intro t; cases t <;> rfl
    · intro t; cases t <;> decide
    · have := b.data; recordedSlot
    · intro t; have := b.item t; recordedSlot
    · intro t; have := b.parent t; recordedSlot
    · intro t; have := b.fields t; recordedSlot
    · recordedSlot
    · recordedSlot
  · have := o.data
    have := o.parent
    have := o.fields
    exact ⟨by constructor <;> recordedSlot,by recordedSlot,by recordedSlot,by recordedSlot,
      rfl,by recordedSlot,by recordedSlot⟩
  · classReads s.le
  · classReads s.lt
  · classReads s.add
  · classReads s.hadd
  · classReads s.sub
  · classReads s.hsub

theorem basis : Reads hmulInstContext := by
  refine ⟨basic,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · classReads NatDivPrefix.decSlots
  · classReads StringRealMulClasses.mulSlots
  · classReads StringRealMulClasses.hmulSlots
  · classReads (NatWitnessMod.publishedSlots (roles := Reserved.roles (canonical NatModuloRealHistory.modPrior)) NatModuloRealHistory.modContext)
  · classReads (NatWitnessHMod.publishedSlots (roles := Reserved.roles (canonical NatModuloRealClasses.instModPrior)) NatModuloRealClasses.instModContext)
  · constructor <;> recordedSlot
  · constructor <;> recordedSlot
  · constructor <;> recordedSlot

scoped macro "replayRecordedReads" s:term : tactic => `(tactic| (
  let r := $s
  let a := r.basic
  have := a.literals
  have := a.literals.slots
  have := a.recf
  have := a.zerof
  have := a.fam.indData
  have := a.pprod
  have := a.proj
  have := a.bool
  have := a.ofnat
  have := a.le
  have := a.lt
  have := a.add
  have := a.hadd
  have := a.sub
  have := a.hsub
  have := a.recf.recData
  have := a.bool.data
  have := r.decidable
  have := r.mul
  have := r.hmul
  have := r.mod
  have := r.hmod
  have := r.natpow
  have := r.pow
  have := r.hpow
  constructor <;> recordedSlot))

end VLean.TermAdmission.StringRealReadSupport
