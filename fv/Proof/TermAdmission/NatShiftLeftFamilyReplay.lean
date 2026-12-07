import Proof.TermAdmission.NatShiftLeftPrelude
import Proof.TermAdmission.ArithmeticClassReplay

set_option autoImplicit false
namespace VLean.TermAdmission.NatShiftLeftPrelude
open Core Core.Families
open ConLeche

def shiftClassPins : List ArithmeticClassPin := [.mul,.hmul]

theorem shiftClassRead {pin : ArithmeticClassPin} (member : pin ∈ shiftClassPins) :
    pin.Reads environment := by
  simp only [shiftClassPins,List.mem_cons,List.mem_nil_iff,or_false] at member
  rcases member with rfl | rfl
  all_goals
    constructor
    · constructor
      · rfl
      · intro j
        have eq : j.val = 0 := by have := j.isLt; change j.val < 1 at this; omega
        obtain ⟨j,h⟩ := j
        simp only at eq
        subst j
        rfl
      · rfl
    · intro c eq
      have same : ArithmeticClassPin.refCtor _ = c := List.singleton_inj.mp eq
      subst c
      exact ⟨_,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

end VLean.TermAdmission.NatShiftLeftPrelude
