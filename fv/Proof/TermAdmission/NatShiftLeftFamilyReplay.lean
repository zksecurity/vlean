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
  rcases member with rfl | rfl <;> exact ArithmeticClassPin.reads_of_OK (by decide)

end VLean.TermAdmission.NatShiftLeftPrelude
