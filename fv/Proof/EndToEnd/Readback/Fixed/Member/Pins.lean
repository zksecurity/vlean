import Proof.EndToEnd.Readback.Pins
import Proof.EndToEnd.Readback.Fixed.Member.Spelling

/-! Each reserved name pin is the `nameHash` digest of its label.

The setup transcript absorbs the same blocks as the encoder of the consumer.
So in a functional log, a consumer that hashes a reserved name gets the pin. -/

set_option autoImplicit false
set_option maxRecDepth 3000
namespace VLean.EndToEnd.Pins
open Swirl K J0 Encoder
open K.Slot.Reserved (namePin pinDigests_of_replay)
open private path_logged from Proof.EndToEnd.Readback.Pins.Paths
variable {arena : Nat → Vector F 8} {params : Array F} {log : J0.Log}
  (replay : ExportCore.SetupReplay arena params log)
local notation "d" n => Vector.toList (arena n)

include replay

private theorem absorb_path (n : Nat) (xs : List Nat) (mem : (n, xs) ∈ paths) :
    Absorb log J0.zero (xs.map (payload arena)) (arena n).toList := by
  have ok : check (fun i => SetupData.steps.toList[i]?) n xs.reverse = true :=
    List.all_eq_true.mp checked (n, xs) mem
  have opening := path_logged replay ok
  rw [List.reverse_reverse] at opening
  convert opening using 1
  apply List.map_congr_left
  intro i _
  unfold payload
  cases h : SetupData.literals[i]? with
  | none => rfl
  | some x => rw [replay.literal _ _ h]; rfl

private theorem spell471 : Spelled log .anonymous (d 471) :=
  .anonymous (absorb_path replay 471 [12] (by decide))

private theorem spell495 : Spelled log (.str .anonymous "Nat") (d 495) :=
  .str (spell471 replay) (absorb_path replay 495 [34, 471] (by decide))

private theorem spell503 : Spelled log (.str (.str .anonymous "Nat") "zero") (d 503) :=
  .str (spell495 replay) (absorb_path replay 503 [37, 495] (by decide))

private theorem spell509 : Spelled log (.str (.str .anonymous "Nat") "succ") (d 509) :=
  .str (spell495 replay) (absorb_path replay 509 [39, 495] (by decide))

private theorem spell621 : Spelled log (.str .anonymous "Bool") (d 621) :=
  .str (spell471 replay) (absorb_path replay 621 [62, 471] (by decide))

private theorem spell622 : Spelled log (.str (.str .anonymous "Bool") "true") (d 622) :=
  .str (spell621 replay) (absorb_path replay 622 [61, 621] (by decide))

private theorem spell626 : Spelled log (.str (.str .anonymous "Bool") "false") (d 626) :=
  .str (spell621 replay) (absorb_path replay 626 [63, 621] (by decide))

private theorem spell672 : Spelled log (.str .anonymous "String") (d 672) :=
  .str (spell471 replay) (absorb_path replay 672 [65, 471] (by decide))

private theorem spell700 : Spelled log (.str .anonymous "List") (d 700) :=
  .str (spell471 replay) (absorb_path replay 700 [74, 471] (by decide))

private theorem spell704 : Spelled log (.str (.str .anonymous "List") "nil") (d 704) :=
  .str (spell700 replay) (absorb_path replay 704 [75, 700] (by decide))

private theorem spell712 : Spelled log (.str (.str .anonymous "List") "cons") (d 712) :=
  .str (spell700 replay) (absorb_path replay 712 [76, 700] (by decide))

private theorem spell1259 : Spelled log (.str .anonymous "outParam") (d 1259) :=
  .str (spell471 replay) (absorb_path replay 1259 [116, 471, 117] (by decide))

private theorem spell1729 : Spelled log (.str (.str .anonymous "Nat") "pow") (d 1729) :=
  .str (spell495 replay) (absorb_path replay 1729 [133, 495] (by decide))

private theorem spell2251 : Spelled log (.str (.str .anonymous "Nat") "mul") (d 2251) :=
  .str (spell495 replay) (absorb_path replay 2251 [166, 495] (by decide))

private theorem spell2340 : Spelled log (.str (.str .anonymous "Nat") "add") (d 2340) :=
  .str (spell495 replay) (absorb_path replay 2340 [167, 495] (by decide))

private theorem spell2608 : Spelled log (.str .anonymous "Char") (d 2608) :=
  .str (spell471 replay) (absorb_path replay 2608 [176, 471] (by decide))

private theorem spell3003 : Spelled log (.str .anonymous "Eq") (d 3003) :=
  .str (spell471 replay) (absorb_path replay 3003 [200, 471] (by decide))

private theorem spell4786 : Spelled log (.str (.str .anonymous "Nat") "ble") (d 4786) :=
  .str (spell495 replay) (absorb_path replay 4786 [248, 495] (by decide))

private theorem spell5176 : Spelled log (.str (.str .anonymous "Nat") "mod") (d 5176) :=
  .str (spell495 replay) (absorb_path replay 5176 [258, 495] (by decide))

private theorem spell5358 : Spelled log (.str (.str .anonymous "Nat") "div") (d 5358) :=
  .str (spell495 replay) (absorb_path replay 5358 [264, 495] (by decide))

private theorem spell5716 : Spelled log (.str (.str .anonymous "Nat") "beq") (d 5716) :=
  .str (spell495 replay) (absorb_path replay 5716 [275, 495] (by decide))

private theorem spell6127 : Spelled log (.str (.str .anonymous "Nat") "sub") (d 6127) :=
  .str (spell495 replay) (absorb_path replay 6127 [283, 495] (by decide))

private theorem spell7033 : Spelled log (.str (.str .anonymous "String") "ofList") (d 7033) :=
  .str (spell672 replay) (absorb_path replay 7033 [319, 672] (by decide))

private theorem spell7058 : Spelled log (.str (.str .anonymous "Char") "ofNat") (d 7058) :=
  .str (spell2608 replay) (absorb_path replay 7058 [154, 2608] (by decide))

private theorem spell7387 : Spelled log (.str .anonymous "eagerReduce") (d 7387) :=
  .str (spell471 replay) (absorb_path replay 7387 [345, 471, 346] (by decide))

private theorem spell7396 : Spelled log (.str (.str .anonymous "Nat") "gcd") (d 7396) :=
  .str (spell495 replay) (absorb_path replay 7396 [347, 495] (by decide))

private theorem spell8135 : Spelled log (.str (.str .anonymous "Nat") "land") (d 8135) :=
  .str (spell495 replay) (absorb_path replay 8135 [366, 495] (by decide))

private theorem spell8333 : Spelled log (.str (.str .anonymous "Nat") "lor") (d 8333) :=
  .str (spell495 replay) (absorb_path replay 8333 [371, 495] (by decide))

private theorem spell8339 : Spelled log (.str (.str .anonymous "Nat") "xor") (d 8339) :=
  .str (spell495 replay) (absorb_path replay 8339 [372, 495] (by decide))

private theorem spell8480 : Spelled log (.str (.str .anonymous "Nat") "shiftLeft") (d 8480) :=
  .str (spell495 replay) (absorb_path replay 8480 [378, 495, 379] (by decide))

private theorem spell8690 : Spelled log (.str (.str .anonymous "Nat") "shiftRight") (d 8690) :=
  .str (spell495 replay) (absorb_path replay 8690 [386, 495, 387] (by decide))

private theorem spell8718 : Spelled log (.str .anonymous "Quot") (d 8718) :=
  .str (spell471 replay) (absorb_path replay 8718 [388, 471] (by decide))

private theorem spell8723 : Spelled log (.str (.str .anonymous "Quot") "mk") (d 8723) :=
  .str (spell8718 replay) (absorb_path replay 8723 [71, 8718] (by decide))

private theorem spell8727 : Spelled log (.str (.str .anonymous "Quot") "lift") (d 8727) :=
  .str (spell8718 replay) (absorb_path replay 8727 [392, 8718] (by decide))

private theorem spell8731 : Spelled log (.str (.str .anonymous "Quot") "ind") (d 8731) :=
  .str (spell8718 replay) (absorb_path replay 8731 [394, 8718] (by decide))

private theorem spell8735 : Spelled log (.str (.str .anonymous "Quot") "sound") (d 8735) :=
  .str (spell8718 replay) (absorb_path replay 8735 [396, 8718] (by decide))

private theorem spell8767 : Spelled log (.str .anonymous "optParam") (d 8767) :=
  .str (spell471 replay) (absorb_path replay 8767 [398, 471, 117] (by decide))

private theorem spell8777 : Spelled log (.str .anonymous "autoParam") (d 8777) :=
  .str (spell471 replay) (absorb_path replay 8777 [399, 471, 400] (by decide))

private theorem spell9653 : Spelled log (.str .anonymous "semiOutParam") (d 9653) :=
  .str (spell471 replay) (absorb_path replay 9653 [456, 471, 457] (by decide))

set_option maxHeartbeats 800000 in
/-- Every name pin is the digest of its label. -/
theorem spelled (i : Index) : Spelled log (label i) (namePin params i) := by
  rw [(pinDigests_of_replay replay i.isLt).1]
  fin_cases i
  · exact spell495 replay
  · exact spell503 replay
  · exact spell509 replay
  · exact spell622 replay
  · exact spell626 replay
  · exact spell672 replay
  · exact spell7033 replay
  · exact spell2608 replay
  · exact spell7058 replay
  · exact spell704 replay
  · exact spell712 replay
  · exact spell3003 replay
  · exact spell7387 replay
  · exact spell2340 replay
  · exact spell4786 replay
  · exact spell5716 replay
  · exact spell6127 replay
  · exact spell2251 replay
  · exact spell5358 replay
  · exact spell5176 replay
  · exact spell7396 replay
  · exact spell1729 replay
  · exact spell8135 replay
  · exact spell8333 replay
  · exact spell8339 replay
  · exact spell8480 replay
  · exact spell8690 replay
  · exact spell8718 replay
  · exact spell8723 replay
  · exact spell8727 replay
  · exact spell8731 replay
  · exact spell8735 replay
  · exact spell8767 replay
  · exact spell8777 replay
  · exact spell1259 replay
  · exact spell9653 replay

end VLean.EndToEnd.Pins
