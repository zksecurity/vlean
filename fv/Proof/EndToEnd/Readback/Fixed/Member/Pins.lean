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

private theorem spell470 : Spelled log .anonymous (d 470) :=
  .anonymous (absorb_path replay 470 [12] (by decide))

private theorem spell494 : Spelled log (.str .anonymous "Nat") (d 494) :=
  .str (spell470 replay) (absorb_path replay 494 [34, 470] (by decide))

private theorem spell502 : Spelled log (.str (.str .anonymous "Nat") "zero") (d 502) :=
  .str (spell494 replay) (absorb_path replay 502 [37, 494] (by decide))

private theorem spell508 : Spelled log (.str (.str .anonymous "Nat") "succ") (d 508) :=
  .str (spell494 replay) (absorb_path replay 508 [39, 494] (by decide))

private theorem spell620 : Spelled log (.str .anonymous "Bool") (d 620) :=
  .str (spell470 replay) (absorb_path replay 620 [62, 470] (by decide))

private theorem spell621 : Spelled log (.str (.str .anonymous "Bool") "true") (d 621) :=
  .str (spell620 replay) (absorb_path replay 621 [61, 620] (by decide))

private theorem spell625 : Spelled log (.str (.str .anonymous "Bool") "false") (d 625) :=
  .str (spell620 replay) (absorb_path replay 625 [63, 620] (by decide))

private theorem spell671 : Spelled log (.str .anonymous "String") (d 671) :=
  .str (spell470 replay) (absorb_path replay 671 [65, 470] (by decide))

private theorem spell699 : Spelled log (.str .anonymous "List") (d 699) :=
  .str (spell470 replay) (absorb_path replay 699 [74, 470] (by decide))

private theorem spell703 : Spelled log (.str (.str .anonymous "List") "nil") (d 703) :=
  .str (spell699 replay) (absorb_path replay 703 [75, 699] (by decide))

private theorem spell711 : Spelled log (.str (.str .anonymous "List") "cons") (d 711) :=
  .str (spell699 replay) (absorb_path replay 711 [76, 699] (by decide))

private theorem spell1258 : Spelled log (.str .anonymous "outParam") (d 1258) :=
  .str (spell470 replay) (absorb_path replay 1258 [116, 470, 117] (by decide))

private theorem spell1728 : Spelled log (.str (.str .anonymous "Nat") "pow") (d 1728) :=
  .str (spell494 replay) (absorb_path replay 1728 [133, 494] (by decide))

private theorem spell2250 : Spelled log (.str (.str .anonymous "Nat") "mul") (d 2250) :=
  .str (spell494 replay) (absorb_path replay 2250 [165, 494] (by decide))

private theorem spell2339 : Spelled log (.str (.str .anonymous "Nat") "add") (d 2339) :=
  .str (spell494 replay) (absorb_path replay 2339 [166, 494] (by decide))

private theorem spell2607 : Spelled log (.str .anonymous "Char") (d 2607) :=
  .str (spell470 replay) (absorb_path replay 2607 [175, 470] (by decide))

private theorem spell3002 : Spelled log (.str .anonymous "Eq") (d 3002) :=
  .str (spell470 replay) (absorb_path replay 3002 [199, 470] (by decide))

private theorem spell4785 : Spelled log (.str (.str .anonymous "Nat") "ble") (d 4785) :=
  .str (spell494 replay) (absorb_path replay 4785 [247, 494] (by decide))

private theorem spell5175 : Spelled log (.str (.str .anonymous "Nat") "mod") (d 5175) :=
  .str (spell494 replay) (absorb_path replay 5175 [257, 494] (by decide))

private theorem spell5357 : Spelled log (.str (.str .anonymous "Nat") "div") (d 5357) :=
  .str (spell494 replay) (absorb_path replay 5357 [263, 494] (by decide))

private theorem spell5715 : Spelled log (.str (.str .anonymous "Nat") "beq") (d 5715) :=
  .str (spell494 replay) (absorb_path replay 5715 [274, 494] (by decide))

private theorem spell6126 : Spelled log (.str (.str .anonymous "Nat") "sub") (d 6126) :=
  .str (spell494 replay) (absorb_path replay 6126 [282, 494] (by decide))

private theorem spell7032 : Spelled log (.str (.str .anonymous "String") "ofList") (d 7032) :=
  .str (spell671 replay) (absorb_path replay 7032 [318, 671] (by decide))

private theorem spell7057 : Spelled log (.str (.str .anonymous "Char") "ofNat") (d 7057) :=
  .str (spell2607 replay) (absorb_path replay 7057 [153, 2607] (by decide))

private theorem spell7386 : Spelled log (.str .anonymous "eagerReduce") (d 7386) :=
  .str (spell470 replay) (absorb_path replay 7386 [344, 470, 345] (by decide))

private theorem spell7395 : Spelled log (.str (.str .anonymous "Nat") "gcd") (d 7395) :=
  .str (spell494 replay) (absorb_path replay 7395 [346, 494] (by decide))

private theorem spell8134 : Spelled log (.str (.str .anonymous "Nat") "land") (d 8134) :=
  .str (spell494 replay) (absorb_path replay 8134 [365, 494] (by decide))

private theorem spell8332 : Spelled log (.str (.str .anonymous "Nat") "lor") (d 8332) :=
  .str (spell494 replay) (absorb_path replay 8332 [370, 494] (by decide))

private theorem spell8338 : Spelled log (.str (.str .anonymous "Nat") "xor") (d 8338) :=
  .str (spell494 replay) (absorb_path replay 8338 [371, 494] (by decide))

private theorem spell8479 : Spelled log (.str (.str .anonymous "Nat") "shiftLeft") (d 8479) :=
  .str (spell494 replay) (absorb_path replay 8479 [377, 494, 378] (by decide))

private theorem spell8689 : Spelled log (.str (.str .anonymous "Nat") "shiftRight") (d 8689) :=
  .str (spell494 replay) (absorb_path replay 8689 [385, 494, 386] (by decide))

private theorem spell8717 : Spelled log (.str .anonymous "Quot") (d 8717) :=
  .str (spell470 replay) (absorb_path replay 8717 [387, 470] (by decide))

private theorem spell8722 : Spelled log (.str (.str .anonymous "Quot") "mk") (d 8722) :=
  .str (spell8717 replay) (absorb_path replay 8722 [71, 8717] (by decide))

private theorem spell8726 : Spelled log (.str (.str .anonymous "Quot") "lift") (d 8726) :=
  .str (spell8717 replay) (absorb_path replay 8726 [391, 8717] (by decide))

private theorem spell8730 : Spelled log (.str (.str .anonymous "Quot") "ind") (d 8730) :=
  .str (spell8717 replay) (absorb_path replay 8730 [393, 8717] (by decide))

private theorem spell8734 : Spelled log (.str (.str .anonymous "Quot") "sound") (d 8734) :=
  .str (spell8717 replay) (absorb_path replay 8734 [395, 8717] (by decide))

private theorem spell8766 : Spelled log (.str .anonymous "optParam") (d 8766) :=
  .str (spell470 replay) (absorb_path replay 8766 [397, 470, 117] (by decide))

private theorem spell8776 : Spelled log (.str .anonymous "autoParam") (d 8776) :=
  .str (spell470 replay) (absorb_path replay 8776 [398, 470, 399] (by decide))

private theorem spell9652 : Spelled log (.str .anonymous "semiOutParam") (d 9652) :=
  .str (spell470 replay) (absorb_path replay 9652 [455, 470, 456] (by decide))

set_option maxHeartbeats 800000 in
/-- Every name pin is the digest of its label. -/
theorem spelled (i : Index) : Spelled log (label i) (namePin params i) := by
  rw [(pinDigests_of_replay replay i.isLt).1]
  fin_cases i
  · exact spell494 replay
  · exact spell502 replay
  · exact spell508 replay
  · exact spell621 replay
  · exact spell625 replay
  · exact spell671 replay
  · exact spell7032 replay
  · exact spell2607 replay
  · exact spell7057 replay
  · exact spell703 replay
  · exact spell711 replay
  · exact spell3002 replay
  · exact spell7386 replay
  · exact spell2339 replay
  · exact spell4785 replay
  · exact spell5715 replay
  · exact spell6126 replay
  · exact spell2250 replay
  · exact spell5357 replay
  · exact spell5175 replay
  · exact spell7395 replay
  · exact spell1728 replay
  · exact spell8134 replay
  · exact spell8332 replay
  · exact spell8338 replay
  · exact spell8479 replay
  · exact spell8689 replay
  · exact spell8717 replay
  · exact spell8722 replay
  · exact spell8726 replay
  · exact spell8730 replay
  · exact spell8734 replay
  · exact spell8766 replay
  · exact spell8776 replay
  · exact spell1258 replay
  · exact spell9652 replay

end VLean.EndToEnd.Pins
