import Proof.EndToEnd.Readback.Pins.Paths
import Proof.EndToEnd.Readback.Address

/-! Decode the string components in the reserved name roots. -/

set_option autoImplicit false
set_option maxRecDepth 3000
namespace VLean.EndToEnd.Pins
open Swirl K J0 Encoder
open K.Expressions (blocks)
open private nameDepth nameStep from Proof.EndToEnd.Readback.Name
open private decode_string from Proof.EndToEnd.Readback.Literals
open private codePoints from Proof.EndToEnd.Encoder.Term
variable {arena : Nat → Vector F 8} {params : Array F} {log : J0.Log}
  (replay : ExportCore.SetupReplay arena params log) (good : ¬J0.Bad log)
local notation "d" n => Vector.toList (arena n)

include replay good

omit replay good in
private theorem read_string {x parent : J0.Digest} {name : ConLeche.Name} {str : String}
    {inline : List F} {count : F} {tail : List J0.Digest}
    (prior : ReadsName log parent name)
    (opened : blocks log x = (33 :: count :: inline) :: parent :: tail)
    (words : (inline ++ tail.flatten).take count.val = (codePoints str).map ofNat) :
    ReadsName log x (.str name str) := by
  obtain ⟨k, previous⟩ := prior
  refine ⟨k+1, ?_⟩
  rintro (_|n) hn
  · omega
  rw [nameDepth, opened]
  change ConLeche.Name.str (nameDepth log n parent)
    (K.Literals.stringValue ((inline ++ tail.flatten).take count.val)) = _
  rw [words, decode_string, previous _ (Nat.le_of_succ_le_succ hn)]

theorem name471 : ReadsName log (d 471) .anonymous := by
  refine ⟨1, ?_⟩
  rintro (_|n) hn
  · omega
  rw [nameDepth, read_path replay good 471 [12] (by decide)]
  rfl

theorem name495 : ReadsName log (d 495) (.str .anonymous "Nat") := by
  have opened : blocks log (d 495) = [[33, 3, 78, 97, 116, 0, 0, 0], (d 471)] :=
    read_path replay good 495 [34, 471] (by decide)
  exact read_string (name471 replay good) opened rfl

theorem name503 : ReadsName log (d 503) (.str (.str .anonymous "Nat") "zero") := by
  have opened : blocks log (d 503) = [[33, 4, 122, 101, 114, 111, 0, 0], (d 495)] :=
    read_path replay good 503 [37, 495] (by decide)
  exact read_string (name495 replay good) opened rfl

theorem name509 : ReadsName log (d 509) (.str (.str .anonymous "Nat") "succ") := by
  have opened : blocks log (d 509) = [[33, 4, 115, 117, 99, 99, 0, 0], (d 495)] :=
    read_path replay good 509 [39, 495] (by decide)
  exact read_string (name495 replay good) opened rfl

theorem name621 : ReadsName log (d 621) (.str .anonymous "Bool") := by
  have opened : blocks log (d 621) = [[33, 4, 66, 111, 111, 108, 0, 0], (d 471)] :=
    read_path replay good 621 [62, 471] (by decide)
  exact read_string (name471 replay good) opened rfl

theorem name622 : ReadsName log (d 622) (.str (.str .anonymous "Bool") "true") := by
  have opened : blocks log (d 622) = [[33, 4, 116, 114, 117, 101, 0, 0], (d 621)] :=
    read_path replay good 622 [61, 621] (by decide)
  exact read_string (name621 replay good) opened rfl

theorem name626 : ReadsName log (d 626) (.str (.str .anonymous "Bool") "false") := by
  have opened : blocks log (d 626) = [[33, 5, 102, 97, 108, 115, 101, 0], (d 621)] :=
    read_path replay good 626 [63, 621] (by decide)
  exact read_string (name621 replay good) opened rfl

theorem name672 : ReadsName log (d 672) (.str .anonymous "String") := by
  have opened : blocks log (d 672) = [[33, 6, 83, 116, 114, 105, 110, 103], (d 471)] :=
    read_path replay good 672 [65, 471] (by decide)
  exact read_string (name471 replay good) opened rfl

theorem name700 : ReadsName log (d 700) (.str .anonymous "List") := by
  have opened : blocks log (d 700) = [[33, 4, 76, 105, 115, 116, 0, 0], (d 471)] :=
    read_path replay good 700 [74, 471] (by decide)
  exact read_string (name471 replay good) opened rfl

theorem name704 : ReadsName log (d 704) (.str (.str .anonymous "List") "nil") := by
  have opened : blocks log (d 704) = [[33, 3, 110, 105, 108, 0, 0, 0], (d 700)] :=
    read_path replay good 704 [75, 700] (by decide)
  exact read_string (name700 replay good) opened rfl

theorem name712 : ReadsName log (d 712) (.str (.str .anonymous "List") "cons") := by
  have opened : blocks log (d 712) = [[33, 4, 99, 111, 110, 115, 0, 0], (d 700)] :=
    read_path replay good 712 [76, 700] (by decide)
  exact read_string (name700 replay good) opened rfl

theorem name1259 : ReadsName log (d 1259) (.str .anonymous "outParam") := by
  have opened : blocks log (d 1259) = [[33, 8, 111, 117, 116, 80, 97, 114], (d 471), [97, 109, 0, 0, 0, 0, 0, 0]] :=
    read_path replay good 1259 [116, 471, 117] (by decide)
  exact read_string (name471 replay good) opened rfl

theorem name1729 : ReadsName log (d 1729) (.str (.str .anonymous "Nat") "pow") := by
  have opened : blocks log (d 1729) = [[33, 3, 112, 111, 119, 0, 0, 0], (d 495)] :=
    read_path replay good 1729 [133, 495] (by decide)
  exact read_string (name495 replay good) opened rfl

theorem name2251 : ReadsName log (d 2251) (.str (.str .anonymous "Nat") "mul") := by
  have opened : blocks log (d 2251) = [[33, 3, 109, 117, 108, 0, 0, 0], (d 495)] :=
    read_path replay good 2251 [166, 495] (by decide)
  exact read_string (name495 replay good) opened rfl

theorem name2340 : ReadsName log (d 2340) (.str (.str .anonymous "Nat") "add") := by
  have opened : blocks log (d 2340) = [[33, 3, 97, 100, 100, 0, 0, 0], (d 495)] :=
    read_path replay good 2340 [167, 495] (by decide)
  exact read_string (name495 replay good) opened rfl

theorem name2608 : ReadsName log (d 2608) (.str .anonymous "Char") := by
  have opened : blocks log (d 2608) = [[33, 4, 67, 104, 97, 114, 0, 0], (d 471)] :=
    read_path replay good 2608 [176, 471] (by decide)
  exact read_string (name471 replay good) opened rfl

theorem name3003 : ReadsName log (d 3003) (.str .anonymous "Eq") := by
  have opened : blocks log (d 3003) = [[33, 2, 69, 113, 0, 0, 0, 0], (d 471)] :=
    read_path replay good 3003 [200, 471] (by decide)
  exact read_string (name471 replay good) opened rfl

theorem name4786 : ReadsName log (d 4786) (.str (.str .anonymous "Nat") "ble") := by
  have opened : blocks log (d 4786) = [[33, 3, 98, 108, 101, 0, 0, 0], (d 495)] :=
    read_path replay good 4786 [248, 495] (by decide)
  exact read_string (name495 replay good) opened rfl

theorem name5176 : ReadsName log (d 5176) (.str (.str .anonymous "Nat") "mod") := by
  have opened : blocks log (d 5176) = [[33, 3, 109, 111, 100, 0, 0, 0], (d 495)] :=
    read_path replay good 5176 [258, 495] (by decide)
  exact read_string (name495 replay good) opened rfl

theorem name5358 : ReadsName log (d 5358) (.str (.str .anonymous "Nat") "div") := by
  have opened : blocks log (d 5358) = [[33, 3, 100, 105, 118, 0, 0, 0], (d 495)] :=
    read_path replay good 5358 [264, 495] (by decide)
  exact read_string (name495 replay good) opened rfl

theorem name5716 : ReadsName log (d 5716) (.str (.str .anonymous "Nat") "beq") := by
  have opened : blocks log (d 5716) = [[33, 3, 98, 101, 113, 0, 0, 0], (d 495)] :=
    read_path replay good 5716 [275, 495] (by decide)
  exact read_string (name495 replay good) opened rfl

theorem name6127 : ReadsName log (d 6127) (.str (.str .anonymous "Nat") "sub") := by
  have opened : blocks log (d 6127) = [[33, 3, 115, 117, 98, 0, 0, 0], (d 495)] :=
    read_path replay good 6127 [283, 495] (by decide)
  exact read_string (name495 replay good) opened rfl

theorem name7033 : ReadsName log (d 7033) (.str (.str .anonymous "String") "ofList") := by
  have opened : blocks log (d 7033) = [[33, 6, 111, 102, 76, 105, 115, 116], (d 672)] :=
    read_path replay good 7033 [319, 672] (by decide)
  exact read_string (name672 replay good) opened rfl

theorem name7058 : ReadsName log (d 7058) (.str (.str .anonymous "Char") "ofNat") := by
  have opened : blocks log (d 7058) = [[33, 5, 111, 102, 78, 97, 116, 0], (d 2608)] :=
    read_path replay good 7058 [154, 2608] (by decide)
  exact read_string (name2608 replay good) opened rfl

theorem name7387 : ReadsName log (d 7387) (.str .anonymous "eagerReduce") := by
  have opened : blocks log (d 7387) = [[33, 11, 101, 97, 103, 101, 114, 82], (d 471), [101, 100, 117, 99, 101, 0, 0, 0]] :=
    read_path replay good 7387 [345, 471, 346] (by decide)
  exact read_string (name471 replay good) opened rfl

theorem name7396 : ReadsName log (d 7396) (.str (.str .anonymous "Nat") "gcd") := by
  have opened : blocks log (d 7396) = [[33, 3, 103, 99, 100, 0, 0, 0], (d 495)] :=
    read_path replay good 7396 [347, 495] (by decide)
  exact read_string (name495 replay good) opened rfl

theorem name8135 : ReadsName log (d 8135) (.str (.str .anonymous "Nat") "land") := by
  have opened : blocks log (d 8135) = [[33, 4, 108, 97, 110, 100, 0, 0], (d 495)] :=
    read_path replay good 8135 [366, 495] (by decide)
  exact read_string (name495 replay good) opened rfl

theorem name8333 : ReadsName log (d 8333) (.str (.str .anonymous "Nat") "lor") := by
  have opened : blocks log (d 8333) = [[33, 3, 108, 111, 114, 0, 0, 0], (d 495)] :=
    read_path replay good 8333 [371, 495] (by decide)
  exact read_string (name495 replay good) opened rfl

theorem name8339 : ReadsName log (d 8339) (.str (.str .anonymous "Nat") "xor") := by
  have opened : blocks log (d 8339) = [[33, 3, 120, 111, 114, 0, 0, 0], (d 495)] :=
    read_path replay good 8339 [372, 495] (by decide)
  exact read_string (name495 replay good) opened rfl

theorem name8480 : ReadsName log (d 8480) (.str (.str .anonymous "Nat") "shiftLeft") := by
  have opened : blocks log (d 8480) = [[33, 9, 115, 104, 105, 102, 116, 76], (d 495), [101, 102, 116, 0, 0, 0, 0, 0]] :=
    read_path replay good 8480 [378, 495, 379] (by decide)
  exact read_string (name495 replay good) opened rfl

theorem name8690 : ReadsName log (d 8690) (.str (.str .anonymous "Nat") "shiftRight") := by
  have opened : blocks log (d 8690) = [[33, 10, 115, 104, 105, 102, 116, 82], (d 495), [105, 103, 104, 116, 0, 0, 0, 0]] :=
    read_path replay good 8690 [386, 495, 387] (by decide)
  exact read_string (name495 replay good) opened rfl

theorem name8718 : ReadsName log (d 8718) (.str .anonymous "Quot") := by
  have opened : blocks log (d 8718) = [[33, 4, 81, 117, 111, 116, 0, 0], (d 471)] :=
    read_path replay good 8718 [388, 471] (by decide)
  exact read_string (name471 replay good) opened rfl

theorem name8723 : ReadsName log (d 8723) (.str (.str .anonymous "Quot") "mk") := by
  have opened : blocks log (d 8723) = [[33, 2, 109, 107, 0, 0, 0, 0], (d 8718)] :=
    read_path replay good 8723 [71, 8718] (by decide)
  exact read_string (name8718 replay good) opened rfl

theorem name8727 : ReadsName log (d 8727) (.str (.str .anonymous "Quot") "lift") := by
  have opened : blocks log (d 8727) = [[33, 4, 108, 105, 102, 116, 0, 0], (d 8718)] :=
    read_path replay good 8727 [392, 8718] (by decide)
  exact read_string (name8718 replay good) opened rfl

theorem name8731 : ReadsName log (d 8731) (.str (.str .anonymous "Quot") "ind") := by
  have opened : blocks log (d 8731) = [[33, 3, 105, 110, 100, 0, 0, 0], (d 8718)] :=
    read_path replay good 8731 [394, 8718] (by decide)
  exact read_string (name8718 replay good) opened rfl

theorem name8735 : ReadsName log (d 8735) (.str (.str .anonymous "Quot") "sound") := by
  have opened : blocks log (d 8735) = [[33, 5, 115, 111, 117, 110, 100, 0], (d 8718)] :=
    read_path replay good 8735 [396, 8718] (by decide)
  exact read_string (name8718 replay good) opened rfl

theorem name8767 : ReadsName log (d 8767) (.str .anonymous "optParam") := by
  have opened : blocks log (d 8767) = [[33, 8, 111, 112, 116, 80, 97, 114], (d 471), [97, 109, 0, 0, 0, 0, 0, 0]] :=
    read_path replay good 8767 [398, 471, 117] (by decide)
  exact read_string (name471 replay good) opened rfl

theorem name8777 : ReadsName log (d 8777) (.str .anonymous "autoParam") := by
  have opened : blocks log (d 8777) = [[33, 9, 97, 117, 116, 111, 80, 97], (d 471), [114, 97, 109, 0, 0, 0, 0, 0]] :=
    read_path replay good 8777 [399, 471, 400] (by decide)
  exact read_string (name471 replay good) opened rfl

theorem name9653 : ReadsName log (d 9653) (.str .anonymous "semiOutParam") := by
  have opened : blocks log (d 9653) = [[33, 12, 115, 101, 109, 105, 79, 117], (d 471), [116, 80, 97, 114, 97, 109, 0, 0]] :=
    read_path replay good 9653 [456, 471, 457] (by decide)
  exact read_string (name471 replay good) opened rfl

end VLean.EndToEnd.Pins
