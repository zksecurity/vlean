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

theorem name470 : ReadsName log (d 470) .anonymous := by
  refine ⟨1, ?_⟩
  rintro (_|n) hn
  · omega
  rw [nameDepth, read_path replay good 470 [12] (by decide)]
  rfl

theorem name494 : ReadsName log (d 494) (.str .anonymous "Nat") := by
  have opened : blocks log (d 494) = [[33, 3, 78, 97, 116, 0, 0, 0], (d 470)] :=
    read_path replay good 494 [34, 470] (by decide)
  exact read_string (name470 replay good) opened rfl

theorem name502 : ReadsName log (d 502) (.str (.str .anonymous "Nat") "zero") := by
  have opened : blocks log (d 502) = [[33, 4, 122, 101, 114, 111, 0, 0], (d 494)] :=
    read_path replay good 502 [37, 494] (by decide)
  exact read_string (name494 replay good) opened rfl

theorem name508 : ReadsName log (d 508) (.str (.str .anonymous "Nat") "succ") := by
  have opened : blocks log (d 508) = [[33, 4, 115, 117, 99, 99, 0, 0], (d 494)] :=
    read_path replay good 508 [39, 494] (by decide)
  exact read_string (name494 replay good) opened rfl

theorem name620 : ReadsName log (d 620) (.str .anonymous "Bool") := by
  have opened : blocks log (d 620) = [[33, 4, 66, 111, 111, 108, 0, 0], (d 470)] :=
    read_path replay good 620 [62, 470] (by decide)
  exact read_string (name470 replay good) opened rfl

theorem name621 : ReadsName log (d 621) (.str (.str .anonymous "Bool") "true") := by
  have opened : blocks log (d 621) = [[33, 4, 116, 114, 117, 101, 0, 0], (d 620)] :=
    read_path replay good 621 [61, 620] (by decide)
  exact read_string (name620 replay good) opened rfl

theorem name625 : ReadsName log (d 625) (.str (.str .anonymous "Bool") "false") := by
  have opened : blocks log (d 625) = [[33, 5, 102, 97, 108, 115, 101, 0], (d 620)] :=
    read_path replay good 625 [63, 620] (by decide)
  exact read_string (name620 replay good) opened rfl

theorem name671 : ReadsName log (d 671) (.str .anonymous "String") := by
  have opened : blocks log (d 671) = [[33, 6, 83, 116, 114, 105, 110, 103], (d 470)] :=
    read_path replay good 671 [65, 470] (by decide)
  exact read_string (name470 replay good) opened rfl

theorem name699 : ReadsName log (d 699) (.str .anonymous "List") := by
  have opened : blocks log (d 699) = [[33, 4, 76, 105, 115, 116, 0, 0], (d 470)] :=
    read_path replay good 699 [74, 470] (by decide)
  exact read_string (name470 replay good) opened rfl

theorem name703 : ReadsName log (d 703) (.str (.str .anonymous "List") "nil") := by
  have opened : blocks log (d 703) = [[33, 3, 110, 105, 108, 0, 0, 0], (d 699)] :=
    read_path replay good 703 [75, 699] (by decide)
  exact read_string (name699 replay good) opened rfl

theorem name711 : ReadsName log (d 711) (.str (.str .anonymous "List") "cons") := by
  have opened : blocks log (d 711) = [[33, 4, 99, 111, 110, 115, 0, 0], (d 699)] :=
    read_path replay good 711 [76, 699] (by decide)
  exact read_string (name699 replay good) opened rfl

theorem name1258 : ReadsName log (d 1258) (.str .anonymous "outParam") := by
  have opened : blocks log (d 1258) = [[33, 8, 111, 117, 116, 80, 97, 114], (d 470), [97, 109, 0, 0, 0, 0, 0, 0]] :=
    read_path replay good 1258 [116, 470, 117] (by decide)
  exact read_string (name470 replay good) opened rfl

theorem name1728 : ReadsName log (d 1728) (.str (.str .anonymous "Nat") "pow") := by
  have opened : blocks log (d 1728) = [[33, 3, 112, 111, 119, 0, 0, 0], (d 494)] :=
    read_path replay good 1728 [133, 494] (by decide)
  exact read_string (name494 replay good) opened rfl

theorem name2250 : ReadsName log (d 2250) (.str (.str .anonymous "Nat") "mul") := by
  have opened : blocks log (d 2250) = [[33, 3, 109, 117, 108, 0, 0, 0], (d 494)] :=
    read_path replay good 2250 [165, 494] (by decide)
  exact read_string (name494 replay good) opened rfl

theorem name2339 : ReadsName log (d 2339) (.str (.str .anonymous "Nat") "add") := by
  have opened : blocks log (d 2339) = [[33, 3, 97, 100, 100, 0, 0, 0], (d 494)] :=
    read_path replay good 2339 [166, 494] (by decide)
  exact read_string (name494 replay good) opened rfl

theorem name2607 : ReadsName log (d 2607) (.str .anonymous "Char") := by
  have opened : blocks log (d 2607) = [[33, 4, 67, 104, 97, 114, 0, 0], (d 470)] :=
    read_path replay good 2607 [175, 470] (by decide)
  exact read_string (name470 replay good) opened rfl

theorem name3002 : ReadsName log (d 3002) (.str .anonymous "Eq") := by
  have opened : blocks log (d 3002) = [[33, 2, 69, 113, 0, 0, 0, 0], (d 470)] :=
    read_path replay good 3002 [199, 470] (by decide)
  exact read_string (name470 replay good) opened rfl

theorem name4785 : ReadsName log (d 4785) (.str (.str .anonymous "Nat") "ble") := by
  have opened : blocks log (d 4785) = [[33, 3, 98, 108, 101, 0, 0, 0], (d 494)] :=
    read_path replay good 4785 [247, 494] (by decide)
  exact read_string (name494 replay good) opened rfl

theorem name5175 : ReadsName log (d 5175) (.str (.str .anonymous "Nat") "mod") := by
  have opened : blocks log (d 5175) = [[33, 3, 109, 111, 100, 0, 0, 0], (d 494)] :=
    read_path replay good 5175 [257, 494] (by decide)
  exact read_string (name494 replay good) opened rfl

theorem name5357 : ReadsName log (d 5357) (.str (.str .anonymous "Nat") "div") := by
  have opened : blocks log (d 5357) = [[33, 3, 100, 105, 118, 0, 0, 0], (d 494)] :=
    read_path replay good 5357 [263, 494] (by decide)
  exact read_string (name494 replay good) opened rfl

theorem name5715 : ReadsName log (d 5715) (.str (.str .anonymous "Nat") "beq") := by
  have opened : blocks log (d 5715) = [[33, 3, 98, 101, 113, 0, 0, 0], (d 494)] :=
    read_path replay good 5715 [274, 494] (by decide)
  exact read_string (name494 replay good) opened rfl

theorem name6126 : ReadsName log (d 6126) (.str (.str .anonymous "Nat") "sub") := by
  have opened : blocks log (d 6126) = [[33, 3, 115, 117, 98, 0, 0, 0], (d 494)] :=
    read_path replay good 6126 [282, 494] (by decide)
  exact read_string (name494 replay good) opened rfl

theorem name7032 : ReadsName log (d 7032) (.str (.str .anonymous "String") "ofList") := by
  have opened : blocks log (d 7032) = [[33, 6, 111, 102, 76, 105, 115, 116], (d 671)] :=
    read_path replay good 7032 [318, 671] (by decide)
  exact read_string (name671 replay good) opened rfl

theorem name7057 : ReadsName log (d 7057) (.str (.str .anonymous "Char") "ofNat") := by
  have opened : blocks log (d 7057) = [[33, 5, 111, 102, 78, 97, 116, 0], (d 2607)] :=
    read_path replay good 7057 [153, 2607] (by decide)
  exact read_string (name2607 replay good) opened rfl

theorem name7386 : ReadsName log (d 7386) (.str .anonymous "eagerReduce") := by
  have opened : blocks log (d 7386) = [[33, 11, 101, 97, 103, 101, 114, 82], (d 470), [101, 100, 117, 99, 101, 0, 0, 0]] :=
    read_path replay good 7386 [344, 470, 345] (by decide)
  exact read_string (name470 replay good) opened rfl

theorem name7395 : ReadsName log (d 7395) (.str (.str .anonymous "Nat") "gcd") := by
  have opened : blocks log (d 7395) = [[33, 3, 103, 99, 100, 0, 0, 0], (d 494)] :=
    read_path replay good 7395 [346, 494] (by decide)
  exact read_string (name494 replay good) opened rfl

theorem name8134 : ReadsName log (d 8134) (.str (.str .anonymous "Nat") "land") := by
  have opened : blocks log (d 8134) = [[33, 4, 108, 97, 110, 100, 0, 0], (d 494)] :=
    read_path replay good 8134 [365, 494] (by decide)
  exact read_string (name494 replay good) opened rfl

theorem name8332 : ReadsName log (d 8332) (.str (.str .anonymous "Nat") "lor") := by
  have opened : blocks log (d 8332) = [[33, 3, 108, 111, 114, 0, 0, 0], (d 494)] :=
    read_path replay good 8332 [370, 494] (by decide)
  exact read_string (name494 replay good) opened rfl

theorem name8338 : ReadsName log (d 8338) (.str (.str .anonymous "Nat") "xor") := by
  have opened : blocks log (d 8338) = [[33, 3, 120, 111, 114, 0, 0, 0], (d 494)] :=
    read_path replay good 8338 [371, 494] (by decide)
  exact read_string (name494 replay good) opened rfl

theorem name8479 : ReadsName log (d 8479) (.str (.str .anonymous "Nat") "shiftLeft") := by
  have opened : blocks log (d 8479) = [[33, 9, 115, 104, 105, 102, 116, 76], (d 494), [101, 102, 116, 0, 0, 0, 0, 0]] :=
    read_path replay good 8479 [377, 494, 378] (by decide)
  exact read_string (name494 replay good) opened rfl

theorem name8689 : ReadsName log (d 8689) (.str (.str .anonymous "Nat") "shiftRight") := by
  have opened : blocks log (d 8689) = [[33, 10, 115, 104, 105, 102, 116, 82], (d 494), [105, 103, 104, 116, 0, 0, 0, 0]] :=
    read_path replay good 8689 [385, 494, 386] (by decide)
  exact read_string (name494 replay good) opened rfl

theorem name8717 : ReadsName log (d 8717) (.str .anonymous "Quot") := by
  have opened : blocks log (d 8717) = [[33, 4, 81, 117, 111, 116, 0, 0], (d 470)] :=
    read_path replay good 8717 [387, 470] (by decide)
  exact read_string (name470 replay good) opened rfl

theorem name8722 : ReadsName log (d 8722) (.str (.str .anonymous "Quot") "mk") := by
  have opened : blocks log (d 8722) = [[33, 2, 109, 107, 0, 0, 0, 0], (d 8717)] :=
    read_path replay good 8722 [71, 8717] (by decide)
  exact read_string (name8717 replay good) opened rfl

theorem name8726 : ReadsName log (d 8726) (.str (.str .anonymous "Quot") "lift") := by
  have opened : blocks log (d 8726) = [[33, 4, 108, 105, 102, 116, 0, 0], (d 8717)] :=
    read_path replay good 8726 [391, 8717] (by decide)
  exact read_string (name8717 replay good) opened rfl

theorem name8730 : ReadsName log (d 8730) (.str (.str .anonymous "Quot") "ind") := by
  have opened : blocks log (d 8730) = [[33, 3, 105, 110, 100, 0, 0, 0], (d 8717)] :=
    read_path replay good 8730 [393, 8717] (by decide)
  exact read_string (name8717 replay good) opened rfl

theorem name8734 : ReadsName log (d 8734) (.str (.str .anonymous "Quot") "sound") := by
  have opened : blocks log (d 8734) = [[33, 5, 115, 111, 117, 110, 100, 0], (d 8717)] :=
    read_path replay good 8734 [395, 8717] (by decide)
  exact read_string (name8717 replay good) opened rfl

theorem name8766 : ReadsName log (d 8766) (.str .anonymous "optParam") := by
  have opened : blocks log (d 8766) = [[33, 8, 111, 112, 116, 80, 97, 114], (d 470), [97, 109, 0, 0, 0, 0, 0, 0]] :=
    read_path replay good 8766 [397, 470, 117] (by decide)
  exact read_string (name470 replay good) opened rfl

theorem name8776 : ReadsName log (d 8776) (.str .anonymous "autoParam") := by
  have opened : blocks log (d 8776) = [[33, 9, 97, 117, 116, 111, 80, 97], (d 470), [114, 97, 109, 0, 0, 0, 0, 0]] :=
    read_path replay good 8776 [398, 470, 399] (by decide)
  exact read_string (name470 replay good) opened rfl

theorem name9652 : ReadsName log (d 9652) (.str .anonymous "semiOutParam") := by
  have opened : blocks log (d 9652) = [[33, 12, 115, 101, 109, 105, 79, 117], (d 470), [116, 80, 97, 114, 97, 109, 0, 0]] :=
    read_path replay good 9652 [455, 470, 456] (by decide)
  exact read_string (name470 replay good) opened rfl

end VLean.EndToEnd.Pins
