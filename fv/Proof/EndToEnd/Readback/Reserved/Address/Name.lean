import Proof.EndToEnd.Readback.Reserved.Address.Trace
import Proof.EndToEnd.Readback.Pins.Name

/-! Decode the string components of the additional name roots. -/
set_option autoImplicit false
set_option maxRecDepth 3000
namespace VLean.EndToEnd.ReservedNames
open Swirl K J0 Encoder
open K.Expressions (blocks)
open private read_string from Proof.EndToEnd.Readback.Pins.Name
variable {arena : Nat → Vector F 8} {params : Array F} {log : J0.Log}
  (replay : ExportCore.SetupReplay arena params log) (good : ¬J0.Bad log)
local notation "d" n => Vector.toList (arena n)

include replay good

theorem name928 : ReadsName log (d 928) (.str .anonymous "LT") := by
  have opened : blocks log (d 928) =
      [[33, 2, 76, 84, 0, 0, 0, 0], (d 470)] :=
    read_path replay good 928 [99, 470] (by decide)
  exact read_string (Pins.name470 replay good) opened rfl

theorem name929 : ReadsName log (d 929) (.str (.str .anonymous "LT") "lt") := by
  have opened : blocks log (d 929) =
      [[33, 2, 108, 116, 0, 0, 0, 0], (d 928)] :=
    read_path replay good 929 [98, 928] (by decide)
  exact read_string (name928 replay good) opened rfl

theorem name1005 : ReadsName log (d 1005) (.str .anonymous "instLTNat") := by
  have opened : blocks log (d 1005) =
      [[33, 9, 105, 110, 115, 116, 76, 84], (d 470), [78, 97, 116, 0, 0, 0, 0, 0]] :=
    read_path replay good 1005 [102, 470, 103] (by decide)
  exact read_string (Pins.name470 replay good) opened rfl

theorem name1734 : ReadsName log (d 1734) (.str (.str .anonymous "Nat") "brecOn") := by
  have opened : blocks log (d 1734) =
      [[33, 6, 98, 114, 101, 99, 79, 110], (d 494)] :=
    read_path replay good 1734 [139, 494] (by decide)
  exact read_string (Pins.name494 replay good) opened rfl

theorem name2033 : ReadsName log (d 2033) (.str .anonymous "OfNat") := by
  have opened : blocks log (d 2033) =
      [[33, 5, 79, 102, 78, 97, 116, 0], (d 470)] :=
    read_path replay good 2033 [154, 470] (by decide)
  exact read_string (Pins.name470 replay good) opened rfl

theorem name2034 : ReadsName log (d 2034) (.str (.str .anonymous "OfNat") "ofNat") := by
  have opened : blocks log (d 2034) =
      [[33, 5, 111, 102, 78, 97, 116, 0], (d 2033)] :=
    read_path replay good 2034 [153, 2033] (by decide)
  exact read_string (name2033 replay good) opened rfl

theorem name2133 : ReadsName log (d 2133) (.str .anonymous "instOfNatNat") := by
  have opened : blocks log (d 2133) =
      [[33, 12, 105, 110, 115, 116, 79, 102], (d 470), [78, 97, 116, 78, 97, 116, 0, 0]] :=
    read_path replay good 2133 [160, 470, 161] (by decide)
  exact read_string (Pins.name470 replay good) opened rfl

theorem name2342 : ReadsName log (d 2342) (.str (.str (.str .anonymous "Nat") "add") "_f") := by
  have opened : blocks log (d 2342) =
      [[33, 2, 95, 102, 0, 0, 0, 0], (d 2339)] :=
    read_path replay good 2342 [150, 2339] (by decide)
  exact read_string (Pins.name2339 replay good) opened rfl

theorem name2258 : ReadsName log (d 2258) (.str (.str (.str .anonymous "Nat") "mul") "_f") := by
  have opened : blocks log (d 2258) =
      [[33, 2, 95, 102, 0, 0, 0, 0], (d 2250)] :=
    read_path replay good 2258 [150, 2250] (by decide)
  exact read_string (Pins.name2250 replay good) opened rfl

theorem name2005 : ReadsName log (d 2005) (.str (.str (.str .anonymous "Nat") "pow") "_f") := by
  have opened : blocks log (d 2005) =
      [[33, 2, 95, 102, 0, 0, 0, 0], (d 1728)] :=
    read_path replay good 2005 [150, 1728] (by decide)
  exact read_string (Pins.name1728 replay good) opened rfl

theorem name681 : ReadsName log (d 681) (.str .anonymous "ByteArray") := by
  have opened : blocks log (d 681) =
      [[33, 9, 66, 121, 116, 101, 65, 114], (d 470), [114, 97, 121, 0, 0, 0, 0, 0]] :=
    read_path replay good 681 [69, 470, 70] (by decide)
  exact read_string (Pins.name470 replay good) opened rfl

theorem name2613 : ReadsName log (d 2613) (.str .anonymous "UInt32") := by
  have opened : blocks log (d 2613) =
      [[33, 6, 85, 73, 110, 116, 51, 50], (d 470)] :=
    read_path replay good 2613 [176, 470] (by decide)
  exact read_string (Pins.name470 replay good) opened rfl

theorem name2780 : ReadsName log (d 2780) (.str .anonymous "And") := by
  have opened : blocks log (d 2780) =
      [[33, 3, 65, 110, 100, 0, 0, 0], (d 470)] :=
    read_path replay good 2780 [188, 470] (by decide)
  exact read_string (Pins.name470 replay good) opened rfl

theorem name2668 : ReadsName log (d 2668) (.str (.str .anonymous "Nat") "isValidChar") := by
  have opened : blocks log (d 2668) =
      [[33, 11, 105, 115, 86, 97, 108, 105], (d 494), [100, 67, 104, 97, 114, 0, 0, 0]] :=
    read_path replay good 2668 [178, 494, 179] (by decide)
  exact read_string (Pins.name494 replay good) opened rfl

theorem name2662 : ReadsName log (d 2662) (.str (.str .anonymous "UInt32") "isValidChar") := by
  have opened : blocks log (d 2662) =
      [[33, 11, 105, 115, 86, 97, 108, 105], (d 2613), [100, 67, 104, 97, 114, 0, 0, 0]] :=
    read_path replay good 2662 [178, 2613, 179] (by decide)
  exact read_string (name2613 replay good) opened rfl

theorem name4489 : ReadsName log (d 4489) (.str .anonymous "Not") := by
  have opened : blocks log (d 4489) =
      [[33, 3, 78, 111, 116, 0, 0, 0], (d 470)] :=
    read_path replay good 4489 [232, 470] (by decide)
  exact read_string (Pins.name470 replay good) opened rfl

theorem name4593 : ReadsName log (d 4593) (.str .anonymous "dite") := by
  have opened : blocks log (d 4593) =
      [[33, 4, 100, 105, 116, 101, 0, 0], (d 470)] :=
    read_path replay good 4593 [237, 470] (by decide)
  exact read_string (Pins.name470 replay good) opened rfl

theorem name4376 : ReadsName log (d 4376) (.str .anonymous "ite") := by
  have opened : blocks log (d 4376) =
      [[33, 3, 105, 116, 101, 0, 0, 0], (d 470)] :=
    read_path replay good 4376 [227, 470] (by decide)
  exact read_string (Pins.name470 replay good) opened rfl

theorem name4693 : ReadsName log (d 4693) (.str .anonymous "LE") := by
  have opened : blocks log (d 4693) =
      [[33, 2, 76, 69, 0, 0, 0, 0], (d 470)] :=
    read_path replay good 4693 [243, 470] (by decide)
  exact read_string (Pins.name470 replay good) opened rfl

theorem name4694 : ReadsName log (d 4694) (.str (.str .anonymous "LE") "le") := by
  have opened : blocks log (d 4694) =
      [[33, 2, 108, 101, 0, 0, 0, 0], (d 4693)] :=
    read_path replay good 4694 [104, 4693] (by decide)
  exact read_string (name4693 replay good) opened rfl

theorem name4740 : ReadsName log (d 4740) (.str .anonymous "instLENat") := by
  have opened : blocks log (d 4740) =
      [[33, 9, 105, 110, 115, 116, 76, 69], (d 470), [78, 97, 116, 0, 0, 0, 0, 0]] :=
    read_path replay good 4740 [244, 470, 103] (by decide)
  exact read_string (Pins.name470 replay good) opened rfl

theorem name4795 : ReadsName log (d 4795) (.str (.str (.str .anonymous "Nat") "ble") "_f") := by
  have opened : blocks log (d 4795) =
      [[33, 2, 95, 102, 0, 0, 0, 0], (d 4785)] :=
    read_path replay good 4795 [150, 4785] (by decide)
  exact read_string (Pins.name4785 replay good) opened rfl

theorem name4769 : ReadsName log (d 4769) (.str (.str .anonymous "Nat") "decLe") := by
  have opened : blocks log (d 4769) =
      [[33, 5, 100, 101, 99, 76, 101, 0], (d 494)] :=
    read_path replay good 4769 [246, 494] (by decide)
  exact read_string (Pins.name494 replay good) opened rfl

theorem name3006 : ReadsName log (d 3006) (.str (.str .anonymous "Eq") "refl") := by
  have opened : blocks log (d 3006) =
      [[33, 4, 114, 101, 102, 108, 0, 0], (d 3002)] :=
    read_path replay good 3006 [105, 3002] (by decide)
  exact read_string (Pins.name3002 replay good) opened rfl

theorem name5179 : ReadsName log (d 5179) (.str (.str (.str .anonymous "Nat") "mod") "match_1") := by
  have opened : blocks log (d 5179) =
      [[33, 7, 109, 97, 116, 99, 104, 95], (d 5175), [49, 0, 0, 0, 0, 0, 0, 0]] :=
    read_path replay good 5179 [151, 5175, 101] (by decide)
  exact read_string (Pins.name5175 replay good) opened rfl

theorem name5304 : ReadsName log (d 5304) (.str (.str .anonymous "Nat") "decLt") := by
  have opened : blocks log (d 5304) =
      [[33, 5, 100, 101, 99, 76, 116, 0], (d 494)] :=
    read_path replay good 5304 [262, 494] (by decide)
  exact read_string (Pins.name494 replay good) opened rfl

theorem name5718 : ReadsName log (d 5718) (.str (.str (.str .anonymous "Nat") "beq") "_f") := by
  have opened : blocks log (d 5718) =
      [[33, 2, 95, 102, 0, 0, 0, 0], (d 5715)] :=
    read_path replay good 5718 [150, 5715] (by decide)
  exact read_string (Pins.name5715 replay good) opened rfl

theorem name6129 : ReadsName log (d 6129) (.str (.str (.str .anonymous "Nat") "sub") "_f") := by
  have opened : blocks log (d 6129) =
      [[33, 2, 95, 102, 0, 0, 0, 0], (d 6126)] :=
    read_path replay good 6129 [150, 6126] (by decide)
  exact read_string (Pins.name6126 replay good) opened rfl

theorem name6446 : ReadsName log (d 6446) (.str (.str .anonymous "Nat") "lt_succ_self") := by
  have opened : blocks log (d 6446) =
      [[33, 12, 108, 116, 95, 115, 117, 99], (d 494), [99, 95, 115, 101, 108, 102, 0, 0]] :=
    read_path replay good 6446 [297, 494, 298] (by decide)
  exact read_string (Pins.name494 replay good) opened rfl

theorem name5294 : ReadsName log (d 5294) (.str (.str .anonymous "Nat") "modCore") := by
  have opened : blocks log (d 5294) =
      [[33, 7, 109, 111, 100, 67, 111, 114], (d 494), [101, 0, 0, 0, 0, 0, 0, 0]] :=
    read_path replay good 5294 [261, 494, 242] (by decide)
  exact read_string (Pins.name494 replay good) opened rfl

theorem name5358 : ReadsName log (d 5358) (.str (.str (.str .anonymous "Nat") "div") "go") := by
  have opened : blocks log (d 5358) =
      [[33, 2, 103, 111, 0, 0, 0, 0], (d 5357)] :=
    read_path replay good 5358 [149, 5357] (by decide)
  exact read_string (Pins.name5357 replay good) opened rfl

theorem name3081 : ReadsName log (d 3081) (.str (.str .anonymous "List") "utf8Encode") := by
  have opened : blocks log (d 3081) =
      [[33, 10, 117, 116, 102, 56, 69, 110], (d 699), [99, 111, 100, 101, 0, 0, 0, 0]] :=
    read_path replay good 3081 [203, 699, 204] (by decide)
  exact read_string (Pins.name699 replay good) opened rfl

theorem name2597 : ReadsName log (d 2597) (.str (.str .anonymous "ByteArray") "IsValidUTF8") := by
  have opened : blocks log (d 2597) =
      [[33, 11, 73, 115, 86, 97, 108, 105], (d 681), [100, 85, 84, 70, 56, 0, 0, 0]] :=
    read_path replay good 2597 [172, 681, 173] (by decide)
  exact read_string (name681 replay good) opened rfl

theorem name677 : ReadsName log (d 677) (.str (.str .anonymous "String") "ofByteArray") := by
  have opened : blocks log (d 677) =
      [[33, 11, 111, 102, 66, 121, 116, 101], (d 671), [65, 114, 114, 97, 121, 0, 0, 0]] :=
    read_path replay good 677 [67, 671, 68] (by decide)
  exact read_string (Pins.name671 replay good) opened rfl

theorem name7045 : ReadsName log (d 7045) (.str (.str (.str .anonymous "String") "ofList") "_proof_1") := by
  have opened : blocks log (d 7045) =
      [[33, 8, 95, 112, 114, 111, 111, 102], (d 7032), [95, 49, 0, 0, 0, 0, 0, 0]] :=
    read_path replay good 7045 [248, 7032, 249] (by decide)
  exact read_string (Pins.name7032 replay good) opened rfl

theorem name7086 : ReadsName log (d 7086) (.str (.str .anonymous "Bool") "or") := by
  have opened : blocks log (d 7086) =
      [[33, 2, 111, 114, 0, 0, 0, 0], (d 620)] :=
    read_path replay good 7086 [322, 620] (by decide)
  exact read_string (Pins.name620 replay good) opened rfl

theorem name7069 : ReadsName log (d 7069) (.str .anonymous "instDecidableOr") := by
  have opened : blocks log (d 7069) =
      [[33, 15, 105, 110, 115, 116, 68, 101], (d 470), [99, 105, 100, 97, 98, 108, 101, 79], [114, 0, 0, 0, 0, 0, 0, 0]] :=
    read_path replay good 7069 [319, 470, 320, 321] (by decide)
  exact read_string (Pins.name470 replay good) opened rfl

theorem name7170 : ReadsName log (d 7170) (.str (.str .anonymous "Bool") "and") := by
  have opened : blocks log (d 7170) =
      [[33, 3, 97, 110, 100, 0, 0, 0], (d 620)] :=
    read_path replay good 7170 [326, 620] (by decide)
  exact read_string (Pins.name620 replay good) opened rfl

theorem name7156 : ReadsName log (d 7156) (.str .anonymous "instDecidableAnd") := by
  have opened : blocks log (d 7156) =
      [[33, 16, 105, 110, 115, 116, 68, 101], (d 470), [99, 105, 100, 97, 98, 108, 101, 65], [110, 100, 0, 0, 0, 0, 0, 0]] :=
    read_path replay good 7156 [323, 470, 324, 325] (by decide)
  exact read_string (Pins.name470 replay good) opened rfl

theorem name2610 : ReadsName log (d 2610) (.str (.str .anonymous "Char") "mk") := by
  have opened : blocks log (d 2610) =
      [[33, 2, 109, 107, 0, 0, 0, 0], (d 2607)] :=
    read_path replay good 2610 [71, 2607] (by decide)
  exact read_string (Pins.name2607 replay good) opened rfl

theorem name2617 : ReadsName log (d 2617) (.str (.str .anonymous "UInt32") "ofBitVec") := by
  have opened : blocks log (d 2617) =
      [[33, 8, 111, 102, 66, 105, 116, 86], (d 2613), [101, 99, 0, 0, 0, 0, 0, 0]] :=
    read_path replay good 2617 [91, 2613, 92] (by decide)
  exact read_string (name2613 replay good) opened rfl

theorem name909 : ReadsName log (d 909) (.str .anonymous "BitVec") := by
  have opened : blocks log (d 909) =
      [[33, 6, 66, 105, 116, 86, 101, 99], (d 470)] :=
    read_path replay good 909 [94, 470] (by decide)
  exact read_string (Pins.name470 replay good) opened rfl

theorem name7252 : ReadsName log (d 7252) (.str (.str .anonymous "BitVec") "ofNatLT") := by
  have opened : blocks log (d 7252) =
      [[33, 7, 111, 102, 78, 97, 116, 76], (d 909), [84, 0, 0, 0, 0, 0, 0, 0]] :=
    read_path replay good 7252 [329, 909, 330] (by decide)
  exact read_string (name909 replay good) opened rfl

theorem name7236 : ReadsName log (d 7236) (.str (.str .anonymous "Char") "ofNatAux") := by
  have opened : blocks log (d 7236) =
      [[33, 8, 111, 102, 78, 97, 116, 65], (d 2607), [117, 120, 0, 0, 0, 0, 0, 0]] :=
    read_path replay good 7236 [327, 2607, 328] (by decide)
  exact read_string (Pins.name2607 replay good) opened rfl

theorem name7351 : ReadsName log (d 7351) (.str (.str (.str .anonymous "Char") "ofNat") "_proof_1") := by
  have opened : blocks log (d 7351) =
      [[33, 8, 95, 112, 114, 111, 111, 102], (d 7057), [95, 49, 0, 0, 0, 0, 0, 0]] :=
    read_path replay good 7351 [248, 7057, 249] (by decide)
  exact read_string (Pins.name7057 replay good) opened rfl

theorem name7362 : ReadsName log (d 7362) (.str (.str (.str .anonymous "Char") "ofNat") "_proof_2") := by
  have opened : blocks log (d 7362) =
      [[33, 8, 95, 112, 114, 111, 111, 102], (d 7057), [95, 50, 0, 0, 0, 0, 0, 0]] :=
    read_path replay good 7362 [248, 7057, 343] (by decide)
  exact read_string (Pins.name7057 replay good) opened rfl

theorem name7703 : ReadsName log (d 7703) (.str .anonymous "instDecidableEqBool") := by
  have opened : blocks log (d 7703) =
      [[33, 19, 105, 110, 115, 116, 68, 101], (d 470), [99, 105, 100, 97, 98, 108, 101, 69], [113, 66, 111, 111, 108, 0, 0, 0]] :=
    read_path replay good 7703 [222, 470, 223, 356] (by decide)
  exact read_string (Pins.name470 replay good) opened rfl

theorem name7402 : ReadsName log (d 7402) (.str .anonymous "PSigma") := by
  have opened : blocks log (d 7402) =
      [[33, 6, 80, 83, 105, 103, 109, 97], (d 470)] :=
    read_path replay good 7402 [348, 470] (by decide)
  exact read_string (Pins.name470 replay good) opened rfl

theorem name7409 : ReadsName log (d 7409) (.str (.str .anonymous "PSigma") "mk") := by
  have opened : blocks log (d 7409) =
      [[33, 2, 109, 107, 0, 0, 0, 0], (d 7402)] :=
    read_path replay good 7409 [71, 7402] (by decide)
  exact read_string (name7402 replay good) opened rfl

theorem name7399 : ReadsName log (d 7399) (.str (.str (.str .anonymous "Nat") "gcd") "_unary") := by
  have opened : blocks log (d 7399) =
      [[33, 6, 95, 117, 110, 97, 114, 121], (d 7395)] :=
    read_path replay good 7399 [347, 7395] (by decide)
  exact read_string (Pins.name7395 replay good) opened rfl

theorem name8139 : ReadsName log (d 8139) (.str (.str .anonymous "Nat") "bitwise") := by
  have opened : blocks log (d 8139) =
      [[33, 7, 98, 105, 116, 119, 105, 115], (d 494), [101, 0, 0, 0, 0, 0, 0, 0]] :=
    read_path replay good 8139 [366, 494, 242] (by decide)
  exact read_string (Pins.name494 replay good) opened rfl

theorem name8342 : ReadsName log (d 8342) (.str .anonymous "bne") := by
  have opened : blocks log (d 8342) =
      [[33, 3, 98, 110, 101, 0, 0, 0], (d 470)] :=
    read_path replay good 8342 [372, 470] (by decide)
  exact read_string (Pins.name470 replay good) opened rfl

theorem name8434 : ReadsName log (d 8434) (.str .anonymous "instBEqOfDecidableEq") := by
  have opened : blocks log (d 8434) =
      [[33, 20, 105, 110, 115, 116, 66, 69], (d 470), [113, 79, 102, 68, 101, 99, 105, 100], [97, 98, 108, 101, 69, 113, 0, 0]] :=
    read_path replay good 8434 [374, 470, 375, 376] (by decide)
  exact read_string (Pins.name470 replay good) opened rfl

theorem name8482 : ReadsName log (d 8482) (.str (.str (.str .anonymous "Nat") "shiftLeft") "_f") := by
  have opened : blocks log (d 8482) =
      [[33, 2, 95, 102, 0, 0, 0, 0], (d 8479)] :=
    read_path replay good 8482 [150, 8479] (by decide)
  exact read_string (Pins.name8479 replay good) opened rfl

theorem name8692 : ReadsName log (d 8692) (.str (.str (.str .anonymous "Nat") "shiftRight") "_f") := by
  have opened : blocks log (d 8692) =
      [[33, 2, 95, 102, 0, 0, 0, 0], (d 8689)] :=
    read_path replay good 8692 [150, 8689] (by decide)
  exact read_string (Pins.name8689 replay good) opened rfl

theorem name8781 : ReadsName log (d 8781) (.str .anonymous "Lean") := by
  have opened : blocks log (d 8781) =
      [[33, 4, 76, 101, 97, 110, 0, 0], (d 470)] :=
    read_path replay good 8781 [402, 470] (by decide)
  exact read_string (Pins.name470 replay good) opened rfl

theorem name8782 : ReadsName log (d 8782) (.str (.str .anonymous "Lean") "Syntax") := by
  have opened : blocks log (d 8782) =
      [[33, 6, 83, 121, 110, 116, 97, 120], (d 8781)] :=
    read_path replay good 8782 [401, 8781] (by decide)
  exact read_string (name8781 replay good) opened rfl

theorem name8787 : ReadsName log (d 8787) (.str (.str (.str .anonymous "Lean") "Syntax") "missing") := by
  have opened : blocks log (d 8787) =
      [[33, 7, 109, 105, 115, 115, 105, 110], (d 8782), [103, 0, 0, 0, 0, 0, 0, 0]] :=
    read_path replay good 8787 [403, 8782, 404] (by decide)
  exact read_string (name8782 replay good) opened rfl

theorem name8791 : ReadsName log (d 8791) (.str (.str (.str .anonymous "Lean") "Syntax") "node") := by
  have opened : blocks log (d 8791) =
      [[33, 4, 110, 111, 100, 101, 0, 0], (d 8782)] :=
    read_path replay good 8791 [405, 8782] (by decide)
  exact read_string (name8782 replay good) opened rfl

end VLean.EndToEnd.ReservedNames
