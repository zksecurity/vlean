import Proof.J0.AddressHeader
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

theorem name929 : ReadsName log (d 929) (.str .anonymous "LT") := by
  have opened : blocks log (d 929) =
      [[33, 2, 76, 84, 0, 0, 0, 0], (d 471)] :=
    read_path replay good 929 [99, 471] (by decide)
  exact read_string (Pins.name471 replay good) opened rfl

theorem name930 : ReadsName log (d 930) (.str (.str .anonymous "LT") "lt") := by
  have opened : blocks log (d 930) =
      [[33, 2, 108, 116, 0, 0, 0, 0], (d 929)] :=
    read_path replay good 930 [98, 929] (by decide)
  exact read_string (name929 replay good) opened rfl

theorem name1006 : ReadsName log (d 1006) (.str .anonymous "instLTNat") := by
  have opened : blocks log (d 1006) =
      [[33, 9, 105, 110, 115, 116, 76, 84], (d 471), [78, 97, 116, 0, 0, 0, 0, 0]] :=
    read_path replay good 1006 [102, 471, 103] (by decide)
  exact read_string (Pins.name471 replay good) opened rfl

theorem name1735 : ReadsName log (d 1735) (.str (.str .anonymous "Nat") "brecOn") := by
  have opened : blocks log (d 1735) =
      [[33, 6, 98, 114, 101, 99, 79, 110], (d 495)] :=
    read_path replay good 1735 [139, 495] (by decide)
  exact read_string (Pins.name495 replay good) opened rfl

theorem name2034 : ReadsName log (d 2034) (.str .anonymous "OfNat") := by
  have opened : blocks log (d 2034) =
      [[33, 5, 79, 102, 78, 97, 116, 0], (d 471)] :=
    read_path replay good 2034 [155, 471] (by decide)
  exact read_string (Pins.name471 replay good) opened rfl

theorem name2035 : ReadsName log (d 2035) (.str (.str .anonymous "OfNat") "ofNat") := by
  have opened : blocks log (d 2035) =
      [[33, 5, 111, 102, 78, 97, 116, 0], (d 2034)] :=
    read_path replay good 2035 [154, 2034] (by decide)
  exact read_string (name2034 replay good) opened rfl

theorem name2134 : ReadsName log (d 2134) (.str .anonymous "instOfNatNat") := by
  have opened : blocks log (d 2134) =
      [[33, 12, 105, 110, 115, 116, 79, 102], (d 471), [78, 97, 116, 78, 97, 116, 0, 0]] :=
    read_path replay good 2134 [161, 471, 162] (by decide)
  exact read_string (Pins.name471 replay good) opened rfl

theorem name2343 : ReadsName log (d 2343) (.str (.str (.str .anonymous "Nat") "add") "_f") := by
  have opened : blocks log (d 2343) =
      [[33, 2, 95, 102, 0, 0, 0, 0], (d 2340)] :=
    read_path replay good 2343 [150, 2340] (by decide)
  exact read_string (Pins.name2340 replay good) opened rfl

theorem name2259 : ReadsName log (d 2259) (.str (.str (.str .anonymous "Nat") "mul") "_f") := by
  have opened : blocks log (d 2259) =
      [[33, 2, 95, 102, 0, 0, 0, 0], (d 2251)] :=
    read_path replay good 2259 [150, 2251] (by decide)
  exact read_string (Pins.name2251 replay good) opened rfl

theorem name2006 : ReadsName log (d 2006) (.str (.str (.str .anonymous "Nat") "pow") "_f") := by
  have opened : blocks log (d 2006) =
      [[33, 2, 95, 102, 0, 0, 0, 0], (d 1729)] :=
    read_path replay good 2006 [150, 1729] (by decide)
  exact read_string (Pins.name1729 replay good) opened rfl

theorem name682 : ReadsName log (d 682) (.str .anonymous "ByteArray") := by
  have opened : blocks log (d 682) =
      [[33, 9, 66, 121, 116, 101, 65, 114], (d 471), [114, 97, 121, 0, 0, 0, 0, 0]] :=
    read_path replay good 682 [69, 471, 70] (by decide)
  exact read_string (Pins.name471 replay good) opened rfl

theorem name2614 : ReadsName log (d 2614) (.str .anonymous "UInt32") := by
  have opened : blocks log (d 2614) =
      [[33, 6, 85, 73, 110, 116, 51, 50], (d 471)] :=
    read_path replay good 2614 [177, 471] (by decide)
  exact read_string (Pins.name471 replay good) opened rfl

theorem name2781 : ReadsName log (d 2781) (.str .anonymous "And") := by
  have opened : blocks log (d 2781) =
      [[33, 3, 65, 110, 100, 0, 0, 0], (d 471)] :=
    read_path replay good 2781 [189, 471] (by decide)
  exact read_string (Pins.name471 replay good) opened rfl

theorem name2669 : ReadsName log (d 2669) (.str (.str .anonymous "Nat") "isValidChar") := by
  have opened : blocks log (d 2669) =
      [[33, 11, 105, 115, 86, 97, 108, 105], (d 495), [100, 67, 104, 97, 114, 0, 0, 0]] :=
    read_path replay good 2669 [179, 495, 180] (by decide)
  exact read_string (Pins.name495 replay good) opened rfl

theorem name2663 : ReadsName log (d 2663) (.str (.str .anonymous "UInt32") "isValidChar") := by
  have opened : blocks log (d 2663) =
      [[33, 11, 105, 115, 86, 97, 108, 105], (d 2614), [100, 67, 104, 97, 114, 0, 0, 0]] :=
    read_path replay good 2663 [179, 2614, 180] (by decide)
  exact read_string (name2614 replay good) opened rfl

theorem name4490 : ReadsName log (d 4490) (.str .anonymous "Not") := by
  have opened : blocks log (d 4490) =
      [[33, 3, 78, 111, 116, 0, 0, 0], (d 471)] :=
    read_path replay good 4490 [233, 471] (by decide)
  exact read_string (Pins.name471 replay good) opened rfl

theorem name4594 : ReadsName log (d 4594) (.str .anonymous "dite") := by
  have opened : blocks log (d 4594) =
      [[33, 4, 100, 105, 116, 101, 0, 0], (d 471)] :=
    read_path replay good 4594 [238, 471] (by decide)
  exact read_string (Pins.name471 replay good) opened rfl

theorem name4377 : ReadsName log (d 4377) (.str .anonymous "ite") := by
  have opened : blocks log (d 4377) =
      [[33, 3, 105, 116, 101, 0, 0, 0], (d 471)] :=
    read_path replay good 4377 [228, 471] (by decide)
  exact read_string (Pins.name471 replay good) opened rfl

theorem name4694 : ReadsName log (d 4694) (.str .anonymous "LE") := by
  have opened : blocks log (d 4694) =
      [[33, 2, 76, 69, 0, 0, 0, 0], (d 471)] :=
    read_path replay good 4694 [244, 471] (by decide)
  exact read_string (Pins.name471 replay good) opened rfl

theorem name4695 : ReadsName log (d 4695) (.str (.str .anonymous "LE") "le") := by
  have opened : blocks log (d 4695) =
      [[33, 2, 108, 101, 0, 0, 0, 0], (d 4694)] :=
    read_path replay good 4695 [104, 4694] (by decide)
  exact read_string (name4694 replay good) opened rfl

theorem name4741 : ReadsName log (d 4741) (.str .anonymous "instLENat") := by
  have opened : blocks log (d 4741) =
      [[33, 9, 105, 110, 115, 116, 76, 69], (d 471), [78, 97, 116, 0, 0, 0, 0, 0]] :=
    read_path replay good 4741 [245, 471, 103] (by decide)
  exact read_string (Pins.name471 replay good) opened rfl

theorem name4796 : ReadsName log (d 4796) (.str (.str (.str .anonymous "Nat") "ble") "_f") := by
  have opened : blocks log (d 4796) =
      [[33, 2, 95, 102, 0, 0, 0, 0], (d 4786)] :=
    read_path replay good 4796 [150, 4786] (by decide)
  exact read_string (Pins.name4786 replay good) opened rfl

theorem name4770 : ReadsName log (d 4770) (.str (.str .anonymous "Nat") "decLe") := by
  have opened : blocks log (d 4770) =
      [[33, 5, 100, 101, 99, 76, 101, 0], (d 495)] :=
    read_path replay good 4770 [247, 495] (by decide)
  exact read_string (Pins.name495 replay good) opened rfl

theorem name3007 : ReadsName log (d 3007) (.str (.str .anonymous "Eq") "refl") := by
  have opened : blocks log (d 3007) =
      [[33, 4, 114, 101, 102, 108, 0, 0], (d 3003)] :=
    read_path replay good 3007 [105, 3003] (by decide)
  exact read_string (Pins.name3003 replay good) opened rfl

theorem name5180 : ReadsName log (d 5180) (.str (.str (.str .anonymous "Nat") "mod") "match_1") := by
  have opened : blocks log (d 5180) =
      [[33, 7, 109, 97, 116, 99, 104, 95], (d 5176), [49, 0, 0, 0, 0, 0, 0, 0]] :=
    read_path replay good 5180 [151, 5176, 152] (by decide)
  exact read_string (Pins.name5176 replay good) opened rfl

theorem name5305 : ReadsName log (d 5305) (.str (.str .anonymous "Nat") "decLt") := by
  have opened : blocks log (d 5305) =
      [[33, 5, 100, 101, 99, 76, 116, 0], (d 495)] :=
    read_path replay good 5305 [263, 495] (by decide)
  exact read_string (Pins.name495 replay good) opened rfl

theorem name5719 : ReadsName log (d 5719) (.str (.str (.str .anonymous "Nat") "beq") "_f") := by
  have opened : blocks log (d 5719) =
      [[33, 2, 95, 102, 0, 0, 0, 0], (d 5716)] :=
    read_path replay good 5719 [150, 5716] (by decide)
  exact read_string (Pins.name5716 replay good) opened rfl

theorem name6130 : ReadsName log (d 6130) (.str (.str (.str .anonymous "Nat") "sub") "_f") := by
  have opened : blocks log (d 6130) =
      [[33, 2, 95, 102, 0, 0, 0, 0], (d 6127)] :=
    read_path replay good 6130 [150, 6127] (by decide)
  exact read_string (Pins.name6127 replay good) opened rfl

theorem name6447 : ReadsName log (d 6447) (.str (.str .anonymous "Nat") "lt_succ_self") := by
  have opened : blocks log (d 6447) =
      [[33, 12, 108, 116, 95, 115, 117, 99], (d 495), [99, 95, 115, 101, 108, 102, 0, 0]] :=
    read_path replay good 6447 [298, 495, 299] (by decide)
  exact read_string (Pins.name495 replay good) opened rfl

theorem name5295 : ReadsName log (d 5295) (.str (.str .anonymous "Nat") "modCore") := by
  have opened : blocks log (d 5295) =
      [[33, 7, 109, 111, 100, 67, 111, 114], (d 495), [101, 0, 0, 0, 0, 0, 0, 0]] :=
    read_path replay good 5295 [262, 495, 243] (by decide)
  exact read_string (Pins.name495 replay good) opened rfl

theorem name5359 : ReadsName log (d 5359) (.str (.str (.str .anonymous "Nat") "div") "go") := by
  have opened : blocks log (d 5359) =
      [[33, 2, 103, 111, 0, 0, 0, 0], (d 5358)] :=
    read_path replay good 5359 [149, 5358] (by decide)
  exact read_string (Pins.name5358 replay good) opened rfl

theorem name3082 : ReadsName log (d 3082) (.str (.str .anonymous "List") "utf8Encode") := by
  have opened : blocks log (d 3082) =
      [[33, 10, 117, 116, 102, 56, 69, 110], (d 700), [99, 111, 100, 101, 0, 0, 0, 0]] :=
    read_path replay good 3082 [204, 700, 205] (by decide)
  exact read_string (Pins.name700 replay good) opened rfl

theorem name2598 : ReadsName log (d 2598) (.str (.str .anonymous "ByteArray") "IsValidUTF8") := by
  have opened : blocks log (d 2598) =
      [[33, 11, 73, 115, 86, 97, 108, 105], (d 682), [100, 85, 84, 70, 56, 0, 0, 0]] :=
    read_path replay good 2598 [173, 682, 174] (by decide)
  exact read_string (name682 replay good) opened rfl

theorem name678 : ReadsName log (d 678) (.str (.str .anonymous "String") "ofByteArray") := by
  have opened : blocks log (d 678) =
      [[33, 11, 111, 102, 66, 121, 116, 101], (d 672), [65, 114, 114, 97, 121, 0, 0, 0]] :=
    read_path replay good 678 [67, 672, 68] (by decide)
  exact read_string (Pins.name672 replay good) opened rfl

theorem name7046 : ReadsName log (d 7046) (.str (.str (.str .anonymous "String") "ofList") "_proof_1") := by
  have opened : blocks log (d 7046) =
      [[33, 8, 95, 112, 114, 111, 111, 102], (d 7033), [95, 49, 0, 0, 0, 0, 0, 0]] :=
    read_path replay good 7046 [249, 7033, 250] (by decide)
  exact read_string (Pins.name7033 replay good) opened rfl

theorem name7087 : ReadsName log (d 7087) (.str (.str .anonymous "Bool") "or") := by
  have opened : blocks log (d 7087) =
      [[33, 2, 111, 114, 0, 0, 0, 0], (d 621)] :=
    read_path replay good 7087 [323, 621] (by decide)
  exact read_string (Pins.name621 replay good) opened rfl

theorem name7070 : ReadsName log (d 7070) (.str .anonymous "instDecidableOr") := by
  have opened : blocks log (d 7070) =
      [[33, 15, 105, 110, 115, 116, 68, 101], (d 471), [99, 105, 100, 97, 98, 108, 101, 79], [114, 0, 0, 0, 0, 0, 0, 0]] :=
    read_path replay good 7070 [320, 471, 321, 322] (by decide)
  exact read_string (Pins.name471 replay good) opened rfl

theorem name7171 : ReadsName log (d 7171) (.str (.str .anonymous "Bool") "and") := by
  have opened : blocks log (d 7171) =
      [[33, 3, 97, 110, 100, 0, 0, 0], (d 621)] :=
    read_path replay good 7171 [327, 621] (by decide)
  exact read_string (Pins.name621 replay good) opened rfl

theorem name7157 : ReadsName log (d 7157) (.str .anonymous "instDecidableAnd") := by
  have opened : blocks log (d 7157) =
      [[33, 16, 105, 110, 115, 116, 68, 101], (d 471), [99, 105, 100, 97, 98, 108, 101, 65], [110, 100, 0, 0, 0, 0, 0, 0]] :=
    read_path replay good 7157 [324, 471, 325, 326] (by decide)
  exact read_string (Pins.name471 replay good) opened rfl

theorem name2611 : ReadsName log (d 2611) (.str (.str .anonymous "Char") "mk") := by
  have opened : blocks log (d 2611) =
      [[33, 2, 109, 107, 0, 0, 0, 0], (d 2608)] :=
    read_path replay good 2611 [71, 2608] (by decide)
  exact read_string (Pins.name2608 replay good) opened rfl

theorem name2618 : ReadsName log (d 2618) (.str (.str .anonymous "UInt32") "ofBitVec") := by
  have opened : blocks log (d 2618) =
      [[33, 8, 111, 102, 66, 105, 116, 86], (d 2614), [101, 99, 0, 0, 0, 0, 0, 0]] :=
    read_path replay good 2618 [91, 2614, 92] (by decide)
  exact read_string (name2614 replay good) opened rfl

theorem name910 : ReadsName log (d 910) (.str .anonymous "BitVec") := by
  have opened : blocks log (d 910) =
      [[33, 6, 66, 105, 116, 86, 101, 99], (d 471)] :=
    read_path replay good 910 [94, 471] (by decide)
  exact read_string (Pins.name471 replay good) opened rfl

theorem name7253 : ReadsName log (d 7253) (.str (.str .anonymous "BitVec") "ofNatLT") := by
  have opened : blocks log (d 7253) =
      [[33, 7, 111, 102, 78, 97, 116, 76], (d 910), [84, 0, 0, 0, 0, 0, 0, 0]] :=
    read_path replay good 7253 [330, 910, 331] (by decide)
  exact read_string (name910 replay good) opened rfl

theorem name7237 : ReadsName log (d 7237) (.str (.str .anonymous "Char") "ofNatAux") := by
  have opened : blocks log (d 7237) =
      [[33, 8, 111, 102, 78, 97, 116, 65], (d 2608), [117, 120, 0, 0, 0, 0, 0, 0]] :=
    read_path replay good 7237 [328, 2608, 329] (by decide)
  exact read_string (Pins.name2608 replay good) opened rfl

theorem name7352 : ReadsName log (d 7352) (.str (.str (.str .anonymous "Char") "ofNat") "_proof_1") := by
  have opened : blocks log (d 7352) =
      [[33, 8, 95, 112, 114, 111, 111, 102], (d 7058), [95, 49, 0, 0, 0, 0, 0, 0]] :=
    read_path replay good 7352 [249, 7058, 250] (by decide)
  exact read_string (Pins.name7058 replay good) opened rfl

theorem name7363 : ReadsName log (d 7363) (.str (.str (.str .anonymous "Char") "ofNat") "_proof_2") := by
  have opened : blocks log (d 7363) =
      [[33, 8, 95, 112, 114, 111, 111, 102], (d 7058), [95, 50, 0, 0, 0, 0, 0, 0]] :=
    read_path replay good 7363 [249, 7058, 344] (by decide)
  exact read_string (Pins.name7058 replay good) opened rfl

theorem name7704 : ReadsName log (d 7704) (.str .anonymous "instDecidableEqBool") := by
  have opened : blocks log (d 7704) =
      [[33, 19, 105, 110, 115, 116, 68, 101], (d 471), [99, 105, 100, 97, 98, 108, 101, 69], [113, 66, 111, 111, 108, 0, 0, 0]] :=
    read_path replay good 7704 [223, 471, 224, 357] (by decide)
  exact read_string (Pins.name471 replay good) opened rfl

theorem name7403 : ReadsName log (d 7403) (.str .anonymous "PSigma") := by
  have opened : blocks log (d 7403) =
      [[33, 6, 80, 83, 105, 103, 109, 97], (d 471)] :=
    read_path replay good 7403 [349, 471] (by decide)
  exact read_string (Pins.name471 replay good) opened rfl

theorem name7410 : ReadsName log (d 7410) (.str (.str .anonymous "PSigma") "mk") := by
  have opened : blocks log (d 7410) =
      [[33, 2, 109, 107, 0, 0, 0, 0], (d 7403)] :=
    read_path replay good 7410 [71, 7403] (by decide)
  exact read_string (name7403 replay good) opened rfl

theorem name7400 : ReadsName log (d 7400) (.str (.str (.str .anonymous "Nat") "gcd") "_unary") := by
  have opened : blocks log (d 7400) =
      [[33, 6, 95, 117, 110, 97, 114, 121], (d 7396)] :=
    read_path replay good 7400 [348, 7396] (by decide)
  exact read_string (Pins.name7396 replay good) opened rfl

theorem name8140 : ReadsName log (d 8140) (.str (.str .anonymous "Nat") "bitwise") := by
  have opened : blocks log (d 8140) =
      [[33, 7, 98, 105, 116, 119, 105, 115], (d 495), [101, 0, 0, 0, 0, 0, 0, 0]] :=
    read_path replay good 8140 [367, 495, 243] (by decide)
  exact read_string (Pins.name495 replay good) opened rfl

theorem name8343 : ReadsName log (d 8343) (.str .anonymous "bne") := by
  have opened : blocks log (d 8343) =
      [[33, 3, 98, 110, 101, 0, 0, 0], (d 471)] :=
    read_path replay good 8343 [373, 471] (by decide)
  exact read_string (Pins.name471 replay good) opened rfl

theorem name8435 : ReadsName log (d 8435) (.str .anonymous "instBEqOfDecidableEq") := by
  have opened : blocks log (d 8435) =
      [[33, 20, 105, 110, 115, 116, 66, 69], (d 471), [113, 79, 102, 68, 101, 99, 105, 100], [97, 98, 108, 101, 69, 113, 0, 0]] :=
    read_path replay good 8435 [375, 471, 376, 377] (by decide)
  exact read_string (Pins.name471 replay good) opened rfl

theorem name8483 : ReadsName log (d 8483) (.str (.str (.str .anonymous "Nat") "shiftLeft") "_f") := by
  have opened : blocks log (d 8483) =
      [[33, 2, 95, 102, 0, 0, 0, 0], (d 8480)] :=
    read_path replay good 8483 [150, 8480] (by decide)
  exact read_string (Pins.name8480 replay good) opened rfl

theorem name8693 : ReadsName log (d 8693) (.str (.str (.str .anonymous "Nat") "shiftRight") "_f") := by
  have opened : blocks log (d 8693) =
      [[33, 2, 95, 102, 0, 0, 0, 0], (d 8690)] :=
    read_path replay good 8693 [150, 8690] (by decide)
  exact read_string (Pins.name8690 replay good) opened rfl

theorem name8782 : ReadsName log (d 8782) (.str .anonymous "Lean") := by
  have opened : blocks log (d 8782) =
      [[33, 4, 76, 101, 97, 110, 0, 0], (d 471)] :=
    read_path replay good 8782 [403, 471] (by decide)
  exact read_string (Pins.name471 replay good) opened rfl

theorem name8783 : ReadsName log (d 8783) (.str (.str .anonymous "Lean") "Syntax") := by
  have opened : blocks log (d 8783) =
      [[33, 6, 83, 121, 110, 116, 97, 120], (d 8782)] :=
    read_path replay good 8783 [402, 8782] (by decide)
  exact read_string (name8782 replay good) opened rfl

theorem name8788 : ReadsName log (d 8788) (.str (.str (.str .anonymous "Lean") "Syntax") "missing") := by
  have opened : blocks log (d 8788) =
      [[33, 7, 109, 105, 115, 115, 105, 110], (d 8783), [103, 0, 0, 0, 0, 0, 0, 0]] :=
    read_path replay good 8788 [404, 8783, 405] (by decide)
  exact read_string (name8783 replay good) opened rfl

theorem name8792 : ReadsName log (d 8792) (.str (.str (.str .anonymous "Lean") "Syntax") "node") := by
  have opened : blocks log (d 8792) =
      [[33, 4, 110, 111, 100, 101, 0, 0], (d 8783)] :=
    read_path replay good 8792 [406, 8783] (by decide)
  exact read_string (name8783 replay good) opened rfl

end VLean.EndToEnd.ReservedNames
