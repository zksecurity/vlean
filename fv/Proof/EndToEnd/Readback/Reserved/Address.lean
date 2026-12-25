import Proof.EndToEnd.Readback.Reserved.Address.Member
import Proof.EndToEnd.Readback.Reserved.Names
import Spec.TermAdmission.ReservedAutoParam

/-! Every listed setup address reads as its listed name and is not a
recursor. The `missing` constructor of `Lean.Syntax` has no setup node, so
it is read from an opening of its member address. -/
set_option autoImplicit false
set_option maxRecDepth 3000
namespace VLean.EndToEnd.ReservedNames
open Swirl K J0 Encoder
open K.Expressions (blocks)
open private flat from Proof.EndToEnd.Readback.Pins.Trace
open private path_logged from Proof.EndToEnd.Readback.Pins.Paths
open private
  path613 path615 path617 path668 path669 path7030 path7056 path2996
  path7383 path3203 path3237 path3071 path7393 path2398 path4913 path5831
  path6172 path2422 path6797 path6482 path8132 path2445 path8330 path8336
  path8476 path8686 path8715 path8721 path8724 path8728 path8732 path8763
  path8773 path9649 path1265 path9655
  from Proof.EndToEnd.Readback.Pins.Address
variable {arena : Nat → Vector F 8} {params : Array F} {log : J0.Log}
  (replay : ExportCore.SetupReplay arena params log) (good : ¬J0.Bad log)
local notation "d" n => Vector.toList (arena n)

private theorem pinned {x : J0.Digest} {name : ConLeche.Name} {a b : F} {xs : J0.Digest}
    {ys : List J0.Digest} (named : addressName log x = name)
    (opened : blocks log x = (a :: b :: xs) :: ys) (ne : [a, b] ≠ [54, 2]) : Reads log x name :=
  ⟨named, by rw [opened]; exact ne⟩

private theorem cons {n : Nat} {name : ConLeche.Name} {rows : List (Nat × ConLeche.Name)}
    (first : Reads log (d n) name) (rest : ∀ m l, (m, l) ∈ rows → Reads log (d m) l) :
    ∀ m l, (m, l) ∈ (n, name) :: rows → Reads log (d m) l := by
  intro m l h
  rcases List.mem_cons.mp h with h | h
  · cases h; exact first
  · exact rest m l h

include replay good

private theorem address996 : Reads log (d 996) (.str (.str .anonymous "LT") "lt") := by
  have opened : blocks log (d 996) =
      [[49, 1, 0, 0, 0, 0, 0, 0], (d 929), (d 987), (d 995)] :=
    read_path replay good 996 [97, 929, 987, 995] (by decide)
  exact point opened (by decide) (name929 replay good)

private theorem address1181 : Reads log (d 1181) (.str .anonymous "instLTNat") := by
  have opened : blocks log (d 1181) =
      [[49, 0, 0, 0, 0, 0, 0, 0], (d 1005), (d 1009), (d 1180)] :=
    read_path replay good 1181 [101, 1005, 1009, 1180] (by decide)
  exact point opened (by decide) (name1005 replay good)

private theorem address1994 : Reads log (d 1994) (.str (.str .anonymous "Nat") "brecOn") := by
  have opened : blocks log (d 1994) =
      [[49, 1, 0, 0, 0, 0, 0, 0], (d 1734), (d 1907), (d 1993)] :=
    read_path replay good 1994 [97, 1734, 1907, 1993] (by decide)
  exact point opened (by decide) (name1734 replay good)

private theorem address2122 : Reads log (d 2122) (.str (.str .anonymous "OfNat") "ofNat") := by
  have opened : blocks log (d 2122) =
      [[49, 1, 0, 0, 0, 0, 0, 0], (d 2034), (d 2114), (d 2121)] :=
    read_path replay good 2122 [97, 2034, 2114, 2121] (by decide)
  exact point opened (by decide) (name2034 replay good)

private theorem address2152 : Reads log (d 2152) (.str .anonymous "instOfNatNat") := by
  have opened : blocks log (d 2152) =
      [[49, 0, 0, 0, 0, 0, 0, 0], (d 2133), (d 2140), (d 2151)] :=
    read_path replay good 2152 [101, 2133, 2140, 2151] (by decide)
  exact point opened (by decide) (name2133 replay good)

private theorem address2390 : Reads log (d 2390) (.str (.str (.str .anonymous "Nat") "add") "_f") := by
  have opened : blocks log (d 2390) =
      [[49, 0, 0, 0, 0, 0, 0, 0], (d 2342), (d 2265), (d 2389)] :=
    read_path replay good 2390 [101, 2342, 2265, 2389] (by decide)
  exact point opened (by decide) (name2342 replay good)

private theorem address2414 : Reads log (d 2414) (.str (.str (.str .anonymous "Nat") "mul") "_f") := by
  have opened : blocks log (d 2414) =
      [[49, 0, 0, 0, 0, 0, 0, 0], (d 2258), (d 2265), (d 2413)] :=
    read_path replay good 2414 [101, 2258, 2265, 2413] (by decide)
  exact point opened (by decide) (name2258 replay good)

private theorem address2437 : Reads log (d 2437) (.str (.str (.str .anonymous "Nat") "pow") "_f") := by
  have opened : blocks log (d 2437) =
      [[49, 0, 0, 0, 0, 0, 0, 0], (d 2005), (d 2015), (d 2436)] :=
    read_path replay good 2437 [101, 2005, 2015, 2436] (by decide)
  exact point opened (by decide) (name2005 replay good)

private theorem address2867 : Reads log (d 2867) (.str (.str .anonymous "Nat") "isValidChar") := by
  have opened : blocks log (d 2867) =
      [[49, 0, 0, 0, 0, 0, 0, 0], (d 2668), (d 1019), (d 2866)] :=
    read_path replay good 2867 [101, 2668, 1019, 2866] (by decide)
  exact point opened (by decide) (name2668 replay good)

private theorem address2952 : Reads log (d 2952) (.str (.str .anonymous "UInt32") "isValidChar") := by
  have opened : blocks log (d 2952) =
      [[49, 0, 0, 0, 0, 0, 0, 0], (d 2662), (d 2664), (d 2951)] :=
    read_path replay good 2952 [101, 2662, 2664, 2951] (by decide)
  exact point opened (by decide) (name2662 replay good)

private theorem address4518 : Reads log (d 4518) (.str .anonymous "Not") := by
  have opened : blocks log (d 4518) =
      [[49, 0, 0, 0, 0, 0, 0, 0], (d 4489), (d 2676), (d 4517)] :=
    read_path replay good 4518 [101, 4489, 2676, 4517] (by decide)
  exact point opened (by decide) (name4489 replay good)

private theorem address4664 : Reads log (d 4664) (.str .anonymous "dite") := by
  have opened : blocks log (d 4664) =
      [[49, 1, 0, 0, 0, 0, 0, 0], (d 4593), (d 4604), (d 4663)] :=
    read_path replay good 4664 [97, 4593, 4604, 4663] (by decide)
  exact point opened (by decide) (name4593 replay good)

private theorem address4686 : Reads log (d 4686) (.str .anonymous "ite") := by
  have opened : blocks log (d 4686) =
      [[49, 1, 0, 0, 0, 0, 0, 0], (d 4376), (d 4589), (d 4685)] :=
    read_path replay good 4686 [97, 4376, 4589, 4685] (by decide)
  exact point opened (by decide) (name4376 replay good)

private theorem address4732 : Reads log (d 4732) (.str (.str .anonymous "LE") "le") := by
  have opened : blocks log (d 4732) =
      [[49, 1, 0, 0, 0, 0, 0, 0], (d 4694), (d 4725), (d 4731)] :=
    read_path replay good 4732 [97, 4694, 4725, 4731] (by decide)
  exact point opened (by decide) (name4694 replay good)

private theorem address4753 : Reads log (d 4753) (.str .anonymous "instLENat") := by
  have opened : blocks log (d 4753) =
      [[49, 0, 0, 0, 0, 0, 0, 0], (d 4740), (d 4744), (d 4752)] :=
    read_path replay good 4753 [101, 4740, 4744, 4752] (by decide)
  exact point opened (by decide) (name4740 replay good)

private theorem address4905 : Reads log (d 4905) (.str (.str (.str .anonymous "Nat") "ble") "_f") := by
  have opened : blocks log (d 4905) =
      [[49, 0, 0, 0, 0, 0, 0, 0], (d 4795), (d 4802), (d 4904)] :=
    read_path replay good 4905 [101, 4795, 4802, 4904] (by decide)
  exact point opened (by decide) (name4795 replay good)

private theorem address4941 : Reads log (d 4941) (.str (.str .anonymous "Nat") "decLe") := by
  have opened : blocks log (d 4941) =
      [[49, 0, 0, 0, 0, 0, 0, 0], (d 4769), (d 4776), (d 4940)] :=
    read_path replay good 4941 [101, 4769, 4776, 4940] (by decide)
  exact point opened (by decide) (name4769 replay good)

private theorem address5269 : Reads log (d 5269) (.str (.str (.str .anonymous "Nat") "mod") "match_1") := by
  have opened : blocks log (d 5269) =
      [[49, 1, 0, 0, 0, 0, 0, 0], (d 5179), (d 5237), (d 5268)] :=
    read_path replay good 5269 [97, 5179, 5237, 5268] (by decide)
  exact point opened (by decide) (name5179 replay good)

private theorem address5318 : Reads log (d 5318) (.str (.str .anonymous "Nat") "decLt") := by
  have opened : blocks log (d 5318) =
      [[49, 0, 0, 0, 0, 0, 0, 0], (d 5304), (d 5311), (d 5317)] :=
    read_path replay good 5318 [101, 5304, 5311, 5317] (by decide)
  exact point opened (by decide) (name5304 replay good)

private theorem address5823 : Reads log (d 5823) (.str (.str (.str .anonymous "Nat") "beq") "_f") := by
  have opened : blocks log (d 5823) =
      [[49, 0, 0, 0, 0, 0, 0, 0], (d 5718), (d 4802), (d 5822)] :=
    read_path replay good 5823 [101, 5718, 4802, 5822] (by decide)
  exact point opened (by decide) (name5718 replay good)

private theorem address6164 : Reads log (d 6164) (.str (.str (.str .anonymous "Nat") "sub") "_f") := by
  have opened : blocks log (d 6164) =
      [[49, 0, 0, 0, 0, 0, 0, 0], (d 6129), (d 2265), (d 6163)] :=
    read_path replay good 6164 [101, 6129, 2265, 6163] (by decide)
  exact point opened (by decide) (name6129 replay good)

private theorem address6450 : Reads log (d 6450) (.str (.str .anonymous "Nat") "lt_succ_self") := by
  have opened : blocks log (d 6450) =
      [[50, 0, 0, 0, 0, 0, 0, 0], (d 6446), (d 6449)] :=
    read_path replay good 6450 [239, 6446, 6449] (by decide)
  exact point opened (by decide) (name6446 replay good)

private theorem address6465 : Reads log (d 6465) (.str (.str .anonymous "Nat") "modCore") := by
  have opened : blocks log (d 6465) =
      [[49, 0, 0, 0, 0, 0, 0, 0], (d 5294), (d 1731), (d 6464)] :=
    read_path replay good 6465 [101, 5294, 1731, 6464] (by decide)
  exact point opened (by decide) (name5294 replay good)

private theorem address6777 : Reads log (d 6777) (.str (.str (.str .anonymous "Nat") "div") "go") := by
  have opened : blocks log (d 6777) =
      [[49, 0, 0, 0, 0, 0, 0, 0], (d 5358), (d 5333), (d 6776)] :=
    read_path replay good 6777 [101, 5358, 5333, 6776] (by decide)
  exact point opened (by decide) (name5358 replay good)

private theorem address6934 : Reads log (d 6934) (.str (.str .anonymous "List") "utf8Encode") := by
  have opened : blocks log (d 6934) =
      [[49, 0, 0, 0, 0, 0, 0, 0], (d 3081), (d 3083), (d 6933)] :=
    read_path replay good 6934 [101, 3081, 3083, 6933] (by decide)
  exact point opened (by decide) (name3081 replay good)

private theorem address7049 : Reads log (d 7049) (.str (.str (.str .anonymous "String") "ofList") "_proof_1") := by
  have opened : blocks log (d 7049) =
      [[50, 0, 0, 0, 0, 0, 0, 0], (d 7045), (d 7048)] :=
    read_path replay good 7049 [239, 7045, 7048] (by decide)
  exact point opened (by decide) (name7045 replay good)

private theorem address7101 : Reads log (d 7101) (.str (.str .anonymous "Bool") "or") := by
  have opened : blocks log (d 7101) =
      [[49, 0, 0, 0, 0, 0, 0, 0], (d 7086), (d 7089), (d 7100)] :=
    read_path replay good 7101 [101, 7086, 7089, 7100] (by decide)
  exact point opened (by decide) (name7086 replay good)

private theorem address7140 : Reads log (d 7140) (.str .anonymous "instDecidableOr") := by
  have opened : blocks log (d 7140) =
      [[49, 0, 0, 0, 0, 0, 0, 0], (d 7069), (d 7080), (d 7139)] :=
    read_path replay good 7140 [101, 7069, 7080, 7139] (by decide)
  exact point opened (by decide) (name7069 replay good)

private theorem address7180 : Reads log (d 7180) (.str (.str .anonymous "Bool") "and") := by
  have opened : blocks log (d 7180) =
      [[49, 0, 0, 0, 0, 0, 0, 0], (d 7170), (d 7089), (d 7179)] :=
    read_path replay good 7180 [101, 7170, 7089, 7179] (by decide)
  exact point opened (by decide) (name7170 replay good)

private theorem address7215 : Reads log (d 7215) (.str .anonymous "instDecidableAnd") := by
  have opened : blocks log (d 7215) =
      [[49, 0, 0, 0, 0, 0, 0, 0], (d 7156), (d 7165), (d 7214)] :=
    read_path replay good 7215 [101, 7156, 7165, 7214] (by decide)
  exact point opened (by decide) (name7156 replay good)

private theorem address7273 : Reads log (d 7273) (.str (.str .anonymous "BitVec") "ofNatLT") := by
  have opened : blocks log (d 7273) =
      [[49, 0, 0, 0, 0, 0, 0, 0], (d 7252), (d 7259), (d 7272)] :=
    read_path replay good 7273 [101, 7252, 7259, 7272] (by decide)
  exact point opened (by decide) (name7252 replay good)

private theorem address7336 : Reads log (d 7336) (.str (.str .anonymous "Char") "ofNatAux") := by
  have opened : blocks log (d 7336) =
      [[49, 0, 0, 0, 0, 0, 0, 0], (d 7236), (d 7240), (d 7335)] :=
    read_path replay good 7336 [101, 7236, 7240, 7335] (by decide)
  exact point opened (by decide) (name7236 replay good)

private theorem address7355 : Reads log (d 7355) (.str (.str (.str .anonymous "Char") "ofNat") "_proof_1") := by
  have opened : blocks log (d 7355) =
      [[50, 0, 0, 0, 0, 0, 0, 0], (d 7351), (d 7354)] :=
    read_path replay good 7355 [239, 7351, 7354] (by decide)
  exact point opened (by decide) (name7351 replay good)

private theorem address7376 : Reads log (d 7376) (.str (.str (.str .anonymous "Char") "ofNat") "_proof_2") := by
  have opened : blocks log (d 7376) =
      [[50, 0, 0, 0, 0, 0, 0, 0], (d 7362), (d 7375)] :=
    read_path replay good 7376 [239, 7362, 7375] (by decide)
  exact point opened (by decide) (name7362 replay good)

private theorem address7828 : Reads log (d 7828) (.str .anonymous "instDecidableEqBool") := by
  have opened : blocks log (d 7828) =
      [[49, 0, 0, 0, 0, 0, 0, 0], (d 7703), (d 7719), (d 7827)] :=
    read_path replay good 7828 [101, 7703, 7719, 7827] (by decide)
  exact point opened (by decide) (name7703 replay good)

private theorem address8122 : Reads log (d 8122) (.str (.str (.str .anonymous "Nat") "gcd") "_unary") := by
  have opened : blocks log (d 8122) =
      [[49, 0, 0, 0, 0, 0, 0, 0], (d 7399), (d 7466), (d 8121)] :=
    read_path replay good 8122 [101, 7399, 7466, 8121] (by decide)
  exact point opened (by decide) (name7399 replay good)

private theorem address8325 : Reads log (d 8325) (.str (.str .anonymous "Nat") "bitwise") := by
  have opened : blocks log (d 8325) =
      [[49, 0, 0, 0, 0, 0, 0, 0], (d 8139), (d 8142), (d 8324)] :=
    read_path replay good 8325 [101, 8139, 8142, 8324] (by decide)
  exact point opened (by decide) (name8139 replay good)

private theorem address8425 : Reads log (d 8425) (.str .anonymous "bne") := by
  have opened : blocks log (d 8425) =
      [[49, 1, 0, 0, 0, 0, 0, 0], (d 8342), (d 8399), (d 8424)] :=
    read_path replay good 8425 [97, 8342, 8399, 8424] (by decide)
  exact point opened (by decide) (name8342 replay good)

private theorem address8467 : Reads log (d 8467) (.str .anonymous "instBEqOfDecidableEq") := by
  have opened : blocks log (d 8467) =
      [[49, 1, 0, 0, 0, 0, 0, 0], (d 8434), (d 8443), (d 8466)] :=
    read_path replay good 8467 [97, 8434, 8443, 8466] (by decide)
  exact point opened (by decide) (name8434 replay good)

private theorem address8678 : Reads log (d 8678) (.str (.str (.str .anonymous "Nat") "shiftLeft") "_f") := by
  have opened : blocks log (d 8678) =
      [[49, 0, 0, 0, 0, 0, 0, 0], (d 8482), (d 2265), (d 8677)] :=
    read_path replay good 8678 [101, 8482, 2265, 8677] (by decide)
  exact point opened (by decide) (name8482 replay good)

private theorem address8707 : Reads log (d 8707) (.str (.str (.str .anonymous "Nat") "shiftRight") "_f") := by
  have opened : blocks log (d 8707) =
      [[49, 0, 0, 0, 0, 0, 0, 0], (d 8692), (d 2265), (d 8706)] :=
    read_path replay good 8707 [101, 8692, 2265, 8706] (by decide)
  exact point opened (by decide) (name8692 replay good)

omit replay good in
/-- Each address used by the reserved records reads as its declared name, and
none of them opens to a recursor. -/
theorem read {arena : Nat → Vector F 8} {params : Array F} {log : J0.Log}
    (replay : K.ExportCore.SetupReplay arena params log) (good : ¬J0.Bad log) :
    ∀ n name, (n, name) ∈ dependencies →
      addressName log (arena n).toList = name ∧
      ((K.Expressions.blocks log (arena n).toList).headD []).take 2 ≠ [54, 2] :=
  cons (pinned (Pins.address613 replay good) (path613 replay good) (by decide)) <|
  cons (pinned (Pins.address615 replay good) (path615 replay good) (by decide)) <|
  cons (pinned (Pins.address617 replay good) (path617 replay good) (by decide)) <|
  cons (pinned (Pins.address668 replay good) (path668 replay good) (by decide)) <|
  cons (pinned (Pins.address669 replay good) (path669 replay good) (by decide)) <|
  cons (pinned (Pins.address7030 replay good) (path7030 replay good) (by decide)) <|
  cons (pinned (Pins.address7056 replay good) (path7056 replay good) (by decide)) <|
  cons (pinned (Pins.address2996 replay good) (path2996 replay good) (by decide)) <|
  cons (pinned (Pins.address7383 replay good) (path7383 replay good) (by decide)) <|
  cons (pinned (Pins.address3203 replay good) (path3203 replay good) (by decide)) <|
  cons (pinned (Pins.address3237 replay good) (path3237 replay good) (by decide)) <|
  cons (pinned (Pins.address3071 replay good) (path3071 replay good) (by decide)) <|
  cons (pinned (Pins.address7393 replay good) (path7393 replay good) (by decide)) <|
  cons (pinned (Pins.address2398 replay good) (path2398 replay good) (by decide)) <|
  cons (pinned (Pins.address4913 replay good) (path4913 replay good) (by decide)) <|
  cons (pinned (Pins.address5831 replay good) (path5831 replay good) (by decide)) <|
  cons (pinned (Pins.address6172 replay good) (path6172 replay good) (by decide)) <|
  cons (pinned (Pins.address2422 replay good) (path2422 replay good) (by decide)) <|
  cons (pinned (Pins.address6797 replay good) (path6797 replay good) (by decide)) <|
  cons (pinned (Pins.address6482 replay good) (path6482 replay good) (by decide)) <|
  cons (pinned (Pins.address8132 replay good) (path8132 replay good) (by decide)) <|
  cons (pinned (Pins.address2445 replay good) (path2445 replay good) (by decide)) <|
  cons (pinned (Pins.address8330 replay good) (path8330 replay good) (by decide)) <|
  cons (pinned (Pins.address8336 replay good) (path8336 replay good) (by decide)) <|
  cons (pinned (Pins.address8476 replay good) (path8476 replay good) (by decide)) <|
  cons (pinned (Pins.address8686 replay good) (path8686 replay good) (by decide)) <|
  cons (pinned (Pins.address8715 replay good) (path8715 replay good) (by decide)) <|
  cons (pinned (Pins.address8721 replay good) (path8721 replay good) (by decide)) <|
  cons (pinned (Pins.address8724 replay good) (path8724 replay good) (by decide)) <|
  cons (pinned (Pins.address8728 replay good) (path8728 replay good) (by decide)) <|
  cons (pinned (Pins.address8732 replay good) (path8732 replay good) (by decide)) <|
  cons (pinned (Pins.address8763 replay good) (path8763 replay good) (by decide)) <|
  cons (pinned (Pins.address8773 replay good) (path8773 replay good) (by decide)) <|
  cons (pinned (Pins.address9649 replay good) (path9649 replay good) (by decide)) <|
  cons (pinned (Pins.address1265 replay good) (path1265 replay good) (by decide)) <|
  cons (pinned (Pins.address9655 replay good) (path9655 replay good) (by decide)) <|
  cons (address837 replay good) <|
  cons (address996 replay good) <|
  cons (address1181 replay good) <|
  cons (address1994 replay good) <|
  cons (address2122 replay good) <|
  cons (address2152 replay good) <|
  cons (address2390 replay good) <|
  cons (address2414 replay good) <|
  cons (address2437 replay good) <|
  cons (address2591 replay good) <|
  cons (address2656 replay good) <|
  cons (address2844 replay good) <|
  cons (address2867 replay good) <|
  cons (address2952 replay good) <|
  cons (address4386 replay good) <|
  cons (address4518 replay good) <|
  cons (address4664 replay good) <|
  cons (address4686 replay good) <|
  cons (address4732 replay good) <|
  cons (address4753 replay good) <|
  cons (address4905 replay good) <|
  cons (address4941 replay good) <|
  cons (address5252 replay good) <|
  cons (address5269 replay good) <|
  cons (address5318 replay good) <|
  cons (address5823 replay good) <|
  cons (address6164 replay good) <|
  cons (address6450 replay good) <|
  cons (address6465 replay good) <|
  cons (address6777 replay good) <|
  cons (address6934 replay good) <|
  cons (address6990 replay good) <|
  cons (address7038 replay good) <|
  cons (address7049 replay good) <|
  cons (address7101 replay good) <|
  cons (address7140 replay good) <|
  cons (address7180 replay good) <|
  cons (address7215 replay good) <|
  cons (address7242 replay good) <|
  cons (address7246 replay good) <|
  cons (address7273 replay good) <|
  cons (address7336 replay good) <|
  cons (address7355 replay good) <|
  cons (address7376 replay good) <|
  cons (address7828 replay good) <|
  cons (address7903 replay good) <|
  cons (address8122 replay good) <|
  cons (address8325 replay good) <|
  cons (address8425 replay good) <|
  cons (address8467 replay good) <|
  cons (address8678 replay good) <|
  cons (address8707 replay good) <|
  cons (address9639 replay good) <|
  fun _ _ h => absurd h List.not_mem_nil

omit replay good in
/-- Constructor ordinal zero of the `Lean.Syntax` block is `missing`. -/
theorem syntax_missing {arena : Nat → Vector F 8} {params : Array F} {log : J0.Log}
    (replay : K.ExportCore.SetupReplay arena params log) (good : ¬J0.Bad log) {x : J0.Digest}
    (opened : J0.Absorb log J0.zero [[54, 1, 0, 0, 0, 0, 0, 0], (arena 9638).toList] x) :
    addressName log x = Core.Admission.Reserved.leanSyntaxName.str "missing" ∧
    ((K.Expressions.blocks log x).headD []).take 2 ≠ [54, 2] :=
  missing replay good opened

omit replay good in
/-- The premise of `syntax_missing` holds after one further compression, so
that theorem is not vacuous over a good replay of the setup. -/
theorem syntax_opened {arena : Nat → Vector F 8} {params : Array F} {log : J0.Log}
    (replay : K.ExportCore.SetupReplay arena params log) (good : ¬J0.Bad log) :
    ∃ (call : J0.Call) (x : J0.Digest),
      K.ExportCore.SetupReplay arena params (call :: log) ∧ ¬J0.Bad (call :: log) ∧
      J0.Absorb (call :: log) J0.zero [[54, 1, 0, 0, 0, 0, 0, 0], (arena 9638).toList] x := by
  have zero : Absorb log J0.zero
      [[54, 1, 0, 0, 0, 0, 0, 0], (arena 612).toList] (arena 615).toList := by
    have opening := path_logged replay
      (List.all_eq_true.mp Pins.checked (615, [59, 612]) (by decide))
    change Absorb log J0.zero [(arena 59).toList, (arena 612).toList] _ at opening
    rwa [replay.literal 59 #v[54, 1, 0, 0, 0, 0, 0, 0] rfl] at opening
  obtain ⟨mid, first⟩ : ∃ mid, ⟨J0.zero, [54, 1, 0, 0, 0, 0, 0, 0], mid⟩ ∈ log := by
    cases zero with
    | step first _ => exact ⟨_, first⟩
  obtain ⟨x, unused⟩ := Infinite.exists_notMem_finset (J0.zero :: log.map Call.out).toFinset
  simp only [List.mem_toFinset, List.mem_cons, List.mem_map, not_or, not_exists, not_and] at unused
  refine ⟨⟨mid, (arena 9638).toList, x⟩, x,
    ⟨replay.literal, fun i l r h => .tail _ (replay.step i l r h), replay.root⟩, ?_,
    .step (.tail _ first) (.step (.head _) .done)⟩
  rintro (⟨c, mem, out⟩ | ⟨c, mem, e, mem', out, apart⟩)
  · rcases List.mem_cons.mp mem with rfl | mem
    · exact unused.1 out
    · exact good (.inl ⟨c, mem, out⟩)
  · rcases List.mem_cons.mp mem with rfl | mem <;> rcases List.mem_cons.mp mem' with rfl | mem'
    · simp at apart
    · exact unused.2 e mem' out.symm
    · exact unused.2 c mem out
    · exact good (.inr ⟨c, mem, e, mem', out, apart⟩)

/-! Controls: the next ordinal reads as another constructor, a recursor node
of the same setup fails the prefix test, and the trace check rejects a wrong
constructor header. -/

omit replay good in
theorem syntax_ordinal {arena : Nat → Vector F 8} {params : Array F} {log : J0.Log}
    (replay : K.ExportCore.SetupReplay arena params log) (good : ¬J0.Bad log) {x : J0.Digest}
    (opened : J0.Absorb log J0.zero [[54, 1, 0, 1, 0, 0, 0, 0], (arena 9638).toList] x) :
    addressName log x ≠ Core.Admission.Reserved.leanSyntaxName.str "missing" := by
  rw [(node replay good opened).1]
  decide

theorem recursor_prefix :
    ((blocks log (d 1748)).headD []).take 2 = [54, 2] := by
  have opened : blocks log (d 1748) = [[54, 2, 0, 0, 0, 0, 0, 0], (d 612)] :=
    read_path replay good 1748 [16, 612] (by decide)
  rw [opened]
  rfl

omit replay good in
set_option maxRecDepth 10000 in
example : Pins.check (fun i => SetupData.steps.toList[i]?) 5252 [3070, 60] = false := by
  rw [SetupData.steps, Array.toList_flatten, flat]
  decide

example : dependencies.length = 89 := rfl

end VLean.EndToEnd.ReservedNames
