import Proof.J0.AddressHeader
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
  path614 path616 path618 path669 path670 path7031 path7057 path2997
  path7384 path3204 path3238 path3072 path7394 path2399 path4914 path5832
  path6173 path2423 path6798 path6483 path8133 path2446 path8331 path8337
  path8477 path8687 path8716 path8722 path8725 path8729 path8733 path8764
  path8774 path9650 path1266 path9656
  from Proof.EndToEnd.Readback.Pins.Address
variable {arena : Nat → Vector F 8} {params : Array F} {log : J0.Log}
  (replay : ExportCore.SetupReplay arena params log) (good : ¬J0.Bad log)
local notation "d" n => Vector.toList (arena n)

private theorem pinned {x : J0.Digest} {name : ConLeche.Name} {a b c e f g : F} {xs : J0.Digest}
    {ys : List J0.Digest} (named : addressName log x = name)
    (opened : blocks log x = (a :: b :: c :: e :: f :: g :: xs) :: ys)
    (ne : [a, b, c, e, f, g] ≠ address![54, 2]) : Reads log x name :=
  ⟨named, by rw [opened]; exact ne⟩

private theorem cons {n : Nat} {name : ConLeche.Name} {rows : List (Nat × ConLeche.Name)}
    (first : Reads log (d n) name) (rest : ∀ m l, (m, l) ∈ rows → Reads log (d m) l) :
    ∀ m l, (m, l) ∈ (n, name) :: rows → Reads log (d m) l := by
  intro m l h
  rcases List.mem_cons.mp h with h | h
  · cases h; exact first
  · exact rest m l h

include replay good

private theorem address997 : Reads log (d 997) (.str (.str .anonymous "LT") "lt") := by
  have opened : blocks log (d 997) =
      [address![49, 1, 0, 0], (d 930), (d 988), (d 996)] :=
    read_path replay good 997 [97, 930, 988, 996] (by decide)
  exact point opened (by decide) (name930 replay good)

private theorem address1182 : Reads log (d 1182) (.str .anonymous "instLTNat") := by
  have opened : blocks log (d 1182) =
      [address![49, 0, 0, 0], (d 1006), (d 1010), (d 1181)] :=
    read_path replay good 1182 [101, 1006, 1010, 1181] (by decide)
  exact point opened (by decide) (name1006 replay good)

private theorem address1995 : Reads log (d 1995) (.str (.str .anonymous "Nat") "brecOn") := by
  have opened : blocks log (d 1995) =
      [address![49, 1, 0, 0], (d 1735), (d 1908), (d 1994)] :=
    read_path replay good 1995 [97, 1735, 1908, 1994] (by decide)
  exact point opened (by decide) (name1735 replay good)

private theorem address2123 : Reads log (d 2123) (.str (.str .anonymous "OfNat") "ofNat") := by
  have opened : blocks log (d 2123) =
      [address![49, 1, 0, 0], (d 2035), (d 2115), (d 2122)] :=
    read_path replay good 2123 [97, 2035, 2115, 2122] (by decide)
  exact point opened (by decide) (name2035 replay good)

private theorem address2153 : Reads log (d 2153) (.str .anonymous "instOfNatNat") := by
  have opened : blocks log (d 2153) =
      [address![49, 0, 0, 0], (d 2134), (d 2141), (d 2152)] :=
    read_path replay good 2153 [101, 2134, 2141, 2152] (by decide)
  exact point opened (by decide) (name2134 replay good)

private theorem address2391 : Reads log (d 2391) (.str (.str (.str .anonymous "Nat") "add") "_f") := by
  have opened : blocks log (d 2391) =
      [address![49, 0, 0, 0], (d 2343), (d 2266), (d 2390)] :=
    read_path replay good 2391 [101, 2343, 2266, 2390] (by decide)
  exact point opened (by decide) (name2343 replay good)

private theorem address2415 : Reads log (d 2415) (.str (.str (.str .anonymous "Nat") "mul") "_f") := by
  have opened : blocks log (d 2415) =
      [address![49, 0, 0, 0], (d 2259), (d 2266), (d 2414)] :=
    read_path replay good 2415 [101, 2259, 2266, 2414] (by decide)
  exact point opened (by decide) (name2259 replay good)

private theorem address2438 : Reads log (d 2438) (.str (.str (.str .anonymous "Nat") "pow") "_f") := by
  have opened : blocks log (d 2438) =
      [address![49, 0, 0, 0], (d 2006), (d 2016), (d 2437)] :=
    read_path replay good 2438 [101, 2006, 2016, 2437] (by decide)
  exact point opened (by decide) (name2006 replay good)

private theorem address2868 : Reads log (d 2868) (.str (.str .anonymous "Nat") "isValidChar") := by
  have opened : blocks log (d 2868) =
      [address![49, 0, 0, 0], (d 2669), (d 1020), (d 2867)] :=
    read_path replay good 2868 [101, 2669, 1020, 2867] (by decide)
  exact point opened (by decide) (name2669 replay good)

private theorem address2953 : Reads log (d 2953) (.str (.str .anonymous "UInt32") "isValidChar") := by
  have opened : blocks log (d 2953) =
      [address![49, 0, 0, 0], (d 2663), (d 2665), (d 2952)] :=
    read_path replay good 2953 [101, 2663, 2665, 2952] (by decide)
  exact point opened (by decide) (name2663 replay good)

private theorem address4519 : Reads log (d 4519) (.str .anonymous "Not") := by
  have opened : blocks log (d 4519) =
      [address![49, 0, 0, 0], (d 4490), (d 2677), (d 4518)] :=
    read_path replay good 4519 [101, 4490, 2677, 4518] (by decide)
  exact point opened (by decide) (name4490 replay good)

private theorem address4665 : Reads log (d 4665) (.str .anonymous "dite") := by
  have opened : blocks log (d 4665) =
      [address![49, 1, 0, 0], (d 4594), (d 4605), (d 4664)] :=
    read_path replay good 4665 [97, 4594, 4605, 4664] (by decide)
  exact point opened (by decide) (name4594 replay good)

private theorem address4687 : Reads log (d 4687) (.str .anonymous "ite") := by
  have opened : blocks log (d 4687) =
      [address![49, 1, 0, 0], (d 4377), (d 4590), (d 4686)] :=
    read_path replay good 4687 [97, 4377, 4590, 4686] (by decide)
  exact point opened (by decide) (name4377 replay good)

private theorem address4733 : Reads log (d 4733) (.str (.str .anonymous "LE") "le") := by
  have opened : blocks log (d 4733) =
      [address![49, 1, 0, 0], (d 4695), (d 4726), (d 4732)] :=
    read_path replay good 4733 [97, 4695, 4726, 4732] (by decide)
  exact point opened (by decide) (name4695 replay good)

private theorem address4754 : Reads log (d 4754) (.str .anonymous "instLENat") := by
  have opened : blocks log (d 4754) =
      [address![49, 0, 0, 0], (d 4741), (d 4745), (d 4753)] :=
    read_path replay good 4754 [101, 4741, 4745, 4753] (by decide)
  exact point opened (by decide) (name4741 replay good)

private theorem address4906 : Reads log (d 4906) (.str (.str (.str .anonymous "Nat") "ble") "_f") := by
  have opened : blocks log (d 4906) =
      [address![49, 0, 0, 0], (d 4796), (d 4803), (d 4905)] :=
    read_path replay good 4906 [101, 4796, 4803, 4905] (by decide)
  exact point opened (by decide) (name4796 replay good)

private theorem address4942 : Reads log (d 4942) (.str (.str .anonymous "Nat") "decLe") := by
  have opened : blocks log (d 4942) =
      [address![49, 0, 0, 0], (d 4770), (d 4777), (d 4941)] :=
    read_path replay good 4942 [101, 4770, 4777, 4941] (by decide)
  exact point opened (by decide) (name4770 replay good)

private theorem address5270 : Reads log (d 5270) (.str (.str (.str .anonymous "Nat") "mod") "match_1") := by
  have opened : blocks log (d 5270) =
      [address![49, 1, 0, 0], (d 5180), (d 5238), (d 5269)] :=
    read_path replay good 5270 [97, 5180, 5238, 5269] (by decide)
  exact point opened (by decide) (name5180 replay good)

private theorem address5319 : Reads log (d 5319) (.str (.str .anonymous "Nat") "decLt") := by
  have opened : blocks log (d 5319) =
      [address![49, 0, 0, 0], (d 5305), (d 5312), (d 5318)] :=
    read_path replay good 5319 [101, 5305, 5312, 5318] (by decide)
  exact point opened (by decide) (name5305 replay good)

private theorem address5824 : Reads log (d 5824) (.str (.str (.str .anonymous "Nat") "beq") "_f") := by
  have opened : blocks log (d 5824) =
      [address![49, 0, 0, 0], (d 5719), (d 4803), (d 5823)] :=
    read_path replay good 5824 [101, 5719, 4803, 5823] (by decide)
  exact point opened (by decide) (name5719 replay good)

private theorem address6165 : Reads log (d 6165) (.str (.str (.str .anonymous "Nat") "sub") "_f") := by
  have opened : blocks log (d 6165) =
      [address![49, 0, 0, 0], (d 6130), (d 2266), (d 6164)] :=
    read_path replay good 6165 [101, 6130, 2266, 6164] (by decide)
  exact point opened (by decide) (name6130 replay good)

private theorem address6451 : Reads log (d 6451) (.str (.str .anonymous "Nat") "lt_succ_self") := by
  have opened : blocks log (d 6451) =
      [address![50, 0, 0, 0], (d 6447), (d 6450)] :=
    read_path replay good 6451 [240, 6447, 6450] (by decide)
  exact point opened (by decide) (name6447 replay good)

private theorem address6466 : Reads log (d 6466) (.str (.str .anonymous "Nat") "modCore") := by
  have opened : blocks log (d 6466) =
      [address![49, 0, 0, 0], (d 5295), (d 1732), (d 6465)] :=
    read_path replay good 6466 [101, 5295, 1732, 6465] (by decide)
  exact point opened (by decide) (name5295 replay good)

private theorem address6778 : Reads log (d 6778) (.str (.str (.str .anonymous "Nat") "div") "go") := by
  have opened : blocks log (d 6778) =
      [address![49, 0, 0, 0], (d 5359), (d 5334), (d 6777)] :=
    read_path replay good 6778 [101, 5359, 5334, 6777] (by decide)
  exact point opened (by decide) (name5359 replay good)

private theorem address6935 : Reads log (d 6935) (.str (.str .anonymous "List") "utf8Encode") := by
  have opened : blocks log (d 6935) =
      [address![49, 0, 0, 0], (d 3082), (d 3084), (d 6934)] :=
    read_path replay good 6935 [101, 3082, 3084, 6934] (by decide)
  exact point opened (by decide) (name3082 replay good)

private theorem address7050 : Reads log (d 7050) (.str (.str (.str .anonymous "String") "ofList") "_proof_1") := by
  have opened : blocks log (d 7050) =
      [address![50, 0, 0, 0], (d 7046), (d 7049)] :=
    read_path replay good 7050 [240, 7046, 7049] (by decide)
  exact point opened (by decide) (name7046 replay good)

private theorem address7102 : Reads log (d 7102) (.str (.str .anonymous "Bool") "or") := by
  have opened : blocks log (d 7102) =
      [address![49, 0, 0, 0], (d 7087), (d 7090), (d 7101)] :=
    read_path replay good 7102 [101, 7087, 7090, 7101] (by decide)
  exact point opened (by decide) (name7087 replay good)

private theorem address7141 : Reads log (d 7141) (.str .anonymous "instDecidableOr") := by
  have opened : blocks log (d 7141) =
      [address![49, 0, 0, 0], (d 7070), (d 7081), (d 7140)] :=
    read_path replay good 7141 [101, 7070, 7081, 7140] (by decide)
  exact point opened (by decide) (name7070 replay good)

private theorem address7181 : Reads log (d 7181) (.str (.str .anonymous "Bool") "and") := by
  have opened : blocks log (d 7181) =
      [address![49, 0, 0, 0], (d 7171), (d 7090), (d 7180)] :=
    read_path replay good 7181 [101, 7171, 7090, 7180] (by decide)
  exact point opened (by decide) (name7171 replay good)

private theorem address7216 : Reads log (d 7216) (.str .anonymous "instDecidableAnd") := by
  have opened : blocks log (d 7216) =
      [address![49, 0, 0, 0], (d 7157), (d 7166), (d 7215)] :=
    read_path replay good 7216 [101, 7157, 7166, 7215] (by decide)
  exact point opened (by decide) (name7157 replay good)

private theorem address7274 : Reads log (d 7274) (.str (.str .anonymous "BitVec") "ofNatLT") := by
  have opened : blocks log (d 7274) =
      [address![49, 0, 0, 0], (d 7253), (d 7260), (d 7273)] :=
    read_path replay good 7274 [101, 7253, 7260, 7273] (by decide)
  exact point opened (by decide) (name7253 replay good)

private theorem address7337 : Reads log (d 7337) (.str (.str .anonymous "Char") "ofNatAux") := by
  have opened : blocks log (d 7337) =
      [address![49, 0, 0, 0], (d 7237), (d 7241), (d 7336)] :=
    read_path replay good 7337 [101, 7237, 7241, 7336] (by decide)
  exact point opened (by decide) (name7237 replay good)

private theorem address7356 : Reads log (d 7356) (.str (.str (.str .anonymous "Char") "ofNat") "_proof_1") := by
  have opened : blocks log (d 7356) =
      [address![50, 0, 0, 0], (d 7352), (d 7355)] :=
    read_path replay good 7356 [240, 7352, 7355] (by decide)
  exact point opened (by decide) (name7352 replay good)

private theorem address7377 : Reads log (d 7377) (.str (.str (.str .anonymous "Char") "ofNat") "_proof_2") := by
  have opened : blocks log (d 7377) =
      [address![50, 0, 0, 0], (d 7363), (d 7376)] :=
    read_path replay good 7377 [240, 7363, 7376] (by decide)
  exact point opened (by decide) (name7363 replay good)

private theorem address7829 : Reads log (d 7829) (.str .anonymous "instDecidableEqBool") := by
  have opened : blocks log (d 7829) =
      [address![49, 0, 0, 0], (d 7704), (d 7720), (d 7828)] :=
    read_path replay good 7829 [101, 7704, 7720, 7828] (by decide)
  exact point opened (by decide) (name7704 replay good)

private theorem address8123 : Reads log (d 8123) (.str (.str (.str .anonymous "Nat") "gcd") "_unary") := by
  have opened : blocks log (d 8123) =
      [address![49, 0, 0, 0], (d 7400), (d 7467), (d 8122)] :=
    read_path replay good 8123 [101, 7400, 7467, 8122] (by decide)
  exact point opened (by decide) (name7400 replay good)

private theorem address8326 : Reads log (d 8326) (.str (.str .anonymous "Nat") "bitwise") := by
  have opened : blocks log (d 8326) =
      [address![49, 0, 0, 0], (d 8140), (d 8143), (d 8325)] :=
    read_path replay good 8326 [101, 8140, 8143, 8325] (by decide)
  exact point opened (by decide) (name8140 replay good)

private theorem address8426 : Reads log (d 8426) (.str .anonymous "bne") := by
  have opened : blocks log (d 8426) =
      [address![49, 1, 0, 0], (d 8343), (d 8400), (d 8425)] :=
    read_path replay good 8426 [97, 8343, 8400, 8425] (by decide)
  exact point opened (by decide) (name8343 replay good)

private theorem address8468 : Reads log (d 8468) (.str .anonymous "instBEqOfDecidableEq") := by
  have opened : blocks log (d 8468) =
      [address![49, 1, 0, 0], (d 8435), (d 8444), (d 8467)] :=
    read_path replay good 8468 [97, 8435, 8444, 8467] (by decide)
  exact point opened (by decide) (name8435 replay good)

private theorem address8679 : Reads log (d 8679) (.str (.str (.str .anonymous "Nat") "shiftLeft") "_f") := by
  have opened : blocks log (d 8679) =
      [address![49, 0, 0, 0], (d 8483), (d 2266), (d 8678)] :=
    read_path replay good 8679 [101, 8483, 2266, 8678] (by decide)
  exact point opened (by decide) (name8483 replay good)

private theorem address8708 : Reads log (d 8708) (.str (.str (.str .anonymous "Nat") "shiftRight") "_f") := by
  have opened : blocks log (d 8708) =
      [address![49, 0, 0, 0], (d 8693), (d 2266), (d 8707)] :=
    read_path replay good 8708 [101, 8693, 2266, 8707] (by decide)
  exact point opened (by decide) (name8693 replay good)

omit replay good in
/-- Each address used by the reserved records reads as its declared name, and
none of them opens to a recursor. -/
theorem read {arena : Nat → Vector F 8} {params : Array F} {log : J0.Log}
    (replay : K.ExportCore.SetupReplay arena params log) (good : ¬J0.Bad log) :
    ∀ n name, (n, name) ∈ dependencies →
      addressName log (arena n).toList = name ∧
      ((K.Expressions.blocks log (arena n).toList).headD []).take 6 ≠ address![54, 2] :=
  cons (pinned (Pins.address614 replay good) (path614 replay good) (by decide)) <|
  cons (pinned (Pins.address616 replay good) (path616 replay good) (by decide)) <|
  cons (pinned (Pins.address618 replay good) (path618 replay good) (by decide)) <|
  cons (pinned (Pins.address669 replay good) (path669 replay good) (by decide)) <|
  cons (pinned (Pins.address670 replay good) (path670 replay good) (by decide)) <|
  cons (pinned (Pins.address7031 replay good) (path7031 replay good) (by decide)) <|
  cons (pinned (Pins.address7057 replay good) (path7057 replay good) (by decide)) <|
  cons (pinned (Pins.address2997 replay good) (path2997 replay good) (by decide)) <|
  cons (pinned (Pins.address7384 replay good) (path7384 replay good) (by decide)) <|
  cons (pinned (Pins.address3204 replay good) (path3204 replay good) (by decide)) <|
  cons (pinned (Pins.address3238 replay good) (path3238 replay good) (by decide)) <|
  cons (pinned (Pins.address3072 replay good) (path3072 replay good) (by decide)) <|
  cons (pinned (Pins.address7394 replay good) (path7394 replay good) (by decide)) <|
  cons (pinned (Pins.address2399 replay good) (path2399 replay good) (by decide)) <|
  cons (pinned (Pins.address4914 replay good) (path4914 replay good) (by decide)) <|
  cons (pinned (Pins.address5832 replay good) (path5832 replay good) (by decide)) <|
  cons (pinned (Pins.address6173 replay good) (path6173 replay good) (by decide)) <|
  cons (pinned (Pins.address2423 replay good) (path2423 replay good) (by decide)) <|
  cons (pinned (Pins.address6798 replay good) (path6798 replay good) (by decide)) <|
  cons (pinned (Pins.address6483 replay good) (path6483 replay good) (by decide)) <|
  cons (pinned (Pins.address8133 replay good) (path8133 replay good) (by decide)) <|
  cons (pinned (Pins.address2446 replay good) (path2446 replay good) (by decide)) <|
  cons (pinned (Pins.address8331 replay good) (path8331 replay good) (by decide)) <|
  cons (pinned (Pins.address8337 replay good) (path8337 replay good) (by decide)) <|
  cons (pinned (Pins.address8477 replay good) (path8477 replay good) (by decide)) <|
  cons (pinned (Pins.address8687 replay good) (path8687 replay good) (by decide)) <|
  cons (pinned (Pins.address8716 replay good) (path8716 replay good) (by decide)) <|
  cons (pinned (Pins.address8722 replay good) (path8722 replay good) (by decide)) <|
  cons (pinned (Pins.address8725 replay good) (path8725 replay good) (by decide)) <|
  cons (pinned (Pins.address8729 replay good) (path8729 replay good) (by decide)) <|
  cons (pinned (Pins.address8733 replay good) (path8733 replay good) (by decide)) <|
  cons (pinned (Pins.address8764 replay good) (path8764 replay good) (by decide)) <|
  cons (pinned (Pins.address8774 replay good) (path8774 replay good) (by decide)) <|
  cons (pinned (Pins.address9650 replay good) (path9650 replay good) (by decide)) <|
  cons (pinned (Pins.address1266 replay good) (path1266 replay good) (by decide)) <|
  cons (pinned (Pins.address9656 replay good) (path9656 replay good) (by decide)) <|
  cons (address838 replay good) <|
  cons (address997 replay good) <|
  cons (address1182 replay good) <|
  cons (address1995 replay good) <|
  cons (address2123 replay good) <|
  cons (address2153 replay good) <|
  cons (address2391 replay good) <|
  cons (address2415 replay good) <|
  cons (address2438 replay good) <|
  cons (address2592 replay good) <|
  cons (address2657 replay good) <|
  cons (address2845 replay good) <|
  cons (address2868 replay good) <|
  cons (address2953 replay good) <|
  cons (address4387 replay good) <|
  cons (address4519 replay good) <|
  cons (address4665 replay good) <|
  cons (address4687 replay good) <|
  cons (address4733 replay good) <|
  cons (address4754 replay good) <|
  cons (address4906 replay good) <|
  cons (address4942 replay good) <|
  cons (address5253 replay good) <|
  cons (address5270 replay good) <|
  cons (address5319 replay good) <|
  cons (address5824 replay good) <|
  cons (address6165 replay good) <|
  cons (address6451 replay good) <|
  cons (address6466 replay good) <|
  cons (address6778 replay good) <|
  cons (address6935 replay good) <|
  cons (address6991 replay good) <|
  cons (address7039 replay good) <|
  cons (address7050 replay good) <|
  cons (address7102 replay good) <|
  cons (address7141 replay good) <|
  cons (address7181 replay good) <|
  cons (address7216 replay good) <|
  cons (address7243 replay good) <|
  cons (address7247 replay good) <|
  cons (address7274 replay good) <|
  cons (address7337 replay good) <|
  cons (address7356 replay good) <|
  cons (address7377 replay good) <|
  cons (address7829 replay good) <|
  cons (address7904 replay good) <|
  cons (address8123 replay good) <|
  cons (address8326 replay good) <|
  cons (address8426 replay good) <|
  cons (address8468 replay good) <|
  cons (address8679 replay good) <|
  cons (address8708 replay good) <|
  cons (address9640 replay good) <|
  fun _ _ h => absurd h List.not_mem_nil

omit replay good in
/-- Constructor ordinal zero of the `Lean.Syntax` block is `missing`. -/
theorem syntax_missing {arena : Nat → Vector F 8} {params : Array F} {log : J0.Log}
    (replay : K.ExportCore.SetupReplay arena params log) (good : ¬J0.Bad log) {x : J0.Digest}
    (opened : J0.Absorb log J0.zero [address![54, 1, 0, 0], (arena 9639).toList] x) :
    addressName log x = Core.Admission.Reserved.leanSyntaxName.str "missing" ∧
    ((K.Expressions.blocks log x).headD []).take 6 ≠ address![54, 2] :=
  missing replay good opened

omit replay good in
/-- The premise of `syntax_missing` holds after one further compression, so
that theorem is not vacuous over a good replay of the setup. -/
theorem syntax_opened {arena : Nat → Vector F 8} {params : Array F} {log : J0.Log}
    (replay : K.ExportCore.SetupReplay arena params log) (good : ¬J0.Bad log) :
    ∃ (call : J0.Call) (x : J0.Digest),
      K.ExportCore.SetupReplay arena params (call :: log) ∧ ¬J0.Bad (call :: log) ∧
      J0.Absorb (call :: log) J0.zero [address![54, 1, 0, 0], (arena 9639).toList] x := by
  have zero : Absorb log J0.zero
      [address![54, 1, 0, 0], (arena 613).toList] (arena 616).toList := by
    have opening := path_logged replay
      (List.all_eq_true.mp Pins.checked (616, [59, 613]) (by decide))
    change Absorb log J0.zero [(arena 59).toList, (arena 613).toList] _ at opening
    rwa [replay.literal 59 #address![54, 1, 0, 0] rfl] at opening
  obtain ⟨mid, first⟩ : ∃ mid, ⟨J0.zero, address![54, 1, 0, 0], mid⟩ ∈ log := by
    cases zero with
    | step first _ => exact ⟨_, first⟩
  obtain ⟨x, unused⟩ := Infinite.exists_notMem_finset (J0.zero :: log.map Call.out).toFinset
  simp only [List.mem_toFinset, List.mem_cons, List.mem_map, not_or, not_exists, not_and] at unused
  refine ⟨⟨mid, (arena 9639).toList, x⟩, x,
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
    (opened : J0.Absorb log J0.zero [address![54, 1, 0, 1], (arena 9639).toList] x) :
    addressName log x ≠ Core.Admission.Reserved.leanSyntaxName.str "missing" := by
  rw [(node replay good opened).1]
  decide

theorem recursor_prefix :
    ((blocks log (d 1749)).headD []).take 6 = address![54, 2] := by
  have opened : blocks log (d 1749) = [address![54, 2, 0, 0], (d 613)] :=
    read_path replay good 1749 [16, 613] (by decide)
  rw [opened]
  rfl

omit replay good in
set_option maxRecDepth 10000 in
example : Pins.check (fun i => SetupData.steps.toList[i]?) 5253 [3071, 60] = false := by
  rw [SetupData.steps, Array.toList_flatten, flat]
  decide

example : dependencies.length = 89 := rfl

end VLean.EndToEnd.ReservedNames
