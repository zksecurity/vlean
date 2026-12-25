import Proof.EndToEnd.Readback.Reserved.Points.Check
import Proof.EndToEnd.Readback.Reserved.Names

/-! All declaration addresses below the reserved points.

`closure` extends `ReservedNames.dependencies` to every declaration that some
reserved declaration mentions, directly or not. The types and constructors of
the blocks in the table stay inside the table too. Only `autoParam` and its
argument `Lean.Syntax` are left out, since `autoParam` has its own check. -/

set_option autoImplicit false
namespace VLean.EndToEnd.ReservedPoints
open Swirl Core.Admission

def closure : NameTable := [
  (613, (.str .anonymous "Nat")),
  (615, (.str (.str .anonymous "Nat") "zero")),
  (617, (.str (.str .anonymous "Nat") "succ")),
  (668, (.str (.str .anonymous "Bool") "true")),
  (669, (.str (.str .anonymous "Bool") "false")),
  (837, (.str .anonymous "List")),
  (894, (.str .anonymous "Array")),
  (980, (.str .anonymous "LT")),
  (996, (.str (.str .anonymous "LT") "lt")),
  (1011, (.str (.str .anonymous "LT") "mk")),
  (1168, (.str (.str .anonymous "Nat") "le")),
  (1177, (.str (.str .anonymous "Nat") "lt")),
  (1181, (.str .anonymous "instLTNat")),
  (1246, (.str .anonymous "Fin")),
  (1265, (.str .anonymous "outParam")),
  (1399, (.str .anonymous "HPow")),
  (1422, (.str (.str .anonymous "HPow") "hPow")),
  (1533, (.str .anonymous "Pow")),
  (1554, (.str (.str .anonymous "HPow") "mk")),
  (1577, (.str (.str .anonymous "Pow") "pow")),
  (1596, (.str .anonymous "instHPow")),
  (1658, (.str .anonymous "NatPow")),
  (1674, (.str (.str .anonymous "Pow") "mk")),
  (1692, (.str (.str .anonymous "NatPow") "pow")),
  (1708, (.str .anonymous "instPowNat")),
  (1722, (.str (.str .anonymous "NatPow") "mk")),
  (1748, (.str (.str .anonymous "Nat") "rec")),
  (1799, (.str .anonymous "PUnit")),
  (1879, (.str .anonymous "PProd")),
  (1894, (.str (.str .anonymous "Nat") "below")),
  (1933, (.str (.str .anonymous "PProd") "mk")),
  (1946, (.str (.str .anonymous "PUnit") "unit")),
  (1981, (.str (.str (.str .anonymous "Nat") "brecOn") "go")),
  (1994, (.str (.str .anonymous "Nat") "brecOn")),
  (2027, (.str .anonymous "Unit")),
  (2104, (.str .anonymous "OfNat")),
  (2122, (.str (.str .anonymous "OfNat") "ofNat")),
  (2142, (.str (.str .anonymous "OfNat") "mk")),
  (2152, (.str .anonymous "instOfNatNat")),
  (2201, (.str (.str .anonymous "Nat") "casesOn")),
  (2214, (.str (.str .anonymous "Unit") "unit")),
  (2226, (.str (.str (.str .anonymous "Nat") "pow") "match_1")),
  (2317, (.str (.str (.str .anonymous "Nat") "mul") "match_1")),
  (2361, (.str (.str (.str .anonymous "Nat") "add") "match_1")),
  (2390, (.str (.str (.str .anonymous "Nat") "add") "_f")),
  (2398, (.str (.str .anonymous "Nat") "add")),
  (2414, (.str (.str (.str .anonymous "Nat") "mul") "_f")),
  (2422, (.str (.str .anonymous "Nat") "mul")),
  (2437, (.str (.str (.str .anonymous "Nat") "pow") "_f")),
  (2445, (.str (.str .anonymous "Nat") "pow")),
  (2449, (.str .anonymous "instNatPowNat")),
  (2510, (.str .anonymous "BitVec")),
  (2556, (.str .anonymous "UInt8")),
  (2591, (.str .anonymous "ByteArray")),
  (2656, (.str .anonymous "UInt32")),
  (2767, (.str .anonymous "Or")),
  (2844, (.str .anonymous "And")),
  (2867, (.str (.str .anonymous "Nat") "isValidChar")),
  (2897, (.str (.str .anonymous "Fin") "val")),
  (2913, (.str (.str .anonymous "BitVec") "toFin")),
  (2923, (.str (.str .anonymous "BitVec") "toNat")),
  (2938, (.str (.str .anonymous "UInt32") "toBitVec")),
  (2945, (.str (.str .anonymous "UInt32") "toNat")),
  (2952, (.str (.str .anonymous "UInt32") "isValidChar")),
  (2996, (.str .anonymous "Char")),
  (3071, (.str .anonymous "Eq")),
  (3120, (.str (.str .anonymous "List") "rec")),
  (3154, (.str (.str .anonymous "List") "below")),
  (3203, (.str (.str .anonymous "List") "nil")),
  (3237, (.str (.str .anonymous "List") "cons")),
  (3276, (.str (.str (.str .anonymous "List") "brecOn") "go")),
  (3292, (.str (.str .anonymous "List") "brecOn")),
  (3407, (.str (.str .anonymous "List") "casesOn")),
  (3433, (.str (.str (.str .anonymous "List") "toByteArray") "match_1")),
  (3468, (.str (.str .anonymous "ByteArray") "mk")),
  (3500, (.str (.str .anonymous "ByteArray") "rec")),
  (3512, (.str (.str .anonymous "ByteArray") "casesOn")),
  (3530, (.str (.str (.str .anonymous "ByteArray") "push") "match_1")),
  (3554, (.str (.str .anonymous "Array") "mk")),
  (3671, (.str (.str (.str .anonymous "List") "concat") "match_1")),
  (3748, (.str (.str (.str .anonymous "List") "concat") "_f")),
  (3759, (.str (.str .anonymous "List") "concat")),
  (3775, (.str (.str .anonymous "Array") "toList")),
  (3789, (.str (.str .anonymous "Array") "push")),
  (3804, (.str (.str .anonymous "ByteArray") "push")),
  (3822, (.str (.str (.str (.str .anonymous "List") "toByteArray") "loop") "_f")),
  (3830, (.str (.str (.str .anonymous "List") "toByteArray") "loop")),
  (3865, (.str (.str .anonymous "Array") "emptyWithCapacity")),
  (3873, (.str (.str .anonymous "Array") "empty")),
  (3880, (.str (.str .anonymous "ByteArray") "emptyWithCapacity")),
  (3885, (.str (.str .anonymous "ByteArray") "empty")),
  (3890, (.str (.str .anonymous "List") "toByteArray")),
  (3990, (.str (.str (.str .anonymous "List") "flatten") "match_1")),
  (4086, (.str (.str (.str .anonymous "List") "append") "match_1")),
  (4135, (.str (.str (.str .anonymous "List") "append") "_f")),
  (4146, (.str (.str .anonymous "List") "append")),
  (4164, (.str (.str (.str .anonymous "List") "flatten") "_f")),
  (4172, (.str (.str .anonymous "List") "flatten")),
  (4261, (.str (.str .anonymous "instDecidableEqList") "match_1")),
  (4314, (.str (.str (.str .anonymous "List") "map") "_f")),
  (4328, (.str (.str .anonymous "List") "map")),
  (4344, (.str (.str .anonymous "List") "flatMap")),
  (4368, (.str (.str .anonymous "Char") "val")),
  (4386, (.str .anonymous "Bool")),
  (4443, (.str (.str .anonymous "Bool") "rec")),
  (4458, (.str (.str .anonymous "Bool") "casesOn")),
  (4476, (.str (.str (.str .anonymous "Bool") "Reflects") "match_1")),
  (4513, (.str .anonymous "False")),
  (4518, (.str .anonymous "Not")),
  (4530, (.str (.str .anonymous "Bool") "Reflects")),
  (4579, (.str .anonymous "Decidable")),
  (4624, (.str (.str .anonymous "Decidable") "decide")),
  (4651, (.str (.str .anonymous "Decidable") "reflects_decide")),
  (4664, (.str .anonymous "dite")),
  (4686, (.str .anonymous "ite")),
  (4718, (.str .anonymous "LE")),
  (4732, (.str (.str .anonymous "LE") "le")),
  (4746, (.str (.str .anonymous "LE") "mk")),
  (4753, (.str .anonymous "instLENat")),
  (4778, (.str (.str .anonymous "Decidable") "intro")),
  (4867, (.str (.str (.str .anonymous "Nat") "ble") "match_1")),
  (4905, (.str (.str (.str .anonymous "Nat") "ble") "_f")),
  (4913, (.str (.str .anonymous "Nat") "ble")),
  (4931, (.str (.str (.str .anonymous "Nat") "decLe") "_proof_1")),
  (4941, (.str (.str .anonymous "Nat") "decLe")),
  (4954, (.str (.str .anonymous "UInt8") "ofBitVec")),
  (4964, (.str (.str .anonymous "BitVec") "ofFin")),
  (4985, (.str (.str .anonymous "Fin") "mk")),
  (5018, (.str .anonymous "HMod")),
  (5040, (.str (.str .anonymous "HMod") "hMod")),
  (5100, (.str .anonymous "Mod")),
  (5119, (.str (.str .anonymous "HMod") "mk")),
  (5139, (.str (.str .anonymous "Mod") "mod")),
  (5155, (.str .anonymous "instHMod")),
  (5169, (.str (.str .anonymous "Mod") "mk")),
  (5214, (.str .anonymous "namedPattern")),
  (5252, (.str (.str .anonymous "Eq") "refl")),
  (5269, (.str (.str (.str .anonymous "Nat") "mod") "match_1")),
  (5318, (.str (.str .anonymous "Nat") "decLt")),
  (5409, (.str (.str .anonymous "False") "rec")),
  (5419, (.str (.str .anonymous "False") "elim")),
  (5443, (.str (.str (.str .anonymous "Nat") "le") "refl")),
  (5456, (.str (.str (.str .anonymous "Nat") "le") "step")),
  (5480, (.str (.str (.str .anonymous "Nat") "le") "rec")),
  (5512, (.str (.str (.str .anonymous "Nat") "le") "casesOn")),
  (5609, (.str .anonymous "HEq")),
  (5709, (.str .anonymous "True")),
  (5798, (.str (.str (.str .anonymous "Nat") "beq") "match_1")),
  (5823, (.str (.str (.str .anonymous "Nat") "beq") "_f")),
  (5831, (.str (.str .anonymous "Nat") "beq")),
  (5844, (.str .anonymous "noConfusion_of_Nat")),
  (5866, (.str (.str .anonymous "Nat") "ctorIdx")),
  (5907, (.str (.str .anonymous "HEq") "refl")),
  (5932, (.str (.str (.str (.str .anonymous "Nat") "div") "go") "match_1")),
  (5993, (.str .anonymous "HSub")),
  (6015, (.str (.str .anonymous "HSub") "hSub")),
  (6053, (.str .anonymous "Sub")),
  (6070, (.str (.str .anonymous "HSub") "mk")),
  (6090, (.str (.str .anonymous "Sub") "sub")),
  (6106, (.str .anonymous "instHSub")),
  (6120, (.str (.str .anonymous "Sub") "mk")),
  (6150, (.str (.str .anonymous "Nat") "pred")),
  (6164, (.str (.str (.str .anonymous "Nat") "sub") "_f")),
  (6172, (.str (.str .anonymous "Nat") "sub")),
  (6176, (.str .anonymous "instSubNat")),
  (6226, (.str .anonymous "HAdd")),
  (6248, (.str (.str .anonymous "HAdd") "hAdd")),
  (6286, (.str .anonymous "Add")),
  (6303, (.str (.str .anonymous "HAdd") "mk")),
  (6322, (.str (.str .anonymous "Add") "add")),
  (6338, (.str .anonymous "instHAdd")),
  (6352, (.str (.str .anonymous "Add") "mk")),
  (6359, (.str .anonymous "instAddNat")),
  (6380, (.str (.str .anonymous "Nat") "div_rec_fuel_lemma")),
  (6415, (.str (.str (.str (.str .anonymous "Nat") "modCore") "go") "_f")),
  (6432, (.str (.str (.str .anonymous "Nat") "modCore") "go")),
  (6450, (.str (.str .anonymous "Nat") "lt_succ_self")),
  (6465, (.str (.str .anonymous "Nat") "modCore")),
  (6482, (.str (.str .anonymous "Nat") "mod")),
  (6486, (.str (.str .anonymous "Nat") "instMod")),
  (6509, (.str (.str .anonymous "Nat") "mod_lt")),
  (6522, (.str (.str (.str .anonymous "Fin") "Internal") "ofNat")),
  (6533, (.str (.str (.str .anonymous "BitVec") "ofNat") "_proof_1")),
  (6544, (.str (.str .anonymous "BitVec") "ofNat")),
  (6553, (.str (.str .anonymous "UInt8") "ofNat")),
  (6601, (.str .anonymous "HDiv")),
  (6623, (.str (.str .anonymous "HDiv") "hDiv")),
  (6661, (.str .anonymous "Div")),
  (6678, (.str (.str .anonymous "HDiv") "mk")),
  (6697, (.str (.str .anonymous "Div") "div")),
  (6713, (.str .anonymous "instHDiv")),
  (6727, (.str (.str .anonymous "Div") "mk")),
  (6760, (.str (.str (.str (.str .anonymous "Nat") "div") "go") "_f")),
  (6777, (.str (.str (.str .anonymous "Nat") "div") "go")),
  (6797, (.str (.str .anonymous "Nat") "div")),
  (6801, (.str (.str .anonymous "Nat") "instDiv")),
  (6926, (.str (.str .anonymous "String") "utf8EncodeChar")),
  (6934, (.str (.str .anonymous "List") "utf8Encode")),
  (6990, (.str (.str .anonymous "ByteArray") "IsValidUTF8")),
  (7030, (.str .anonymous "String")),
  (7038, (.str (.str .anonymous "String") "ofByteArray")),
  (7049, (.str (.str (.str .anonymous "String") "ofList") "_proof_1")),
  (7056, (.str (.str .anonymous "String") "ofList")),
  (7101, (.str (.str .anonymous "Bool") "or")),
  (7124, (.str (.str .anonymous "instDecidableOr") "_proof_1")),
  (7140, (.str .anonymous "instDecidableOr")),
  (7180, (.str (.str .anonymous "Bool") "and")),
  (7199, (.str (.str .anonymous "instDecidableAnd") "_proof_1")),
  (7215, (.str .anonymous "instDecidableAnd")),
  (7242, (.str (.str .anonymous "Char") "mk")),
  (7246, (.str (.str .anonymous "UInt32") "ofBitVec")),
  (7273, (.str (.str .anonymous "BitVec") "ofNatLT")),
  (7294, (.str (.str .anonymous "UInt32") "size")),
  (7316, (.str (.num (.str (.str (.str .anonymous "_private") "Init") "Prelude") 0) "isValidChar_UInt32")),
  (7322, (.str (.str (.str .anonymous "Char") "ofNatAux") "_private_1")),
  (7336, (.str (.str .anonymous "Char") "ofNatAux")),
  (7355, (.str (.str (.str .anonymous "Char") "ofNat") "_proof_1")),
  (7376, (.str (.str (.str .anonymous "Char") "ofNat") "_proof_2")),
  (7383, (.str (.str .anonymous "Char") "ofNat")),
  (7393, (.str .anonymous "eagerReduce")),
  (7457, (.str .anonymous "PSigma")),
  (7500, (.str .anonymous "InvImage")),
  (7579, (.str (.str (.str (.str (.str .anonymous "WellFounded") "Nat") "fix") "go") "_proof_1")),
  (7643, (.str (.str (.str (.str .anonymous "WellFounded") "Nat") "fix") "_proof_1")),
  (7677, (.str (.str (.str (.str .anonymous "WellFounded") "Nat") "fix") "go")),
  (7715, (.str .anonymous "DecidableEq")),
  (7768, (.str (.str (.str (.str .anonymous "Bool") "Internal") "and") "match_1")),
  (7786, (.str (.str .anonymous "Bool") "not")),
  (7798, (.str (.str .anonymous "Bool") "beq")),
  (7815, (.str (.str (.str .anonymous "Bool") "decEq") "_proof_1")),
  (7825, (.str (.str .anonymous "Bool") "decEq")),
  (7828, (.str .anonymous "instDecidableEqBool")),
  (7841, (.str (.str (.str .anonymous "WellFounded") "Nat") "eager")),
  (7863, (.str (.str (.str (.str .anonymous "WellFounded") "Nat") "fix") "_proof_2")),
  (7878, (.str (.str (.str .anonymous "WellFounded") "Nat") "fix")),
  (7903, (.str (.str .anonymous "PSigma") "mk")),
  (7927, (.str (.str .anonymous "PSigma") "rec")),
  (7947, (.str (.str .anonymous "PSigma") "casesOn")),
  (8040, (.str (.str (.str .anonymous "Nat") "decEq") "_proof_1")),
  (8050, (.str (.str .anonymous "Nat") "decEq")),
  (8053, (.str .anonymous "instDecidableEqNat")),
  (8101, (.str (.str (.str (.str (.num (.str (.str (.str (.str (.str .anonymous "_private") "Init") "Data") "Nat") "Gcd") 0) "Nat") "gcd") "_unary") "_proof_1")),
  (8122, (.str (.str (.str .anonymous "Nat") "gcd") "_unary")),
  (8132, (.str (.str .anonymous "Nat") "gcd")),
  (8242, (.str (.str (.str (.str (.num (.str (.str (.str (.str (.str (.str .anonymous "_private") "Init") "Data") "Nat") "Bitwise") "Basic") 0) "Nat") "bitwise") "_unary") "_proof_1")),
  (8315, (.str (.str (.str .anonymous "Nat") "bitwise") "_unary")),
  (8325, (.str (.str .anonymous "Nat") "bitwise")),
  (8330, (.str (.str .anonymous "Nat") "land")),
  (8336, (.str (.str .anonymous "Nat") "lor")),
  (8392, (.str .anonymous "BEq")),
  (8409, (.str (.str .anonymous "BEq") "beq")),
  (8425, (.str .anonymous "bne")),
  (8446, (.str (.str .anonymous "BEq") "mk")),
  (8467, (.str .anonymous "instBEqOfDecidableEq")),
  (8476, (.str (.str .anonymous "Nat") "xor")),
  (8489, (.str (.str (.str .anonymous "Nat") "shiftLeft") "match_1")),
  (8528, (.str .anonymous "HMul")),
  (8550, (.str (.str .anonymous "HMul") "hMul")),
  (8586, (.str .anonymous "Mul")),
  (8603, (.str (.str .anonymous "HMul") "mk")),
  (8622, (.str (.str .anonymous "Mul") "mul")),
  (8638, (.str .anonymous "instHMul")),
  (8652, (.str (.str .anonymous "Mul") "mk")),
  (8659, (.str .anonymous "instMulNat")),
  (8678, (.str (.str (.str .anonymous "Nat") "shiftLeft") "_f")),
  (8686, (.str (.str .anonymous "Nat") "shiftLeft")),
  (8707, (.str (.str (.str .anonymous "Nat") "shiftRight") "_f")),
  (8715, (.str (.str .anonymous "Nat") "shiftRight")),
  (8721, (.str .anonymous "Quot")),
  (8724, (.str (.str .anonymous "Quot") "mk")),
  (8728, (.str (.str .anonymous "Quot") "lift")),
  (8732, (.str (.str .anonymous "Quot") "ind")),
  (8763, (.str (.str .anonymous "Quot") "sound")),
  (8773, (.str .anonymous "optParam")),
  (9655, (.str .anonymous "semiOutParam"))]

/-- Member addresses of blocks (54) and of the quotient package (56) belong to
packages. Every other entry must be a point that matches its reserved record. -/
def checkEntry (names : NameTable) (e : Nat × ConLeche.Name) : Bool :=
  match opening e.1 with
  | some (h :: _) =>
    match Pins.headAt h with
    | some (54, _) | some (56, _) => true
    | _ => checkPoint names e.1 e.2
  | _ => false

/- Seven parts, since the kernel keeps its caches for the whole of one proof. -/

set_option maxRecDepth 100000 in
private theorem checked0 : ((closure.drop 0).take 40).all (checkEntry closure) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem checked1 : ((closure.drop 40).take 40).all (checkEntry closure) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem checked2 : ((closure.drop 80).take 40).all (checkEntry closure) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem checked3 : ((closure.drop 120).take 40).all (checkEntry closure) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem checked4 : ((closure.drop 160).take 40).all (checkEntry closure) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem checked5 : ((closure.drop 200).take 40).all (checkEntry closure) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem checked6 : ((closure.drop 240).take 40).all (checkEntry closure) = true := by
  decide +kernel

private theorem all_step {n : Nat} {p : Nat × ConLeche.Name → Bool} (k : Nat)
    (first : ((closure.drop n).take k).all p = true) (rest : (closure.drop (n + k)).all p = true) :
    (closure.drop n).all p = true := by
  rw [← List.take_append_drop k (closure.drop n), List.all_append, first, List.drop_drop, rest,
    Bool.and_self]

theorem closure_checked : closure.all (checkEntry closure) = true := by
  have done : (closure.drop 280).all (checkEntry closure) = true := by
    rw [List.drop_eq_nil_of_le (by decide +kernel)]
    rfl
  exact all_step (n := 0) 40 checked0 (all_step 40 checked1 (all_step 40 checked2
    (all_step 40 checked3 (all_step 40 checked4 (all_step 40 checked5 (all_step 40 checked6 done))))))

set_option maxRecDepth 100000 in
/-- The direct dependencies are part of the closure. -/
theorem dependencies_closed : (ReservedNames.dependencies.all fun e =>
    e.1 == 9649 || e.1 == 9639 || decide (e ∈ closure)) = true := by
  decide +kernel

end VLean.EndToEnd.ReservedPoints
