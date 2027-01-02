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
  (614, (.str .anonymous "Nat")),
  (616, (.str (.str .anonymous "Nat") "zero")),
  (618, (.str (.str .anonymous "Nat") "succ")),
  (669, (.str (.str .anonymous "Bool") "true")),
  (670, (.str (.str .anonymous "Bool") "false")),
  (838, (.str .anonymous "List")),
  (895, (.str .anonymous "Array")),
  (981, (.str .anonymous "LT")),
  (997, (.str (.str .anonymous "LT") "lt")),
  (1012, (.str (.str .anonymous "LT") "mk")),
  (1169, (.str (.str .anonymous "Nat") "le")),
  (1178, (.str (.str .anonymous "Nat") "lt")),
  (1182, (.str .anonymous "instLTNat")),
  (1247, (.str .anonymous "Fin")),
  (1266, (.str .anonymous "outParam")),
  (1400, (.str .anonymous "HPow")),
  (1423, (.str (.str .anonymous "HPow") "hPow")),
  (1534, (.str .anonymous "Pow")),
  (1555, (.str (.str .anonymous "HPow") "mk")),
  (1578, (.str (.str .anonymous "Pow") "pow")),
  (1597, (.str .anonymous "instHPow")),
  (1659, (.str .anonymous "NatPow")),
  (1675, (.str (.str .anonymous "Pow") "mk")),
  (1693, (.str (.str .anonymous "NatPow") "pow")),
  (1709, (.str .anonymous "instPowNat")),
  (1723, (.str (.str .anonymous "NatPow") "mk")),
  (1749, (.str (.str .anonymous "Nat") "rec")),
  (1800, (.str .anonymous "PUnit")),
  (1880, (.str .anonymous "PProd")),
  (1895, (.str (.str .anonymous "Nat") "below")),
  (1934, (.str (.str .anonymous "PProd") "mk")),
  (1947, (.str (.str .anonymous "PUnit") "unit")),
  (1982, (.str (.str (.str .anonymous "Nat") "brecOn") "go")),
  (1995, (.str (.str .anonymous "Nat") "brecOn")),
  (2028, (.str .anonymous "Unit")),
  (2105, (.str .anonymous "OfNat")),
  (2123, (.str (.str .anonymous "OfNat") "ofNat")),
  (2143, (.str (.str .anonymous "OfNat") "mk")),
  (2153, (.str .anonymous "instOfNatNat")),
  (2202, (.str (.str .anonymous "Nat") "casesOn")),
  (2215, (.str (.str .anonymous "Unit") "unit")),
  (2227, (.str (.str (.str .anonymous "Nat") "pow") "match_1")),
  (2318, (.str (.str (.str .anonymous "Nat") "mul") "match_1")),
  (2362, (.str (.str (.str .anonymous "Nat") "add") "match_1")),
  (2391, (.str (.str (.str .anonymous "Nat") "add") "_f")),
  (2399, (.str (.str .anonymous "Nat") "add")),
  (2415, (.str (.str (.str .anonymous "Nat") "mul") "_f")),
  (2423, (.str (.str .anonymous "Nat") "mul")),
  (2438, (.str (.str (.str .anonymous "Nat") "pow") "_f")),
  (2446, (.str (.str .anonymous "Nat") "pow")),
  (2450, (.str .anonymous "instNatPowNat")),
  (2511, (.str .anonymous "BitVec")),
  (2557, (.str .anonymous "UInt8")),
  (2592, (.str .anonymous "ByteArray")),
  (2657, (.str .anonymous "UInt32")),
  (2768, (.str .anonymous "Or")),
  (2845, (.str .anonymous "And")),
  (2868, (.str (.str .anonymous "Nat") "isValidChar")),
  (2898, (.str (.str .anonymous "Fin") "val")),
  (2914, (.str (.str .anonymous "BitVec") "toFin")),
  (2924, (.str (.str .anonymous "BitVec") "toNat")),
  (2939, (.str (.str .anonymous "UInt32") "toBitVec")),
  (2946, (.str (.str .anonymous "UInt32") "toNat")),
  (2953, (.str (.str .anonymous "UInt32") "isValidChar")),
  (2997, (.str .anonymous "Char")),
  (3072, (.str .anonymous "Eq")),
  (3121, (.str (.str .anonymous "List") "rec")),
  (3155, (.str (.str .anonymous "List") "below")),
  (3204, (.str (.str .anonymous "List") "nil")),
  (3238, (.str (.str .anonymous "List") "cons")),
  (3277, (.str (.str (.str .anonymous "List") "brecOn") "go")),
  (3293, (.str (.str .anonymous "List") "brecOn")),
  (3408, (.str (.str .anonymous "List") "casesOn")),
  (3434, (.str (.str (.str .anonymous "List") "toByteArray") "match_1")),
  (3469, (.str (.str .anonymous "ByteArray") "mk")),
  (3501, (.str (.str .anonymous "ByteArray") "rec")),
  (3513, (.str (.str .anonymous "ByteArray") "casesOn")),
  (3531, (.str (.str (.str .anonymous "ByteArray") "push") "match_1")),
  (3555, (.str (.str .anonymous "Array") "mk")),
  (3672, (.str (.str (.str .anonymous "List") "concat") "match_1")),
  (3749, (.str (.str (.str .anonymous "List") "concat") "_f")),
  (3760, (.str (.str .anonymous "List") "concat")),
  (3776, (.str (.str .anonymous "Array") "toList")),
  (3790, (.str (.str .anonymous "Array") "push")),
  (3805, (.str (.str .anonymous "ByteArray") "push")),
  (3823, (.str (.str (.str (.str .anonymous "List") "toByteArray") "loop") "_f")),
  (3831, (.str (.str (.str .anonymous "List") "toByteArray") "loop")),
  (3866, (.str (.str .anonymous "Array") "emptyWithCapacity")),
  (3874, (.str (.str .anonymous "Array") "empty")),
  (3881, (.str (.str .anonymous "ByteArray") "emptyWithCapacity")),
  (3886, (.str (.str .anonymous "ByteArray") "empty")),
  (3891, (.str (.str .anonymous "List") "toByteArray")),
  (3991, (.str (.str (.str .anonymous "List") "flatten") "match_1")),
  (4087, (.str (.str (.str .anonymous "List") "append") "match_1")),
  (4136, (.str (.str (.str .anonymous "List") "append") "_f")),
  (4147, (.str (.str .anonymous "List") "append")),
  (4165, (.str (.str (.str .anonymous "List") "flatten") "_f")),
  (4173, (.str (.str .anonymous "List") "flatten")),
  (4262, (.str (.str .anonymous "instDecidableEqList") "match_1")),
  (4315, (.str (.str (.str .anonymous "List") "map") "_f")),
  (4329, (.str (.str .anonymous "List") "map")),
  (4345, (.str (.str .anonymous "List") "flatMap")),
  (4369, (.str (.str .anonymous "Char") "val")),
  (4387, (.str .anonymous "Bool")),
  (4444, (.str (.str .anonymous "Bool") "rec")),
  (4459, (.str (.str .anonymous "Bool") "casesOn")),
  (4477, (.str (.str (.str .anonymous "Bool") "Reflects") "match_1")),
  (4514, (.str .anonymous "False")),
  (4519, (.str .anonymous "Not")),
  (4531, (.str (.str .anonymous "Bool") "Reflects")),
  (4580, (.str .anonymous "Decidable")),
  (4625, (.str (.str .anonymous "Decidable") "decide")),
  (4652, (.str (.str .anonymous "Decidable") "reflects_decide")),
  (4665, (.str .anonymous "dite")),
  (4687, (.str .anonymous "ite")),
  (4719, (.str .anonymous "LE")),
  (4733, (.str (.str .anonymous "LE") "le")),
  (4747, (.str (.str .anonymous "LE") "mk")),
  (4754, (.str .anonymous "instLENat")),
  (4779, (.str (.str .anonymous "Decidable") "intro")),
  (4868, (.str (.str (.str .anonymous "Nat") "ble") "match_1")),
  (4906, (.str (.str (.str .anonymous "Nat") "ble") "_f")),
  (4914, (.str (.str .anonymous "Nat") "ble")),
  (4932, (.str (.str (.str .anonymous "Nat") "decLe") "_proof_1")),
  (4942, (.str (.str .anonymous "Nat") "decLe")),
  (4955, (.str (.str .anonymous "UInt8") "ofBitVec")),
  (4965, (.str (.str .anonymous "BitVec") "ofFin")),
  (4986, (.str (.str .anonymous "Fin") "mk")),
  (5019, (.str .anonymous "HMod")),
  (5041, (.str (.str .anonymous "HMod") "hMod")),
  (5101, (.str .anonymous "Mod")),
  (5120, (.str (.str .anonymous "HMod") "mk")),
  (5140, (.str (.str .anonymous "Mod") "mod")),
  (5156, (.str .anonymous "instHMod")),
  (5170, (.str (.str .anonymous "Mod") "mk")),
  (5215, (.str .anonymous "namedPattern")),
  (5253, (.str (.str .anonymous "Eq") "refl")),
  (5270, (.str (.str (.str .anonymous "Nat") "mod") "match_1")),
  (5319, (.str (.str .anonymous "Nat") "decLt")),
  (5410, (.str (.str .anonymous "False") "rec")),
  (5420, (.str (.str .anonymous "False") "elim")),
  (5444, (.str (.str (.str .anonymous "Nat") "le") "refl")),
  (5457, (.str (.str (.str .anonymous "Nat") "le") "step")),
  (5481, (.str (.str (.str .anonymous "Nat") "le") "rec")),
  (5513, (.str (.str (.str .anonymous "Nat") "le") "casesOn")),
  (5610, (.str .anonymous "HEq")),
  (5710, (.str .anonymous "True")),
  (5799, (.str (.str (.str .anonymous "Nat") "beq") "match_1")),
  (5824, (.str (.str (.str .anonymous "Nat") "beq") "_f")),
  (5832, (.str (.str .anonymous "Nat") "beq")),
  (5845, (.str .anonymous "noConfusion_of_Nat")),
  (5867, (.str (.str .anonymous "Nat") "ctorIdx")),
  (5908, (.str (.str .anonymous "HEq") "refl")),
  (5933, (.str (.str (.str (.str .anonymous "Nat") "div") "go") "match_1")),
  (5994, (.str .anonymous "HSub")),
  (6016, (.str (.str .anonymous "HSub") "hSub")),
  (6054, (.str .anonymous "Sub")),
  (6071, (.str (.str .anonymous "HSub") "mk")),
  (6091, (.str (.str .anonymous "Sub") "sub")),
  (6107, (.str .anonymous "instHSub")),
  (6121, (.str (.str .anonymous "Sub") "mk")),
  (6151, (.str (.str .anonymous "Nat") "pred")),
  (6165, (.str (.str (.str .anonymous "Nat") "sub") "_f")),
  (6173, (.str (.str .anonymous "Nat") "sub")),
  (6177, (.str .anonymous "instSubNat")),
  (6227, (.str .anonymous "HAdd")),
  (6249, (.str (.str .anonymous "HAdd") "hAdd")),
  (6287, (.str .anonymous "Add")),
  (6304, (.str (.str .anonymous "HAdd") "mk")),
  (6323, (.str (.str .anonymous "Add") "add")),
  (6339, (.str .anonymous "instHAdd")),
  (6353, (.str (.str .anonymous "Add") "mk")),
  (6360, (.str .anonymous "instAddNat")),
  (6381, (.str (.str .anonymous "Nat") "div_rec_fuel_lemma")),
  (6416, (.str (.str (.str (.str .anonymous "Nat") "modCore") "go") "_f")),
  (6433, (.str (.str (.str .anonymous "Nat") "modCore") "go")),
  (6451, (.str (.str .anonymous "Nat") "lt_succ_self")),
  (6466, (.str (.str .anonymous "Nat") "modCore")),
  (6483, (.str (.str .anonymous "Nat") "mod")),
  (6487, (.str (.str .anonymous "Nat") "instMod")),
  (6510, (.str (.str .anonymous "Nat") "mod_lt")),
  (6523, (.str (.str (.str .anonymous "Fin") "Internal") "ofNat")),
  (6534, (.str (.str (.str .anonymous "BitVec") "ofNat") "_proof_1")),
  (6545, (.str (.str .anonymous "BitVec") "ofNat")),
  (6554, (.str (.str .anonymous "UInt8") "ofNat")),
  (6602, (.str .anonymous "HDiv")),
  (6624, (.str (.str .anonymous "HDiv") "hDiv")),
  (6662, (.str .anonymous "Div")),
  (6679, (.str (.str .anonymous "HDiv") "mk")),
  (6698, (.str (.str .anonymous "Div") "div")),
  (6714, (.str .anonymous "instHDiv")),
  (6728, (.str (.str .anonymous "Div") "mk")),
  (6761, (.str (.str (.str (.str .anonymous "Nat") "div") "go") "_f")),
  (6778, (.str (.str (.str .anonymous "Nat") "div") "go")),
  (6798, (.str (.str .anonymous "Nat") "div")),
  (6802, (.str (.str .anonymous "Nat") "instDiv")),
  (6927, (.str (.str .anonymous "String") "utf8EncodeChar")),
  (6935, (.str (.str .anonymous "List") "utf8Encode")),
  (6991, (.str (.str .anonymous "ByteArray") "IsValidUTF8")),
  (7031, (.str .anonymous "String")),
  (7039, (.str (.str .anonymous "String") "ofByteArray")),
  (7050, (.str (.str (.str .anonymous "String") "ofList") "_proof_1")),
  (7057, (.str (.str .anonymous "String") "ofList")),
  (7102, (.str (.str .anonymous "Bool") "or")),
  (7125, (.str (.str .anonymous "instDecidableOr") "_proof_1")),
  (7141, (.str .anonymous "instDecidableOr")),
  (7181, (.str (.str .anonymous "Bool") "and")),
  (7200, (.str (.str .anonymous "instDecidableAnd") "_proof_1")),
  (7216, (.str .anonymous "instDecidableAnd")),
  (7243, (.str (.str .anonymous "Char") "mk")),
  (7247, (.str (.str .anonymous "UInt32") "ofBitVec")),
  (7274, (.str (.str .anonymous "BitVec") "ofNatLT")),
  (7295, (.str (.str .anonymous "UInt32") "size")),
  (7317, (.str (.num (.str (.str (.str .anonymous "_private") "Init") "Prelude") 0) "isValidChar_UInt32")),
  (7323, (.str (.str (.str .anonymous "Char") "ofNatAux") "_private_1")),
  (7337, (.str (.str .anonymous "Char") "ofNatAux")),
  (7356, (.str (.str (.str .anonymous "Char") "ofNat") "_proof_1")),
  (7377, (.str (.str (.str .anonymous "Char") "ofNat") "_proof_2")),
  (7384, (.str (.str .anonymous "Char") "ofNat")),
  (7394, (.str .anonymous "eagerReduce")),
  (7458, (.str .anonymous "PSigma")),
  (7501, (.str .anonymous "InvImage")),
  (7580, (.str (.str (.str (.str (.str .anonymous "WellFounded") "Nat") "fix") "go") "_proof_1")),
  (7644, (.str (.str (.str (.str .anonymous "WellFounded") "Nat") "fix") "_proof_1")),
  (7678, (.str (.str (.str (.str .anonymous "WellFounded") "Nat") "fix") "go")),
  (7716, (.str .anonymous "DecidableEq")),
  (7769, (.str (.str (.str (.str .anonymous "Bool") "Internal") "and") "match_1")),
  (7787, (.str (.str .anonymous "Bool") "not")),
  (7799, (.str (.str .anonymous "Bool") "beq")),
  (7816, (.str (.str (.str .anonymous "Bool") "decEq") "_proof_1")),
  (7826, (.str (.str .anonymous "Bool") "decEq")),
  (7829, (.str .anonymous "instDecidableEqBool")),
  (7842, (.str (.str (.str .anonymous "WellFounded") "Nat") "eager")),
  (7864, (.str (.str (.str (.str .anonymous "WellFounded") "Nat") "fix") "_proof_2")),
  (7879, (.str (.str (.str .anonymous "WellFounded") "Nat") "fix")),
  (7904, (.str (.str .anonymous "PSigma") "mk")),
  (7928, (.str (.str .anonymous "PSigma") "rec")),
  (7948, (.str (.str .anonymous "PSigma") "casesOn")),
  (8041, (.str (.str (.str .anonymous "Nat") "decEq") "_proof_1")),
  (8051, (.str (.str .anonymous "Nat") "decEq")),
  (8054, (.str .anonymous "instDecidableEqNat")),
  (8102, (.str (.str (.str (.str (.num (.str (.str (.str (.str (.str .anonymous "_private") "Init") "Data") "Nat") "Gcd") 0) "Nat") "gcd") "_unary") "_proof_1")),
  (8123, (.str (.str (.str .anonymous "Nat") "gcd") "_unary")),
  (8133, (.str (.str .anonymous "Nat") "gcd")),
  (8243, (.str (.str (.str (.str (.num (.str (.str (.str (.str (.str (.str .anonymous "_private") "Init") "Data") "Nat") "Bitwise") "Basic") 0) "Nat") "bitwise") "_unary") "_proof_1")),
  (8316, (.str (.str (.str .anonymous "Nat") "bitwise") "_unary")),
  (8326, (.str (.str .anonymous "Nat") "bitwise")),
  (8331, (.str (.str .anonymous "Nat") "land")),
  (8337, (.str (.str .anonymous "Nat") "lor")),
  (8393, (.str .anonymous "BEq")),
  (8410, (.str (.str .anonymous "BEq") "beq")),
  (8426, (.str .anonymous "bne")),
  (8447, (.str (.str .anonymous "BEq") "mk")),
  (8468, (.str .anonymous "instBEqOfDecidableEq")),
  (8477, (.str (.str .anonymous "Nat") "xor")),
  (8490, (.str (.str (.str .anonymous "Nat") "shiftLeft") "match_1")),
  (8529, (.str .anonymous "HMul")),
  (8551, (.str (.str .anonymous "HMul") "hMul")),
  (8587, (.str .anonymous "Mul")),
  (8604, (.str (.str .anonymous "HMul") "mk")),
  (8623, (.str (.str .anonymous "Mul") "mul")),
  (8639, (.str .anonymous "instHMul")),
  (8653, (.str (.str .anonymous "Mul") "mk")),
  (8660, (.str .anonymous "instMulNat")),
  (8679, (.str (.str (.str .anonymous "Nat") "shiftLeft") "_f")),
  (8687, (.str (.str .anonymous "Nat") "shiftLeft")),
  (8708, (.str (.str (.str .anonymous "Nat") "shiftRight") "_f")),
  (8716, (.str (.str .anonymous "Nat") "shiftRight")),
  (8722, (.str .anonymous "Quot")),
  (8725, (.str (.str .anonymous "Quot") "mk")),
  (8729, (.str (.str .anonymous "Quot") "lift")),
  (8733, (.str (.str .anonymous "Quot") "ind")),
  (8764, (.str (.str .anonymous "Quot") "sound")),
  (8774, (.str .anonymous "optParam")),
  (9656, (.str .anonymous "semiOutParam"))]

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
    e.1 == 9650 || e.1 == 9640 || decide (e ∈ closure)) = true := by
  decide +kernel

end VLean.EndToEnd.ReservedPoints
