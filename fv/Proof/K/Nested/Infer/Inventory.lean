import Proof.K.Nested.Tele.Rows

/-! Selected provider layouts for the three inference buses in
`crates/vlean-circuit/src/rule/nested_public/infer.rs`.
The member indices are those in the exported candidate circuit. -/

set_option autoImplicit false
namespace VLean.K.Nested.Infer
open Swirl
open LevelNorm (Member Split on eq need natural level array)
open Apps (exprRecord arrayRecord)

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit

def bundleZeros (sel ps low high : Nat) : List Swirl.Expr :=
  [on sel (.mul (c ps) (.add (k (-1)) (c ps))),
   on sel (.sub (.add (k 1) (.mul (c ps) (k (-1)))) (c low)),
   on sel (.sub (c ps) (c high))]

def bundleSplits (sel b low high lo : Nat) : List Split :=
  [⟨.mul (c sel) (c low), .add (k 2) (.mul (c b) (k (-1))), lo, lo + 1⟩,
   ⟨.mul (c sel) (c high), .add (k (-3)) (c b), lo + 2, lo + 3⟩,
   ⟨.mul (c sel) (c high), .add (k 4) (.mul (c b) (k (-1))), lo + 4, lo + 5⟩]

private def member (air selector mult bus : Nat) (message : List Swirl.Expr)
    (zeros : List Swirl.Expr) (reads : List Interaction) (splits : List Split) : Member :=
  { air, selector, mult, bus, message, zeros, reads, splits }

def sort := member 243 0 334 253 [c 59, c 78, c 56, c 81, c 66, c 69, c 91]
  [eq 0 70 (k 2), eq 0 71 (c 100), eq 0 85 (k 2), eq 0 86 (c 100), eq 0 92 (k 2),
   eq 0 93 (c 84)]
  [exprRecord 0 69, level 0 84, exprRecord 0 91, level 0 100]
  [natural 0 56, natural 0 66, natural 0 78, natural 0 81]

def lam := member 243 1 335 253 [c 59, c 105, c 56, c 108, c 84, c 96, c 159]
  ([on 1 (.mul (c 129) (.add (k (-1)) (c 129))),
   on 1 (.sub (.add (k 1) (.mul (c 129) (k (-1)))) (c 177)),
   on 1 (.mul (c 177) (.add (k (-1)) (c 177))), on 1 (.mul (c 178) (.add (k (-1)) (c 178))),
   eq 1 97 (k 5), eq 1 98 (c 87), eq 1 99 (c 66), eq 1 133 (k 2), eq 1 169 (k 1),
   eq 1 170 (c 84), eq 1 171 (c 87), eq 1 160 (k 6), eq 1 161 (c 87), eq 1 162 (c 75)] ++ bundleZeros 1 129 177 178)
  [exprRecord 1 96, exprRecord 1 132, exprRecord 1 159, exprRecord 1 168,
   need 1 253 [c 59, c 105, c 56, c 111, c 84, c 87, c 150],
   need 1 257 [c 59, c 105, .add (c 56) (.mul (c 129) (k (-1))), c 129, c 114, c 150, c 132],
   need 1 165 [c 66, c 168, k 0, c 120],
   need 1 253 [c 59, c 105, c 56, c 117, .add (k 1) (c 84), c 120, c 141],
   need 1 170 [c 141, c 84, k 0, c 75]]
  ([natural 1 56, natural 1 84, natural 1 105, natural 1 108, natural 1 111, natural 1 114,
   natural 1 117, natural 1 129,
   ⟨c 1, .add (.add (k (-1)) (c 108)) (.mul (c 111) (k (-1))), 185, 186⟩,
   ⟨c 1, .add (.add (k (-1)) (c 108)) (.mul (c 114) (k (-1))), 187, 188⟩,
   ⟨c 1, .add (.add (k (-1)) (c 108)) (.mul (c 117) (k (-1))), 189, 190⟩] ++ bundleSplits 1 56 177 178 179)

def letE := member 243 2 336 253 [c 59, c 87, c 56, c 90, c 75, c 78, c 153]
  ([on 2 (.mul (c 114) (.add (k (-1)) (c 114))),
   on 2 (.sub (.add (k 1) (.mul (c 114) (k (-1)))) (c 171)),
   on 2 (.mul (c 171) (.add (k (-1)) (c 171))), on 2 (.mul (c 172) (.add (k (-1)) (c 172))),
   eq 2 79 (k 7), eq 2 80 (c 126), eq 2 81 (c 162), eq 2 82 (c 66), eq 2 118 (k 2)] ++ bundleZeros 2 114 171 172)
  [exprRecord 2 78, exprRecord 2 117, need 2 253 [c 59, c 87, c 56, c 96, c 75, c 126, c 135],
   need 2 257 [c 59, c 87, .add (c 56) (.mul (c 114) (k (-1))), c 114, c 99, c 135, c 117],
   need 2 253 [c 59, c 87, c 56, c 102, c 75, c 162, c 144],
   need 2 267 [c 59, c 87, c 56, c 75, c 144, c 126], need 2 165 [c 66, c 162, k 0, c 105],
   need 2 253 [c 59, c 87, c 56, c 93, c 75, c 105, c 153]]
  ([natural 2 56, natural 2 75, natural 2 87, natural 2 90, natural 2 93, natural 2 96,
   natural 2 99, natural 2 102, natural 2 114,
   ⟨c 2, .add (.add (k (-1)) (c 90)) (.mul (c 96) (k (-1))), 179, 180⟩,
   ⟨c 2, .add (.add (k (-1)) (c 90)) (.mul (c 99) (k (-1))), 181, 182⟩,
   ⟨c 2, .add (.add (k (-1)) (c 90)) (.mul (c 102) (k (-1))), 183, 184⟩,
   ⟨c 2, .add (.add (k (-1)) (c 90)) (.mul (c 93) (k (-1))), 185, 186⟩] ++ bundleSplits 2 56 171 172 173)

def nat := member 243 3 337 253 [c 59, c 78, c 56, c 81, c 66, c 69, c 108]
  [eq 3 70 (k 9), eq 3 109 (k 3), eq 3 110 (c 84), eq 3 111 (c 117), on 3 (c 118)]
  [exprRecord 3 69, exprRecord 3 108, array 3 117, need 3 248 [c 59, c 78, k 0, c 84],
   need 3 102 [c 69]]
  [natural 3 56, natural 3 66, natural 3 78, natural 3 81]

def string := member 243 4 338 253 [c 59, c 78, c 56, c 81, c 66, c 69, c 108]
  [eq 4 70 (k 10), eq 4 109 (k 3), eq 4 110 (c 84), eq 4 111 (c 117), on 4 (c 118)]
  [exprRecord 4 69, exprRecord 4 108, array 4 117, need 4 248 [c 59, c 78, k 1, c 84]]
  [natural 4 56, natural 4 66, natural 4 78, natural 4 81]

def spineNil := member 243 5 339 254 [c 66, c 76, c 63, c 79, c 73, c 85, c 56, c 82]
  []
  [arrayRecord 5 56]
  [natural 5 63, natural 5 73, natural 5 76, natural 5 79, natural 5 82,
   ⟨c 5, .add (.mul (c 60) (k (-1))) (c 82), 94, 95⟩]

def spineCons := member 243 6 340 254 [c 75, c 103, c 72, c 106, c 91, c 136, c 65, c 115]
  [eq 6 137 (k 6), eq 6 138 (c 94), eq 6 139 (c 82)]
  [exprRecord 6 136, need 6 8 [c 65, c 115, c 56],
   need 6 253 [c 75, c 103, c 72, c 109, c 91, c 56, c 127],
   need 6 267 [c 75, c 103, c 72, c 91, c 127, c 94], need 6 165 [c 82, c 56, k 0, c 118],
   need 6 254 [c 75, c 103, c 72, c 112, c 91, c 118, c 65, .add (k 1) (c 115)]]
  [natural 6 72, natural 6 91, natural 6 103, natural 6 106, natural 6 109, natural 6 112,
   natural 6 115, ⟨c 6, .add (.add (k (-1)) (c 106)) (.mul (c 109) (k (-1))), 145, 146⟩,
   ⟨c 6, .add (.add (k (-1)) (c 106)) (.mul (c 112) (k (-1))), 147, 148⟩]

def lamsNil := member 243 36 370 419 [c 59, c 85, c 56, c 88, c 66, c 115, c 76, c 69, c 94, c 106]
  []
  [arrayRecord 36 69, need 36 166 [c 76, c 115, k 0, c 97],
   need 36 253 [c 59, c 85, c 56, c 91, c 66, c 97, c 106]]
  [natural 36 56, natural 36 66, natural 36 85, natural 36 88, natural 36 91, natural 36 94,
   ⟨c 36, .add (.add (k (-1)) (c 88)) (.mul (c 91) (k (-1))), 122, 123⟩,
   ⟨c 36, .add (.mul (c 73) (k (-1))) (c 94), 124, 125⟩]

def lams := member 243 37 371 253 [c 59, c 85, c 56, c 88, c 66, c 76, c 103]
  [on 37 (c 113)]
  [arrayRecord 37 112,
   need 37 419 [c 59, c 85, c 56, c 91, c 66, c 112, c 76, c 69, k 0, c 94],
   need 37 172 [c 69, k 0, c 66, c 94, c 103]]
  [natural 37 56, natural 37 66, natural 37 85, natural 37 88, natural 37 91,
   ⟨c 37, .add (.add (k (-1)) (c 88)) (.mul (c 91) (k (-1))), 119, 120⟩]

def fvar := member 252 9 181 253 [c 20, c 39, c 17, c 42, c 27, c 30, c 48]
  [eq 9 31 (k 1), eq 9 32 (c 45), eq 9 33 (c 48)]
  [exprRecord 9 30]
  [natural 9 17, natural 9 27, natural 9 39, natural 9 42, natural 9 45,
   ⟨c 9, .add (.add (k (-1)) (c 27)) (.mul (c 45) (k (-1))), 57, 58⟩]

def app := member 252 10 182 253 [c 29, c 75, c 26, c 78, c 45, c 57, c 120]
  ([on 10 (.mul (c 99) (.add (k (-1)) (c 99))),
   on 10 (.sub (.add (k 1) (.mul (c 99) (k (-1)))) (c 129)),
   on 10 (.mul (c 129) (.add (k (-1)) (c 129))), on 10 (.mul (c 130) (.add (k (-1)) (c 130))),
   eq 10 58 (k 4), eq 10 59 (c 66), eq 10 60 (c 17), eq 10 91 (k 6), eq 10 92 (c 48),
   eq 10 93 (c 36)] ++ bundleZeros 10 99 129 130)
  [exprRecord 10 57, exprRecord 10 90, need 10 253 [c 29, c 75, c 26, c 84, c 45, c 66, c 111],
   need 10 257 [c 29, c 75, .add (c 26) (.mul (c 99) (k (-1))), c 99, c 87, c 111, c 90],
   need 10 253 [c 29, c 75, c 26, c 81, c 45, c 17, c 102],
   need 10 267 [c 29, c 75, c 26, c 45, c 102, c 48], need 10 165 [c 36, c 17, k 0, c 120]]
  ([natural 10 26, natural 10 45, natural 10 75, natural 10 78, natural 10 81, natural 10 84,
   natural 10 87, natural 10 99,
   ⟨c 10, .add (.add (k (-1)) (c 78)) (.mul (c 84) (k (-1))), 137, 138⟩,
   ⟨c 10, .add (.add (k (-1)) (c 78)) (.mul (c 87) (k (-1))), 139, 140⟩,
   ⟨c 10, .add (.add (k (-1)) (c 78)) (.mul (c 81) (k (-1))), 141, 142⟩] ++ bundleSplits 10 26 129 130 131)

def lamsCons := member 252 12 184 419 [c 20, c 64, c 17, c 67, c 36, c 142, c 55, c 48, c 79, c 133]
  ([on 12 (.mul (c 96) (.add (k (-1)) (c 96))),
   on 12 (.sub (.add (k 1) (.mul (c 96) (k (-1)))) (c 160)),
   on 12 (.mul (c 160) (.add (k (-1)) (c 160))), on 12 (.mul (c 161) (.add (k (-1)) (c 161))),
   eq 12 56 (k 5), eq 12 57 (c 99), eq 12 58 (c 27), eq 12 116 (k 2), eq 12 150 (k 1),
   eq 12 151 (c 36), eq 12 152 (c 39), on 12 (c 90), eq 12 109 (k 1), eq 12 110 (c 89),
   eq 12 111 (c 149)] ++ bundleZeros 12 96 160 161)
  [exprRecord 12 55, arrayRecord 12 89, arrayRecord 12 108, exprRecord 12 115,
   exprRecord 12 149, need 12 166 [c 99, c 142, k 0, c 39], need 12 8 [c 48, c 79, c 39],
   need 12 253 [c 20, c 64, c 17, c 70, c 36, c 39, c 124],
   need 12 257 [c 20, c 64, .add (c 17) (.mul (c 96) (k (-1))), c 96, c 73, c 124, c 115],
   need 12 60 [c 108, c 142, c 82],
   need 12 419 [c 20, c 64, c 17, c 76, .add (k 1) (c 36), c 82, c 27, c 48, .add (k 1) (c 79), c 133]]
  ([natural 12 17, natural 12 36, natural 12 64, natural 12 67, natural 12 70, natural 12 73,
   natural 12 76, natural 12 79, natural 12 96,
   ⟨c 12, .add (.add (k (-1)) (c 67)) (.mul (c 76) (k (-1))), 158, 159⟩,
   ⟨c 12, .add (.add (k (-1)) (c 67)) (.mul (c 70) (k (-1))), 168, 169⟩,
   ⟨c 12, .add (.add (k (-1)) (c 67)) (.mul (c 73) (k (-1))), 170, 171⟩] ++ bundleSplits 12 17 160 161 162)

def const := member 253 13 196 253 [c 28, c 71, c 25, c 74, c 59, c 62, c 83]
  ([on 13 (.mul (c 80) (.add (k (-1)) (c 80))),
   on 13 (.sub (.add (k 1) (.mul (c 80) (k (-1)))) (c 107)),
   on 13 (.mul (c 107) (.add (k (-1)) (c 107))), on 13 (.mul (c 108) (.add (k (-1)) (c 108))),
   eq 13 63 (k 3), eq 13 64 (c 35), eq 13 65 (c 101), eq 13 105 (c 22)] ++ bundleZeros 13 80 107 108)
  [exprRecord 13 62, array 13 101, need 13 240 [c 28, c 71, c 77, c 35, c 22, c 92],
   need 13 174 [c 92, c 101, c 83]]
  ([natural 13 22, natural 13 25, natural 13 59, natural 13 71, natural 13 74, natural 13 77,
   natural 13 80,
   ⟨c 13, .add (.add (c 25) (.mul (c 77) (k (-1)))) (.mul (c 80) (k (-1))), 115, 116⟩] ++ bundleSplits 13 25 107 108 109)

def pi := member 253 14 197 253 [c 25, c 62, c 22, c 65, c 41, c 53, c 135]
  ([on 14 (.mul (c 96) (.add (k (-1)) (c 96))),
   on 14 (.sub (.add (k 1) (.mul (c 96) (k (-1)))) (c 167)),
   on 14 (.mul (c 167) (.add (k (-1)) (c 167))), on 14 (.mul (c 168) (.add (k (-1)) (c 168))),
   eq 14 54 (k 6), eq 14 55 (c 44), eq 14 56 (c 32), eq 14 100 (k 2), eq 14 101 (c 144),
   eq 14 159 (k 1), eq 14 160 (c 41), eq 14 161 (c 44), eq 14 109 (k 2), eq 14 110 (c 151),
   eq 14 81 (k 4), eq 14 82 (c 144), eq 14 83 (c 151), eq 14 136 (k 2), eq 14 137 (c 80)] ++ bundleZeros 14 96 167 168)
  [exprRecord 14 53, level 14 80, exprRecord 14 99, exprRecord 14 108, exprRecord 14 135,
   exprRecord 14 158, need 14 253 [c 25, c 62, c 22, c 68, c 41, c 44, c 117],
   need 14 257 [c 25, c 62, .add (c 22) (.mul (c 96) (k (-1))), c 96, c 71, c 117, c 99],
   need 14 165 [c 32, c 158, k 0, c 87],
   need 14 253 [c 25, c 62, c 22, c 74, .add (k 1) (c 41), c 87, c 126],
   need 14 257 [c 25, c 62, .add (c 22) (.mul (c 96) (k (-1))), c 96, c 77, c 126, c 108]]
  ([natural 14 22, natural 14 41, natural 14 62, natural 14 65, natural 14 68, natural 14 71,
   natural 14 74, natural 14 77, natural 14 96,
   ⟨c 14, .add (.add (k (-1)) (c 65)) (.mul (c 68) (k (-1))), 175, 176⟩,
   ⟨c 14, .add (.add (k (-1)) (c 65)) (.mul (c 71) (k (-1))), 177, 178⟩,
   ⟨c 14, .add (.add (k (-1)) (c 65)) (.mul (c 74) (k (-1))), 179, 180⟩,
   ⟨c 14, .add (.add (k (-1)) (c 65)) (.mul (c 77) (k (-1))), 181, 182⟩] ++ bundleSplits 14 22 167 168 169)

def inferMembers : List Member := [sort, fvar, const, app, pi, lam, letE, nat, string, lams]
def lamsMembers : List Member := [lamsNil, lamsCons]
def spineMembers : List Member := [spineNil, spineCons]

def checkInfer (key : OracleCircuit) : Bool := Judgment.Normal.checkBus key 253 inferMembers
def checkLams (key : OracleCircuit) : Bool := Judgment.Normal.checkBus key 419 lamsMembers
def checkSpine (key : OracleCircuit) : Bool := Judgment.Normal.checkBus key 254 spineMembers

def checkInventory (key : OracleCircuit) : Bool :=
  checkInfer key && checkLams key && checkSpine key

end VLean.K.Nested.Infer
