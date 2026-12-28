import Proof.K.Nested.Substitution.Simplify

/-! Bus 212 in the exported K nested level group (AIR 241, selectors 40–64).
The splits authenticate the fuel, encoded offset, and the comparison guards. -/

set_option autoImplicit false
namespace VLean.K.Nested.Leq
open Swirl LevelMax
open LevelNorm (on eq need)
open Judgment.Normal (tagTests)
open Substitution (clearTest)
local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit

def prev : Swirl.Expr := .add (k (-1)) (c 121)
def diffPred : Swirl.Expr := .add (k (-1)) (c 118)
def diffSucc : Swirl.Expr := .add (k 1) (c 118)
def diffUpper : Swirl.Expr := .add (k 2097151) (.mul (c 118) (k (-1)))
def diffNeg : Swirl.Expr := .add (k 1048575) (.mul (c 118) (k (-1)))
def diffNonneg : Swirl.Expr := .add (k (-1048576)) (c 118)

def splitAt (gate value : Swirl.Expr) (lo : Nat) : Split := ⟨gate, value, lo, lo + 1⟩
def selectGate (sel bit : Nat) : Swirl.Expr := .mul (c sel) (c bit)

def comparisonMember (sel : Nat) (msg : List Swirl.Expr) (zeros : List Swirl.Expr)
    (requests : List Interaction) (splits : List Split) : Member :=
  ⟨241, true, sel, sel + 286, msg, zeros, requests, splits⟩

def fuelZero := comparisonMember 40 [k 0, c 121, c 128, c 118, k 0] [] [] []

def positive (sel : Nat) (right : Nat) (res : Swirl.Expr) (lo : Nat)
    (zeros : List Swirl.Expr) (requests : List Interaction := []) (splits : List Split := []) : Member :=
  comparisonMember sel [c 121, c 124, c right, c 118, res] zeros
    ([levelRecord (c sel) 124, levelRecord (c sel) right] ++ requests)
    ([splitAt (c sel) (c 118) 119, splitAt (c sel) diffUpper (lo + 2),
      splitAt (c sel) prev (lo + 4)] ++ splits)

def leqRead (sel l r : Nat) (res : Swirl.Expr) (diff : Swirl.Expr := c 118) : Interaction :=
  need sel 212 [prev, c l, c r, diff, res]

def zeroTrue := positive 41 131 (k 2) 138 [on 41 (c 125)] [] [splitAt (c 41) diffNonneg 144]
def zeroFalse := positive 42 131 (k 1) 138 [on 42 (c 132)] [] [splitAt (c 42) diffNeg 144]

def paramParam := positive 43 131 (c 138) 141
  ([eq 43 125 (k 1), eq 43 132 (k 1)] ++ tagTests 43 (.add (c 126) (.mul (c 133) (k (-1)))) 147 148 ++
    [on 43 (.mul (c 149) (.add (k (-1)) (c 149))), eq 43 149 (c 150),
      on 43 (.sub (.mul (c 147) (.add (k 1) (.mul (c 149) (k (-1))))) (c 155)),
      eq 43 138 (.add (k 1) (c 155))])
  [] [splitAt (selectGate 43 150) diffNeg 151,
    splitAt (.mul (c 43) (.add (k 1) (.mul (c 150) (k (-1))))) diffNonneg 153]

def paramZero := positive 44 131 (k 1) 138 [eq 44 125 (k 1), on 44 (c 132)] []
  [splitAt (c 44) diffNonneg 144]

def zeroParam := positive 45 131 (c 138) 141
  ([on 45 (c 125), eq 45 132 (k 1), on 45 (.mul (c 149) (.add (k (-1)) (c 149))),
    eq 45 149 (c 150), eq 45 138 (.add (k 2) (.mul (c 149) (k (-1))))])
  [] [splitAt (c 45) diffNeg 147,
    splitAt (.mul (c 45) (.add (k 1) (.mul (c 150) (k (-1))))) diffNonneg 153]

def zeroGuard (sel tag bit gate : Nat) : List Swirl.Expr :=
  tagTests sel (c tag) bit (bit + 1) ++ [eq sel bit (c gate)]

def succLeft := positive 46 131 (c 138) 141
  ([eq 46 125 (k 2)] ++ zeroGuard 46 132 147 149)
  [leqRead 46 126 131 (c 138) diffPred] [splitAt (selectGate 46 149) diffNonneg 150, splitAt (c 46) diffPred 141]

def succRight := positive 47 131 (c 138) 141
  (clearTest 47 (.add (k (-2)) (c 125)) 147 148 ++ zeroGuard 47 125 149 151 ++ [eq 47 132 (k 2)])
  [leqRead 47 124 133 (c 138) diffSucc] [splitAt (selectGate 47 151) diffNeg 152]

def maxLeft (sel lo test : Nat) (res initial : Swirl.Expr) (more : List Interaction := []) :=
  positive sel 131 res lo
    ([eq sel 125 (k 3)] ++ clearTest sel (.add (k (-2)) (c 132)) test (test + 1) ++
      zeroGuard sel 132 (test + 2) (test + 4))
    (leqRead sel 126 131 initial :: more) [splitAt (selectGate sel (test + 4)) diffNonneg (test + 5)]

def maxLeftTrue := maxLeft 48 141 147 (c 138) (k 2) [leqRead 48 127 131 (c 138)]
def maxLeftFalse := maxLeft 49 138 144 (k 1) (k 1)
def maxLeftNone := maxLeft 50 138 144 (k 0) (k 0)

def maxRight (sel lo : Nat) (param : Bool) (res initial : Swirl.Expr) (more : List Interaction := []) :=
  positive sel 131 res lo
    ([if param then eq sel 125 (k 1) else on sel (c 125), eq sel 132 (k 3)])
    (leqRead sel 124 133 initial :: more)
    (if param then [] else [splitAt (c sel) diffNeg (lo + 6)])

def paramMaxTrue := maxRight 51 138 true (k 2) (k 2)
def paramMaxFalse := maxRight 52 141 true (c 138) (k 1) [leqRead 52 124 134 (c 138)]
def paramMaxNone := maxRight 53 138 true (k 0) (k 0)
def zeroMaxTrue := maxRight 54 138 false (k 2) (k 2)
def zeroMaxFalse := maxRight 55 141 false (c 138) (k 1) [leqRead 55 124 134 (c 138)]
def zeroMaxNone := maxRight 56 138 false (k 0) (k 0)

def imaxEq := positive 57 131 (k 2) 138
  [eq 57 125 (k 4), eq 57 132 (k 4), eq 57 133 (c 126), eq 57 134 (c 127)] []
  [splitAt (c 57) diffNonneg 144]

def gatedTestZeros (sel gate kind bit prod : Nat) (tag : F) : List Swirl.Expr :=
  let active := selectGate sel gate
  let delta := .add (k (-tag)) (c kind)
  [.mul active (c prod), .mul active (.sub (c (prod + 1)) (.add (k 1) (.mul (c bit) (k (-1))))),
    on sel (.sub (.mul (c gate) (c bit)) (c (bit + 2))),
    on sel (.sub (.mul delta (c bit)) (c prod)),
    on sel (.sub (.mul delta (c (bit + 1))) (c (prod + 1)))]

/-- The five outer kind tests, and three tests on the right child of an imax.
The registers 404–415 hold products for the gated child tests. -/
def shapeZeros (sel kind base products : Nat) : List Swirl.Expr :=
  tagTests sel (c kind) base (base + 1) ++
  tagTests sel (.add (k (-1)) (c kind)) (base + 2) (base + 3) ++
  tagTests sel (.add (k (-2)) (c kind)) (base + 4) (base + 5) ++
  tagTests sel (.add (k (-3)) (c kind)) (base + 6) (base + 7) ++
  tagTests sel (.add (k (-4)) (c kind)) (base + 8) (base + 9) ++
  [eq sel (base + 8) (c (base + 10))] ++
  gatedTestZeros sel (base + 10) (base + 11) (base + 17) products 1 ++
  gatedTestZeros sel (base + 10) (base + 11) (base + 20) (products + 2) 4 ++
  gatedTestZeros sel (base + 10) (base + 11) (base + 23) (products + 4) 3

def shapeRead (sel child base : Nat) : Interaction :=
  ⟨4, c child :: (List.range' (base + 11) 6).map c, selectGate sel (base + 10), 1⟩

def anyRight (base : Nat) : Swirl.Expr :=
  .add (.add (c (base + 19)) (c (base + 22))) (c (base + 25))

def imaxGuards (sel left right witness : Nat) : List Swirl.Expr :=
  let w := right + 33
  [on sel (c (left + 4)), on sel (c (left + 6)), on sel (c (right + 4)),
    on sel (.sub (.mul (.add (c left) (c (left + 2))) (.add (k 1) (.mul (c (right + 8)) (k (-1)))))
      (c (right + 26))), on sel (c (right + 26)),
    eq sel left (c (right + 27)), eq sel right (c (right + 30)),
    on sel (.sub (.mul (c (left + 8)) (c (right + 8))) (c (right + 33)))] ++
  tagTests sel (.add (k (-1)) (c witness)) (w + 1) (w + 2) ++
  [eq sel (w + 1) (c (w + 3))] ++
  tagTests sel (.add (k (-2)) (c witness)) (w + 4) (w + 5) ++
  [eq sel (w + 4) (c (w + 6))] ++
  tagTests sel (.add (k (-3)) (c witness)) (w + 7) (w + 8) ++
  [eq sel (w + 7) (c (w + 9))] ++
  [on sel (.sub (.add (.add (c (w + 3)) (c (w + 6))) (c (w + 9))) (c w))]

def imaxMember (sel right lo : Nat) (res : Swirl.Expr)
    (zeros : List Swirl.Expr) (requests : List Interaction) : Member :=
  let leftBase := lo + 6
  let rightBase := leftBase + 26
  positive sel right res lo
    (shapeZeros sel 125 leftBase 404 ++ shapeZeros sel (right + 1) rightBase 410 ++
      imaxGuards sel leftBase rightBase (lo - 3) ++ zeros)
    ([shapeRead sel 127 leftBase, shapeRead sel (right + 3) rightBase,
      ⟨217, [c 126, c (right + 2)], selectGate sel (rightBase + 36), 1⟩,
      ⟨217, [c 127, c (right + 3)], selectGate sel (rightBase + 39), 1⟩] ++ requests)
    [splitAt (selectGate sel (rightBase + 27)) diffNeg (rightBase + 28),
      splitAt (selectGate sel (rightBase + 30)) diffNonneg (rightBase + 31),
      splitAt (selectGate sel (rightBase + 42)) diffNeg (rightBase + 43)]

def imaxParamLeft := imaxMember 58 131 144 (c 138) [eq 58 169 (k 1)]
  [⟨4, c 127 :: (List.range' 221 6).map c, c 58, 1⟩,
    need 58 220 [prev, c 222, c 124, c 131, c 118, c 138]]
def imaxParamRight := imaxMember 59 131 144 (c 138) [on 59 (c 169), eq 59 195 (k 1)]
  [⟨4, c 134 :: (List.range' 221 6).map c, c 59, 1⟩,
    need 59 220 [prev, c 222, c 124, c 131, c 118, c 138]]

def expansion (sel root tag initial second a b x y : Nat) : List Swirl.Expr :=
  [eq sel (root + 1) (k 3), eq sel (initial + 1) (k 4), eq sel (initial + 2) (c a),
    eq sel (initial + 3) (c b), eq sel (second + 1) (k 4), eq sel (second + 2) (c x),
    eq sel (second + 3) (c y), eq sel tag (k 1)]

def expandedRecords (sel root child childFields initial second : Nat) : List Interaction :=
  [levelRecord (c sel) root, ⟨4, c child :: (List.range' childFields 6).map c, c sel, 1⟩,
    ⟨4, c (root + 2) :: (List.range' (initial + 1) 6).map c, c sel, 1⟩,
    ⟨4, c (root + 3) :: (List.range' (second + 1) 6).map c, c sel, 1⟩]

def imaxIMaxLeft := imaxMember 60 138 151 (c 145)
  (on 60 (c 202) :: expansion 60 131 179 233 239 126 230 229 230)
  (expandedRecords 60 131 127 228 233 239 ++ [leqRead 60 131 138 (c 145)])
def imaxMaxLeft := imaxMember 61 145 158 (c 152)
  (on 61 (c 209) :: expansion 61 131 189 240 246 126 236 126 237)
  (expandedRecords 61 131 127 235 240 246 ++
    [levelRecord (c 61) 138, need 61 211 [c 131, c 138], leqRead 61 138 145 (c 152)])
def imaxIMaxRight := imaxMember 62 131 151 (c 145)
  (on 62 (anyRight 157) :: expansion 62 138 205 233 239 133 230 229 230)
  (expandedRecords 62 138 134 228 233 239 ++ [leqRead 62 124 138 (c 145)])
def imaxMaxRight := imaxMember 63 145 158 (c 152)
  (on 63 (anyRight 164) :: expansion 63 131 215 240 246 147 236 147 237)
  (expandedRecords 63 131 148 235 240 246 ++
    [levelRecord (c 63) 138, need 63 211 [c 131, c 138], leqRead 63 124 138 (c 152)])
def imaxNone := imaxMember 64 131 141 (k 0) [on 64 (anyRight 147), on 64 (anyRight 173)] []

def members : List Member :=
  [fuelZero, zeroTrue, zeroFalse, paramParam, paramZero, zeroParam, succLeft, succRight,
    maxLeftTrue, maxLeftFalse, maxLeftNone, paramMaxTrue, paramMaxFalse, paramMaxNone,
    zeroMaxTrue, zeroMaxFalse, zeroMaxNone, imaxEq, imaxParamLeft, imaxParamRight,
    imaxIMaxLeft, imaxMaxLeft, imaxIMaxRight, imaxMaxRight, imaxNone]

def checkClLeq (key : OracleCircuit) : Bool := checkBus key 212 members

end VLean.K.Nested.Leq
