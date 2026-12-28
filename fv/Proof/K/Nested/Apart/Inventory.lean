import Proof.K.Nested.Replace.Inventory

/-! Provider layouts of the 33 rules in
`crates/vlean-circuit/src/rule/nested_public/apart.rs`. All rules share AIR 241
of the exported candidate circuit. The selector of a rule is stated here and its
multiplicity column is `286 + selector`. -/

set_option autoImplicit false
namespace VLean.K.Nested.Apart
open Swirl
open LevelNorm (Member Split on eq need natural level array)
open Apps (exprRecord arrayRecord)
open Replace (reject)

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit
local infixl:65 " +ₑ " => Swirl.Expr.add
local infixl:65 " -ₑ " => Swirl.Expr.sub
local infixl:70 " *ₑ " => Swirl.Expr.mul

private def member (selector bus : Nat) (message : List Swirl.Expr) (zeros : List Swirl.Expr)
    (reads : List Interaction) (splits : List Split) : Member :=
  { selector, bus, message, zeros, reads, splits, air := 241, mult := 286 + selector }

def keyLv := member 85 324 [c 118, c 135, c 125, c 196, c 128]
    []
    [arrayRecord 85 118, arrayRecord 85 128, exprRecord 85 138,
     need 85 7 ((List.range' 147 24).map c),
     arrayRecord 85 171, array 85 178, array 85 196,
     need 85 232 [c 118, c 135, c 125, c 147, c 178, c 171, c 193, c 190, c 184, c 187, c 138],
     need 85 215 [c 178, c 196, k 0, k 1]]
    [natural 85 125, natural 85 135, natural 85 184, natural 85 187, natural 85 190,
     natural 85 193]

def keyParams := member 86 324 [c 118, c 149, c 125, c 280, c 135]
    []
    [arrayRecord 86 118, arrayRecord 86 128, arrayRecord 86 135, level 86 142, exprRecord 86 152,
     arrayRecord 86 164, array 86 171,
     need 86 7 ((List.range' 177 24).map c),
     arrayRecord 86 201, array 86 208, arrayRecord 86 217, arrayRecord 86 233, arrayRecord 86 240,
     arrayRecord 86 247, array 86 254, arrayRecord 86 260, array 86 267, arrayRecord 86 273,
     array 86 280,
     need 86 232 [c 118, c 149, c 125, c 177, c 208, c 201, c 230, c 227, c 214, c 224, c 152],
     need 86 215 [c 208, c 280, k 0, k 2],
     need 86 223 [c 118, c 149, c 240, c 164, c 273, c 247, c 128, c 171, c 267, c 254, c 142, c 233, c 260, c 217],
     need 86 325 [c 118, c 149, c 161, c 244 +ₑ c 277, c 201, c 135, k 0]]
    [natural 86 125, natural 86 149, natural 86 161, natural 86 214, natural 86 224,
     natural 86 227, natural 86 230]

def paramsHere := member 87 325 [c 143, c 160, c 163, c 157, c 127, c 150, c 169]
    []
    [exprRecord 87 118, arrayRecord 87 127, exprRecord 87 134, arrayRecord 87 143,
     arrayRecord 87 150, need 87 8 [c 127, c 169, c 118], need 87 8 [c 150, c 169, c 134],
     need 87 326 [c 143, c 160, c 166, c 157, c 118, c 134]]
    [natural 87 157, natural 87 160, natural 87 163, natural 87 166, natural 87 169,
     ⟨c 87, ((k (-1) +ₑ c 163) +ₑ (c 166 *ₑ k (-1))), 172, 173⟩]

def paramsSkip := member 88 325 [c 143, c 160, c 163, c 157, c 127, c 150, c 169]
    []
    [exprRecord 88 118, arrayRecord 88 127, exprRecord 88 134, arrayRecord 88 143,
     arrayRecord 88 150, need 88 8 [c 127, c 169, c 118], need 88 8 [c 150, c 169, c 134],
     need 88 314 [c 143, c 160, c 118, c 134],
     need 88 325 [c 143, c 160, c 166, c 157, c 127, c 150, k 1 +ₑ c 169]]
    [natural 88 157, natural 88 160, natural 88 163, natural 88 166, natural 88 169,
     ⟨c 88, ((k (-1) +ₑ c 163) +ₑ (c 166 *ₑ k (-1))), 172, 173⟩]

def paramsShortL := member 89 325 [c 134, c 151, c 154, c 148, c 118, c 141, c 157]
    []
    [arrayRecord 89 118, exprRecord 89 125, arrayRecord 89 134, arrayRecord 89 141,
     need 89 8 [c 141, c 157, c 125]]
    [natural 89 148, natural 89 151, natural 89 154, natural 89 157,
     ⟨c 89, ((c 122 *ₑ k (-1)) +ₑ c 157), 160, 161⟩]

def paramsShortR := member 90 325 [c 134, c 151, c 154, c 148, c 127, c 141, c 157]
    []
    [exprRecord 90 118, arrayRecord 90 127, arrayRecord 90 134, arrayRecord 90 141,
     need 90 8 [c 127, c 157, c 118]]
    [natural 90 148, natural 90 151, natural 90 154, natural 90 157,
     ⟨c 90, ((c 145 *ₑ k (-1)) +ₑ c 157), 160, 161⟩]

def openABvar := member 91 326 [c 136, c 146, c 149, c 143, c 118, c 127]
    (reject 91 152 (c 123))
    [exprRecord 91 118, exprRecord 91 127, arrayRecord 91 136]
    [natural 91 143, natural 91 146, natural 91 149]

def openBBvar := member 92 326 [c 136, c 146, c 149, c 143, c 118, c 127]
    (reject 92 152 (c 132) ++ [on 92 (c 123)])
    [exprRecord 92 118, exprRecord 92 127, arrayRecord 92 136]
    [natural 92 143, natural 92 146, natural 92 149]

def openAFvar := member 93 326 [c 136, c 160, c 163, c 150, c 118, c 127]
    [on 93 (c 123), on 93 (c 132)]
    [exprRecord 93 118, exprRecord 93 127, arrayRecord 93 136, arrayRecord 93 143, level 93 153,
     arrayRecord 93 166, array 93 173, arrayRecord 93 179, arrayRecord 93 186, arrayRecord 93 193,
     arrayRecord 93 200, array 93 207, arrayRecord 93 213, array 93 220, arrayRecord 93 226,
     need 93 223 [c 136, c 160, c 193, c 166, c 226, c 200, c 143, c 173, c 220, c 207, c 153, c 186, c 213, c 179]]
    [natural 93 150, natural 93 160, natural 93 163,
     ⟨c 93, ((k (-1) +ₑ c 124) +ₑ (c 197 *ₑ k (-1))), 233, 234⟩]

def openBFvar := member 94 326 [c 136, c 160, c 163, c 150, c 118, c 127]
    [on 94 (c 123), on 94 (c 132)]
    [exprRecord 94 118, exprRecord 94 127, arrayRecord 94 136, arrayRecord 94 143, level 94 153,
     arrayRecord 94 166, array 94 173, arrayRecord 94 179, arrayRecord 94 186, arrayRecord 94 193,
     arrayRecord 94 200, array 94 207, arrayRecord 94 213, array 94 220, arrayRecord 94 226,
     need 94 223 [c 136, c 160, c 193, c 166, c 226, c 200, c 143, c 173, c 220, c 207, c 153, c 186, c 213, c 179]]
    [natural 94 150, natural 94 160, natural 94 163,
     ⟨c 94, ((c 124 *ₑ k (-1)) +ₑ c 197), 233, 234⟩,
     ⟨c 94, ((k (-1) +ₑ c 133) +ₑ (c 197 *ₑ k (-1))), 235, 236⟩]

def rigid := member 95 326 [c 136, c 178, c 181, c 168, c 118, c 127]
    [on 95 (c 123), on 95 (c 132)]
    [exprRecord 95 118, exprRecord 95 127, arrayRecord 95 136, exprRecord 95 143,
     exprRecord 95 152, arrayRecord 95 161, level 95 171, arrayRecord 95 187, array 95 194,
     arrayRecord 95 200, arrayRecord 95 207, arrayRecord 95 214, arrayRecord 95 221, array 95 228,
     arrayRecord 95 234, array 95 241, arrayRecord 95 247, exprRecord 95 254, exprRecord 95 263,
     need 95 223 [c 136, c 178, c 214, c 187, c 247, c 221, c 161, c 194, c 241, c 228, c 171, c 207, c 234, c 200],
     need 95 176 [c 118, c 214, c 143], need 95 180 [c 143, c 207, c 241, c 247, c 254],
     need 95 176 [c 127, c 214, c 152], need 95 180 [c 152, c 207, c 241, c 247, c 263],
     need 95 327 [c 136, c 178, c 184, c 168, c 254, c 263]]
    [natural 95 168, natural 95 178, natural 95 181, natural 95 184,
     ⟨c 95, ((c 124 *ₑ k (-1)) +ₑ c 218), 272, 273⟩,
     ⟨c 95, ((c 133 *ₑ k (-1)) +ₑ c 218), 274, 275⟩,
     ⟨c 95, ((k (-1) +ₑ c 181) +ₑ (c 184 *ₑ k (-1))), 276, 277⟩]

def atDirect := member 96 327 [c 118, c 128, c 131, c 125, c 134, c 143]
    []
    [arrayRecord 96 118, exprRecord 96 134, exprRecord 96 143,
     need 96 329 [c 118, c 128, c 125, c 134, c 143], need 96 332 [c 134, c 143]]
    [natural 96 125, natural 96 128, natural 96 131]

def atSpine := member 97 327 [c 118, c 137, c 140, c 125, c 146, c 162]
    [eq 97 159 (c 175)]
    [arrayRecord 97 118, exprRecord 97 128, exprRecord 97 146, arrayRecord 97 155,
     exprRecord 97 162, arrayRecord 97 171, need 97 329 [c 118, c 137, c 125, c 146, c 162],
     need 97 15 [c 146, c 128, c 155], need 97 15 [c 162, c 128, c 171],
     need 97 328 [c 118, c 137, c 143, c 125, c 155, c 171, k 0]]
    [natural 97 125, natural 97 137, natural 97 140, natural 97 143,
     ⟨c 97, ((k (-1) +ₑ c 140) +ₑ (c 143 *ₑ k (-1))), 178, 179⟩]

def atHeads := member 98 327 [c 118, c 137, c 149, c 125, c 152, c 168]
    [eq 98 153 (k 4), eq 98 169 (k 4), eq 98 165 (c 181)]
    [arrayRecord 98 118, exprRecord 98 128, exprRecord 98 140, exprRecord 98 152,
     arrayRecord 98 161, exprRecord 98 168, arrayRecord 98 177,
     need 98 329 [c 118, c 137, c 125, c 152, c 168], need 98 15 [c 152, c 128, c 161],
     need 98 15 [c 168, c 140, c 177], need 98 330 [c 118, c 137, c 125, c 128, c 140]]
    [natural 98 125, natural 98 137, natural 98 149]

def argsHere := member 99 328 [c 143, c 160, c 163, c 157, c 127, c 150, c 169]
    []
    [exprRecord 99 118, arrayRecord 99 127, exprRecord 99 134, arrayRecord 99 143,
     arrayRecord 99 150, need 99 8 [c 127, c 169, c 118], need 99 8 [c 150, c 169, c 134],
     need 99 327 [c 143, c 160, c 166, c 157, c 118, c 134]]
    [natural 99 157, natural 99 160, natural 99 163, natural 99 166, natural 99 169,
     ⟨c 99, ((k (-1) +ₑ c 163) +ₑ (c 166 *ₑ k (-1))), 172, 173⟩]

def argsSkip := member 100 328 [c 143, c 160, c 163, c 157, c 127, c 150, c 169]
    []
    [exprRecord 100 118, arrayRecord 100 127, exprRecord 100 134, arrayRecord 100 143,
     arrayRecord 100 150, need 100 8 [c 127, c 169, c 118], need 100 8 [c 150, c 169, c 134],
     need 100 266 [c 118, c 134],
     need 100 328 [c 143, c 160, c 166, c 157, c 127, c 150, k 1 +ₑ c 169]]
    [natural 100 157, natural 100 160, natural 100 163, natural 100 166, natural 100 169,
     ⟨c 100, ((k (-1) +ₑ c 163) +ₑ (c 166 *ₑ k (-1))), 172, 173⟩]

def pairLeft := member 101 329 [c 118, c 128, c 125, c 155, c 164]
    [eq 101 138 (k 2), eq 101 147 (k 2)]
    [arrayRecord 101 118, exprRecord 101 137, exprRecord 101 146, exprRecord 101 155,
     exprRecord 101 164, need 101 333 [c 118, c 128, c 155], need 101 333 [c 118, c 128, c 164],
     need 101 193 [c 155, c 164], need 101 253 [c 118, c 128, k 2, c 131, c 125, c 155, c 137],
     need 101 253 [c 118, c 128, k 2, c 134, c 125, c 164, c 146],
     need 101 261 [c 118, c 128, k 2, c 155, k 1]]
    [natural 101 125, natural 101 128, natural 101 131, natural 101 134]

def pairRight := member 102 329 [c 118, c 128, c 125, c 155, c 164]
    [eq 102 138 (k 2), eq 102 147 (k 2)]
    [arrayRecord 102 118, exprRecord 102 137, exprRecord 102 146, exprRecord 102 155,
     exprRecord 102 164, need 102 333 [c 118, c 128, c 155], need 102 333 [c 118, c 128, c 164],
     need 102 193 [c 155, c 164], need 102 253 [c 118, c 128, k 2, c 131, c 125, c 155, c 137],
     need 102 253 [c 118, c 128, k 2, c 134, c 125, c 164, c 146],
     need 102 261 [c 118, c 128, k 2, c 155, k 0], need 102 261 [c 118, c 128, k 2, c 164, k 1]]
    [natural 102 125, natural 102 128, natural 102 131, natural 102 134]

def headsLeft := member 103 330 [c 118, c 128, c 125, c 131, c 140]
    []
    [arrayRecord 103 118, exprRecord 103 131, exprRecord 103 140,
     need 103 333 [c 118, c 128, c 131], need 103 333 [c 118, c 128, c 140],
     need 103 193 [c 131, c 140], need 103 332 [c 131, c 140],
     need 103 261 [c 118, c 128, k 2, c 131, k 1], need 103 331 [c 118, c 128, c 125, c 131],
     need 103 331 [c 118, c 128, c 125, c 140]]
    [natural 103 125, natural 103 128]

def headsRight := member 104 330 [c 118, c 128, c 125, c 131, c 140]
    []
    [arrayRecord 104 118, exprRecord 104 131, exprRecord 104 140,
     need 104 333 [c 118, c 128, c 131], need 104 333 [c 118, c 128, c 140],
     need 104 193 [c 131, c 140], need 104 332 [c 131, c 140],
     need 104 261 [c 118, c 128, k 2, c 131, k 0], need 104 261 [c 118, c 128, k 2, c 140, k 1],
     need 104 331 [c 118, c 128, c 125, c 131], need 104 331 [c 118, c 128, c 125, c 140]]
    [natural 104 125, natural 104 128]

def headData := member 105 331 [c 118, c 128, c 125, c 162]
    [eq 105 138 (k 2), eq 105 139 (c 155), on 105 (c 172)]
    [arrayRecord 105 118, exprRecord 105 137, exprRecord 105 146, level 105 155,
     exprRecord 105 162, level 105 171,
     need 105 253 [c 118, c 128, k 2, c 131, c 125, c 162, c 146], need 105 262 [c 146, k 1],
     need 105 253 [c 118, c 128, k 2, c 134, c 125, c 146, c 137],
     need 105 214 [c 155, c 171, k 1]]
    [natural 105 125, natural 105 128, natural 105 131, natural 105 134]

def fvars := member 106 332 [c 118, c 127]
    (reject 106 136 (c 120 +ₑ (c 129 *ₑ k (-1))) ++ [eq 106 119 (k 1), eq 106 128 (k 1)])
    [exprRecord 106 118, exprRecord 106 127]
    []

def consts := member 107 332 [c 118, c 127]
    (reject 107 136 (c 120 +ₑ (c 129 *ₑ k (-1))) ++ [eq 107 119 (k 3), eq 107 128 (k 3)])
    [exprRecord 107 118, exprRecord 107 127]
    []

def fvarConst := member 108 332 [c 118, c 127]
    [eq 108 119 (k 1), eq 108 128 (k 3)]
    [exprRecord 108 118, exprRecord 108 127]
    []

def constFvar := member 109 332 [c 118, c 127]
    [eq 109 119 (k 3), eq 109 128 (k 1)]
    [exprRecord 109 118, exprRecord 109 127]
    []

def fvarApp := member 110 332 [c 118, c 127]
    [eq 110 119 (k 1), eq 110 128 (k 4)]
    [exprRecord 110 118, exprRecord 110 127]
    []

def appFvar := member 111 332 [c 118, c 127]
    [eq 111 119 (k 4), eq 111 128 (k 1)]
    [exprRecord 111 118, exprRecord 111 127]
    []

def constApp := member 112 332 [c 118, c 127]
    [eq 112 119 (k 3), eq 112 128 (k 4)]
    [exprRecord 112 118, exprRecord 112 127]
    []

def appConst := member 113 332 [c 118, c 127]
    [eq 113 119 (k 4), eq 113 128 (k 3)]
    [exprRecord 113 118, exprRecord 113 127]
    []

def lengths := member 114 332 [c 136, c 152]
    (reject 114 168 (c 149 +ₑ (c 165 *ₑ k (-1))) ++ [eq 114 137 (k 4), eq 114 153 (k 4)])
    [exprRecord 114 118, exprRecord 114 127, exprRecord 114 136, arrayRecord 114 145,
     exprRecord 114 152, arrayRecord 114 161, need 114 15 [c 136, c 118, c 145],
     need 114 15 [c 152, c 127, c 161]]
    []

def inertFvar := member 115 333 [c 118, c 125, c 128]
    [eq 115 129 (k 1)]
    [arrayRecord 115 118, exprRecord 115 128]
    [natural 115 125]

def inertFamily := member 116 333 [c 118, c 125, c 128]
    [eq 116 129 (k 3)]
    [arrayRecord 116 118, exprRecord 116 128, need 116 246 [c 118, c 125, k 2, c 130, k 1]]
    [natural 116 125]

def inertApp := member 117 333 [c 118, c 125, c 128]
    [eq 117 129 (k 4)]
    [arrayRecord 117 118, exprRecord 117 128, need 117 333 [c 118, c 125, c 130]]
    [natural 117 125]

def keyMembers : List Member :=
  [keyLv, keyParams]
def paramsMembers : List Member :=
  [paramsHere, paramsSkip, paramsShortL, paramsShortR]
def paramMembers : List Member :=
  [openABvar, openBBvar, openAFvar, openBFvar, rigid]
def atMembers : List Member :=
  [atDirect, atSpine, atHeads]
def argsMembers : List Member :=
  [argsHere, argsSkip]
def pairMembers : List Member :=
  [pairLeft, pairRight]
def headsMembers : List Member :=
  [headsLeft, headsRight]
def headDataMembers : List Member :=
  [headData]
def directMembers : List Member :=
  [fvars, consts, fvarConst, constFvar, fvarApp, appFvar, constApp, appConst, lengths]
def inertMembers : List Member :=
  [inertFvar, inertFamily, inertApp]

def checkKey (key : OracleCircuit) : Bool := Judgment.Normal.checkBus key 324 keyMembers
def checkParams (key : OracleCircuit) : Bool := Judgment.Normal.checkBus key 325 paramsMembers
def checkParam (key : OracleCircuit) : Bool := Judgment.Normal.checkBus key 326 paramMembers
def checkAt (key : OracleCircuit) : Bool := Judgment.Normal.checkBus key 327 atMembers
def checkArgs (key : OracleCircuit) : Bool := Judgment.Normal.checkBus key 328 argsMembers
def checkPair (key : OracleCircuit) : Bool := Judgment.Normal.checkBus key 329 pairMembers
def checkHeads (key : OracleCircuit) : Bool := Judgment.Normal.checkBus key 330 headsMembers
def checkHeadData (key : OracleCircuit) : Bool := Judgment.Normal.checkBus key 331 headDataMembers
def checkDirect (key : OracleCircuit) : Bool := Judgment.Normal.checkBus key 332 directMembers
def checkInert (key : OracleCircuit) : Bool := Judgment.Normal.checkBus key 333 inertMembers

/-- Every provider on the ten apartness buses is one of the listed rules. -/
def checkInventory (key : OracleCircuit) : Bool :=
  checkKey key && checkParams key && checkParam key && checkAt key && checkArgs key &&
    checkPair key && checkHeads key && checkHeadData key && checkDirect key && checkInert key

def members : List Member :=
  keyMembers ++ paramsMembers ++ paramMembers ++ atMembers ++ argsMembers ++ pairMembers ++
    headsMembers ++ headDataMembers ++ directMembers ++ inertMembers

end VLean.K.Nested.Apart
