import Proof.K.Nested.ArrayOps.Inventory

/-! Provider layouts used for the telescope rules in
`crates/vlean-circuit/src/rule/nested_public/tele.rs`. Selectors and
multiplicities refer to their AIRs in the exported candidate circuit.
`Nested.ArrayOps` supplies the three NpTake layouts. -/

set_option autoImplicit false
namespace VLean.K.Nested.Tele
open Swirl
open LevelNorm (Member on eq need natural)
open Apps (exprRecord arrayRecord)

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit

private def member (air sel mult bus : Nat) (message : List Swirl.Expr)
    (zeros : List Swirl.Expr) (reads : List Interaction)
    (splits : List LevelNorm.Split := []) : Member :=
  { air, selector := sel, mult, bus, message, zeros, reads, splits }

def dropZero := member 238 91 289 198 [c 100, k 0, c 100] [] []
def dropNil := member 238 92 290 198 [c 103, .add (k 1) (c 100), c 110]
  [on 92 (c 104), on 92 (c 111)] [arrayRecord 92 103, arrayRecord 92 110]
def dropCons := member 238 93 291 198 [c 133, .add (k 1) (c 109), c 140]
  [on 93 (c 113), eq 93 120 (k 1), eq 93 121 (c 112), eq 93 122 (c 100)]
  [arrayRecord 93 112, arrayRecord 93 119, need 93 60 [c 119, c 126, c 133],
    need 93 198 [c 126, c 109, c 140]] [natural 93 109]

def stripZero := member 252 5 177 199 [c 24, k 0, c 17, c 24]
  [on 5 (c 18)] [arrayRecord 5 17]
def stripStep := member 251 3 125 199 [c 39, .add (k 1) (c 48), c 32, c 16]
  [eq 3 40 (k 6), eq 3 41 (c 65), eq 3 42 (c 7),
    on 3 (c 52), eq 3 59 (k 1), eq 3 60 (c 51), eq 3 61 (c 65)]
  [exprRecord 3 39, arrayRecord 3 51, arrayRecord 3 58,
    need 3 199 [c 7, c 48, c 25, c 16], need 3 60 [c 58, c 25, c 32]]
  [natural 3 48]

def stripLZero := member 253 8 191 200 [c 29, k 0, c 22, c 29]
  [on 8 (c 23)] [arrayRecord 8 22]
def stripLStep := member 250 2 73 200 [c 36, .add (k 1) (c 45), c 29, c 13]
  [eq 2 37 (k 5), eq 2 38 (c 62), eq 2 39 (c 4),
    on 2 (c 49), eq 2 56 (k 1), eq 2 57 (c 48), eq 2 58 (c 62)]
  [exprRecord 2 36, arrayRecord 2 48, arrayRecord 2 55,
    need 2 200 [c 4, c 45, c 22, c 13], need 2 60 [c 55, c 22, c 29]]
  [natural 2 45]

def piAllStop := member 252 6 178 201 [c 24, k 0, c 17, c 24]
  (Judgment.Normal.tagTests 6 (.add (k (-6)) (c 25)) 33 34 ++
    [on 6 (c 33), on 6 (c 18)]) [exprRecord 6 24, arrayRecord 6 17]
def piAllStep := member 253 9 192 201 [c 45, .add (k 1) (c 54), c 38, c 64]
  [eq 9 46 (k 6), eq 9 47 (c 80), eq 9 48 (c 22),
    on 9 (c 58), eq 9 74 (k 1), eq 9 75 (c 57), eq 9 76 (c 80)]
  [exprRecord 9 45, arrayRecord 9 57, arrayRecord 9 73,
    need 9 201 [c 22, c 54, c 31, c 64], need 9 60 [c 73, c 31, c 38]]
  [natural 9 54]

def openZero := member 252 7 179 202 [c 17, k 0, c 33, c 26, c 17]
  [on 7 (c 27)] [arrayRecord 7 26]
def openStep := member 252 8 180 202 [c 53, .add (k 1) (c 81), c 78, c 71, c 35]
  [eq 8 54 (k 6), eq 8 55 (c 44), eq 8 56 (c 17),
    eq 8 63 (k 1), eq 8 64 (c 78), eq 8 65 (c 44),
    on 8 (c 85), eq 8 99 (k 1), eq 8 100 (c 84), eq 8 101 (c 62)]
  [exprRecord 8 53, exprRecord 8 62, arrayRecord 8 84, arrayRecord 8 98,
    need 8 165 [c 17, c 62, k 0, c 26], need 8 202 [c 26, c 81, .add (k 1) (c 78), c 91, c 35],
    need 8 60 [c 98, c 91, c 71]] [natural 8 78, natural 8 81]

def instPisNil := member 253 10 193 203 [c 31, c 22, c 22]
  [on 10 (c 32)] [arrayRecord 10 31]
def instPisStep := member 238 94 292 203 [c 166, c 127, c 143]
  [on 94 (c 137), eq 94 153 (k 1), eq 94 154 (c 136), eq 94 155 (c 100),
    eq 94 128 (k 6), eq 94 130 (c 109)]
  [arrayRecord 94 136, arrayRecord 94 152, exprRecord 94 127,
    need 94 60 [c 152, c 159, c 166], need 94 165 [c 109, c 100, k 0, c 118],
    need 94 203 [c 159, c 118, c 143]]

def piDomsNil := member 238 95 293 204 [c 116, c 107, c 100, c 107]
  [on 95 (c 117), on 95 (c 101)] [arrayRecord 95 116, arrayRecord 95 100]
def piDomsStep := member 254 0 130 204 [c 123, c 68, c 61, c 84]
  [on 0 (c 78), eq 0 94 (k 1), eq 0 95 (c 77), eq 0 96 (c 114),
    eq 0 69 (k 6), eq 0 70 (c 45), eq 0 71 (c 27),
    eq 0 55 (k 1), eq 0 56 (c 77), eq 0 57 (c 45)]
  [arrayRecord 0 77, arrayRecord 0 93, exprRecord 0 68, arrayRecord 0 54,
    need 0 60 [c 93, c 100, c 123], need 0 165 [c 27, c 114, k 0, c 36],
    need 0 204 [c 100, c 36, c 107, c 84], need 0 60 [c 54, c 107, c 61]]

def bvarSeqNil := member 238 96 294 205 [c 103, c 100]
  [on 96 (c 104)] [arrayRecord 96 103]
def bvarIndex : Swirl.Expr := .add (c 107) (.mul (c 123) (k (-1)))
def bvarSeqSnoc := member 238 97 295 205 [c 119, c 107]
  [eq 97 120 (k 1), eq 97 121 (c 100), eq 97 122 (c 110),
    on 97 (c 111), eq 97 112 bvarIndex]
  [arrayRecord 97 119, exprRecord 97 110, need 97 205 [c 100, c 107]]
  [natural 97 107, ⟨c 97, bvarIndex, 126, 127⟩]

def fvarSeqNil := member 238 98 296 206 [c 103, c 100]
  [on 98 (c 104)] [arrayRecord 98 103]
def fvarIndex : Swirl.Expr := .add (.add (k (-1)) (c 100)) (c 139)
def fvarSeqSnoc := member 238 99 297 206 [c 135, c 100]
  [eq 99 136 (k 1), eq 99 137 (c 110), eq 99 138 (c 126),
    eq 99 127 (k 1), eq 99 128 fvarIndex, eq 99 129 (c 117),
    eq 99 118 (k 2), eq 99 119 (c 103), on 99 (c 104)]
  [arrayRecord 99 135, exprRecord 99 126, exprRecord 99 117,
    LevelNorm.level 99 103, need 99 206 [c 110, c 100]] [natural 99 100]

def checkDrop (key : OracleCircuit) : Bool := Judgment.Normal.checkBus key 198 [dropZero, dropNil, dropCons]
def checkStrip (key : OracleCircuit) : Bool := Judgment.Normal.checkBus key 199 [stripZero, stripStep]
def checkStripL (key : OracleCircuit) : Bool := Judgment.Normal.checkBus key 200 [stripLZero, stripLStep]
def checkPiAll (key : OracleCircuit) : Bool := Judgment.Normal.checkBus key 201 [piAllStop, piAllStep]
def checkOpen (key : OracleCircuit) : Bool := Judgment.Normal.checkBus key 202 [openZero, openStep]
def checkInstPis (key : OracleCircuit) : Bool := Judgment.Normal.checkBus key 203 [instPisNil, instPisStep]
def checkPiDoms (key : OracleCircuit) : Bool := Judgment.Normal.checkBus key 204 [piDomsNil, piDomsStep]
def checkBvarSeq (key : OracleCircuit) : Bool := Judgment.Normal.checkBus key 205 [bvarSeqNil, bvarSeqSnoc]
def checkFvarSeq (key : OracleCircuit) : Bool := Judgment.Normal.checkBus key 206 [fvarSeqNil, fvarSeqSnoc]

def checkInventory (key : OracleCircuit) : Bool :=
  ArrayOps.checkTake key && checkDrop key && checkStrip key && checkStripL key && checkPiAll key &&
    checkOpen key && checkInstPis key && checkPiDoms key && checkBvarSeq key && checkFvarSeq key

end VLean.K.Nested.Tele
