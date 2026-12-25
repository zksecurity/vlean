import Proof.K.Judgment.Normal.Routing

/-! Record, constraint and recursion sites used by the NpRepF and NpErase
soundness proofs. The layouts come from `rule/nested_public/apps.rs` and
the selector order in `groups.rs`. Most members are in AIR 239
(`group-np-replace`), with replacement pi in AIR 253
(`group-np-frequent-4`). -/

set_option autoImplicit false
namespace VLean.K.Nested.Apps
open Swirl
open LevelNorm (Member on eq need natural)
open Judgment.Normal (record tagTests)
local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit

inductive Operation where
  | replace (table : Nat)
  | erase

def Operation.bus : Operation → Nat
  | .replace _ => 176
  | .erase => 177

def Operation.message (op : Operation) (e out : Nat) : List Swirl.Expr :=
  match op with
  | .replace table => [c e, c table, c out]
  | .erase => [c e, c out]

@[simp] private def member (op : Operation) (sel e out : Nat) (zeros : List Swirl.Expr)
    (reads : List Interaction) (splits : List LevelNorm.Split := [])
    (air : Nat := 239) (mult : Nat := 384 + sel) : Member :=
  { selector := sel, bus := op.bus, message := op.message e out,
    zeros, reads, splits, air, mult }

def exprRecord (sel start : Nat) : Interaction := record sel 3 start 9
def arrayRecord (sel start : Nat) : Interaction := record sel 5 start 7

def leafTests (sel kind result : Nat) : List Swirl.Expr :=
  [on sel (.sub (.mul (.add (k (-9)) (c kind)) (.add (k (-10)) (c kind))) (c result)),
    on sel (c result)]

private def leaf (op : Operation) (sel : Nat) (zeros : List Swirl.Expr) : Member :=
  member op sel 83 83 zeros [exprRecord sel 83]

def repBvar := leaf (.replace 92) 0 [on 0 (c 84)]
def repSort := leaf (.replace 92) 4 [eq 4 84 (k 2)]
def repConst := leaf (.replace 92) 5 [eq 5 84 (k 3)]
def repLit := leaf (.replace 92) 9 (leafTests 9 84 99)
def eraseBvar := leaf .erase 11 [on 11 (c 84)]
def eraseSort := leaf .erase 13 [eq 13 84 (k 2)]
def eraseConst := leaf .erase 14 [eq 14 84 (k 3)]
def eraseLit := leaf .erase 19 (leafTests 19 84 92)

private def fvarInput (sel index : Nat) : List Swirl.Expr :=
  [eq sel 84 (k 1), eq sel 85 (c index)]

def sentinelTests : List Swirl.Expr :=
  tagTests 1 (c 103) 111 112 ++ tagTests 1 (c 104) 113 114 ++
    [on 1 (.sub (.mul (c 111) (c 113)) (c 115)), on 1 (c 115)]

private def repEntry (sel out : Nat) (sentinel : List Swirl.Expr) : Member :=
  member (.replace 92) sel 83 out (fvarInput sel 99 ++ sentinel)
    [exprRecord sel 83, exprRecord sel 102, need sel 8 [c 92, c 99, c 102]]

def repHit := repEntry 1 102 sentinelTests
def repKeep := repEntry 2 83 [on 2 (c 103), on 2 (c 104)]

def repHigh : Member :=
  member (.replace 92) 3 83 83 (fvarInput 3 99)
    [exprRecord 3 83, arrayRecord 3 92]
    [⟨c 3, .add (.mul (c 96) (k (-1))) (c 99), 102, 103⟩]

def eraseFvar : Member :=
  member .erase 12 83 102
    (fvarInput 12 92 ++ [eq 12 103 (k 1), eq 12 104 (c 92), eq 12 105 (c 111),
      eq 12 112 (k 2), eq 12 113 (c 95), on 12 (c 96)])
    [exprRecord 12 83, LevelNorm.level 12 95, exprRecord 12 102, exprRecord 12 111]

/-- A compound rule rebuilds the same constructor from the pairs of old
and new child identifiers. Projection also copies the owner and index. -/
def compound (op : Operation) (sel : Nat) (tag : F) (e out : Nat)
    (children : List (Nat × Nat)) (air : Nat := 239) (mult : Nat := 384 + sel) : Member :=
  let fields := if tag == 8 then 4 else 2
  let childFields := (children.zipIdx fields).flatMap fun ((old, new), i) =>
    [eq sel (e + i) (c old), eq sel (out + i) (c new)]
  let projFields := if tag == 8 then
    [eq sel (out + 2) (c (e + 2)), eq sel (out + 3) (c (e + 3))] else []
  member op sel e out ([eq sel (e+1) (k tag), eq sel (out+1) (k tag)] ++ childFields ++ projFields)
    ([exprRecord sel e, exprRecord sel out] ++
      children.map (fun (old, new) => need sel op.bus (op.message old new))) [] air mult

def repApp := compound (.replace 110) 6 4 101 135 [(117, 126), (83, 92)]
def repLam := compound (.replace 110) 7 5 101 117 [(126, 135), (83, 92)]
def repPi := compound (.replace 49) 11 6 40 56 [(65, 74), (22, 31)] 253 194
def repLet := compound (.replace 110) 8 7 101 117 [(126, 135), (144, 153), (83, 92)]
def repProj := compound (.replace 92) 10 8 83 99 [(108, 117)]
def eraseApp := compound .erase 15 4 101 128 [(110, 119), (83, 92)]
def eraseLam := compound .erase 16 5 101 110 [(119, 128), (83, 92)]
def erasePi := compound .erase 17 6 101 110 [(119, 128), (83, 92)]
def eraseLet := compound .erase 18 7 101 110 [(119, 128), (137, 146), (83, 92)]
def eraseProj := compound .erase 20 8 83 92 [(101, 110)]

def repMembers : List Member :=
  [repBvar, repHit, repKeep, repHigh, repSort, repConst, repLit,
    repApp, repLam, repPi, repLet, repProj]

def eraseMembers : List Member :=
  [eraseBvar, eraseFvar, eraseSort, eraseConst, eraseLit,
    eraseApp, eraseLam, erasePi, eraseLet, eraseProj]

def checkRep (key : OracleCircuit) : Bool := Judgment.Normal.checkBus key 176 repMembers
def checkErase (key : OracleCircuit) : Bool := Judgment.Normal.checkBus key 177 eraseMembers

end VLean.K.Nested.Apps
