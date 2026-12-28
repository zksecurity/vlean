import Proof.K.Nested.Apps
import Proof.K.Judgment.Stuck.Concat

/-! Provider layouts for the three take rules in `rule/nested_public/tele.rs`
and the two array reverse rules in `rule/inductive.rs`. -/

set_option autoImplicit false
namespace VLean.K.Nested.ArrayOps
open Swirl
open LevelNorm (Member on eq need natural)
open Apps (arrayRecord)

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit

def takeZero : Member where
  air := 253
  selector := 7
  mult := 190
  bus := 197
  message := [c 29, k 0, c 22]
  zeros := [on 7 (c 23)]
  reads := [arrayRecord 7 22]
  splits := []

def takeNil : Member where
  air := 238
  selector := 89
  mult := 287
  bus := 197
  message := [c 110, .add (k 1) (c 100), c 103]
  zeros := [on 89 (c 111), on 89 (c 104)]
  reads := [arrayRecord 89 103, arrayRecord 89 110]
  splits := []

def takeCons : Member where
  air := 238
  selector := 90
  mult := 288
  bus := 197
  message := [c 147, .add (k 1) (c 109), c 119]
  zeros := [on 90 (c 113), eq 90 134 (k 1), eq 90 135 (c 112), eq 90 136 (c 100)]
  reads := [arrayRecord 90 112, arrayRecord 90 133,
    need 90 60 [c 133, c 140, c 147], need 90 197 [c 140, c 109, c 126],
    need 90 60 [c 133, c 126, c 119]]
  splits := [natural 90 109]

def takeMembers : List Member := [takeZero, takeNil, takeCons]

def reverseNil : Member where
  air := 218
  selector := 8
  mult := 111
  bus := 108
  message := [c 16, c 16]
  zeros := [on 8 (c 17)]
  reads := [arrayRecord 8 16]
  splits := []

def reverseSnoc : Member where
  air := 218
  selector := 9
  mult := 112
  bus := 108
  message := [c 60, c 30]
  zeros := [eq 9 61 (k 1), eq 9 62 (c 37), eq 9 63 (c 51),
    on 9 (c 24), eq 9 17 (k 1), eq 9 18 (c 23), eq 9 19 (c 51)]
  reads := [arrayRecord 9 60, arrayRecord 9 23, arrayRecord 9 16,
    need 9 108 [c 37, c 44], need 9 60 [c 16, c 44, c 30]]
  splits := []

def reverseMembers : List Member := [reverseNil, reverseSnoc]

def checkTake (key : OracleCircuit) : Bool := Judgment.Normal.checkBus key 197 takeMembers

def checkReverse (key : OracleCircuit) : Bool := Judgment.Normal.checkBus key 108 reverseMembers

end VLean.K.Nested.ArrayOps
