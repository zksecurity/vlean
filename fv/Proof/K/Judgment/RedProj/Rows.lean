import Proof.K.Judgment.Rule
import Proof.K.Judgment.Stuck.Inventory

/-! The standalone `red-proj` row from `Rule::projection_reduction(false)`
in `crates/vlean-circuit/src/rule/projection.rs`. -/

set_option autoImplicit false
namespace VLean.K.Judgment.RedProj
open Swirl Expressions JudgmentRouting
local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit
local infixl:65 " +ₑ " => Swirl.Expr.add
local infixl:65 " -ₑ " => Swirl.Expr.sub
local infixl:70 " *ₑ " => Swirl.Expr.mul

def majorRed : Stuck.OptionalRed := ⟨107, 89, 129, 132, true⟩

def majorGate : Swirl.Expr := c 0 *ₑ Stuck.complement majorRed.bit -ₑ majorRed.gate

def indexGap : Swirl.Expr := Rule.gap 98 59

def indDataRequest : Interaction := ⟨84, [c 8, c 101, k 0, k 1, c 104, c 126], c 0, 1⟩

def getField : Interaction := ⟨8, [c 1, c 101 +ₑ c 59, c 41], c 0, 1⟩

def layout : Rule.Layout where
  air := 162
  left := 32
  right := 41
  rank := 116
  reads := [
    equalWhen 0 33 (k 8), equalWhen 0 34 (c 8), equalWhen 0 35 (c 59), equalWhen 0 36 (c 107),
    Rule.record 50, equalWhen 0 51 (k 3), equalWhen 0 52 (c 65),
    .request 7 (List.range' 8 24) (c 0),
    .request 6 (53 :: List.range' 121 5) (c 0), equalWhen 0 124 (c 10),
    .request 5 (List.range' 1 7) (c 0), equalWhen 0 5 (c 101 +ₑ c 98),
    .request 15 [89, 50, 1] (c 0),
    .split (c 0) (c 59) 60 61, .split (c 0) (c 98) 99 100, .split (c 0) (c 101) 102 103,
    .split (c 0) indexGap 138 139,
    equalWhen 0 62 (k 0), .request 86 [65, 8, 62] (c 0),
    Rule.smaller 116 126,
    .request 85 [65, 101, 98, 135] (c 0), Rule.smaller 116 135,
    .zero majorGate,
    .request 20 [majorRed.input, majorRed.output, majorRed.rank] majorRed.gate,
    .split majorRed.gate (Rule.gap 116 majorRed.rank) 133 134] ++
    zeroTest (c 0) majorRed.difference majorRed.bit (majorRed.bit + 1)
  inst := [indDataRequest, getField]

def checkInventory (key : OracleCircuit) : Bool := layout.matches key

#guard Generated.candidateCircuit.any checkInventory

end VLean.K.Judgment.RedProj
