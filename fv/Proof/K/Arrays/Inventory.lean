import Proof.K.Expressions.Arithmetic

/-! The two array stores use the same prefix discipline and have
distinct payload widths. Each active snoc checks all of its attributes
against an earlier array and a single expression or universe level. -/

set_option autoImplicit false
namespace VLean.K.Arrays
open Swirl Stores Expressions
local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit
local infixl:65 " +ₑ " => Swirl.Expr.add
local infixl:65 " -ₑ " => Swirl.Expr.sub
local infixl:70 " *ₑ " => Swirl.Expr.mul

inductive Kind where
  | expr
  | level
  deriving DecidableEq

def Kind.store : Kind → Store
  | .expr => .exprArray
  | .level => .levelArray

def Kind.gate : Kind → Nat
  | .expr => 13
  | .level => 12

def difference : Swirl.Expr := k (-1) +ₑ c 1 +ₑ c 8 *ₑ k (-1)

def Kind.nilGate (b : Kind) := c 0 +ₑ c b.gate *ₑ k (-1)

def Kind.common (b : Kind) : List Requirement :=
  [.zero (c 0 *ₑ (c 7 *ₑ (k (-1) +ₑ c 7))),
   .zero (c 0 *ₑ c 7 -ₑ c b.gate),
   .zero (b.nilGate *ₑ c 10), .zero (b.nilGate *ₑ c 11),
   .split (c 0) (c 10) (b.gate + 1) (b.gate + 2),
   .split (c b.gate) difference (b.gate + 3) (b.gate + 4),
   equalWhen b.gate 10 (k 1 +ₑ c (b.gate + 8)),
   .request b.store.bus (8 :: List.range' (b.gate + 5) b.store.payload.2) (c b.gate)]

def Kind.reqs (b : Kind) : List Requirement :=
  b.common ++ match b with
  | .expr =>
    [.zero (b.nilGate *ₑ c 12), .request 3 (9 :: List.range' 24 8) (c 13),
     equalWhen 13 11 (c 28 +ₑ c 33), equalWhen 13 12 (c 29 +ₑ c 37)] ++
    maximumCols (c 13) 22 28 32 33 34 35 ++ maximumCols (c 13) 23 29 36 37 38 39
  | .level =>
    [.request 4 (9 :: List.range' 22 6) (c 12), equalWhen 12 11 (c 25 +ₑ c 29)] ++
    maximumCols (c 12) 21 25 28 29 30 31

def checkInventory (key : OracleCircuit) : Bool :=
  [Kind.expr, .level].all fun b =>
    (key.circuit.airs[b.store.air]?).any fun a => b.reqs.all (Requirement.matches a)

theorem checked {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
    {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
    {b : Kind} {trace : Trace} {j : Nat} {id : F} {fields : List F}
    (batch : Batch key params pvs heights traces events) (inv : checkInventory key = true)
    (found : ReadAt traces b.store trace j id fields) :
    Checked events b.reqs (frameAt trace #[] j) :=
  batch.checkedStore (by cases b <;> decide)
    (List.all_eq_true.mp inv b (by cases b <;> decide)) found

end VLean.K.Arrays
