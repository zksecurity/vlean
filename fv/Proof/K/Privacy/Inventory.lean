import Proof.K.Expressions.Air

/-! Privacy providers and propagation constraints from `crates/vlean-circuit/src/store.rs`.
The two privacy buses supplement the ordinary expression and slot records. -/

set_option autoImplicit false
namespace VLean.K.Privacy
open Swirl Stores
open Expressions (Requirement binaryGate)
local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit
local infixl:65 " +ₑ " => Swirl.Expr.add
local infixl:65 " -ₑ " => Swirl.Expr.sub
local infixl:70 " *ₑ " => Swirl.Expr.mul

inductive Source where
  | slot
  | expr (arity : Fin 4)
  deriving DecidableEq

def sources : List Source := [.slot, .expr 0, .expr 1, .expr 2, .expr 3]

theorem Source.listed (s : Source) : s ∈ sources := by
  cases s with
  | slot => decide
  | expr arity => fin_cases arity <;> decide

def Source.store : Source → Store
  | .slot => .slot
  | .expr arity => .expr arity

def Source.bus : Source → Nat
  | .slot => 127
  | .expr _ => 128

def Source.flag : Source → Nat
  | .slot => 38
  | .expr a => [49, 112, 156, 141][a.val]'(a.isLt)

def Source.mult : Source → Nat
  | .slot => 256
  | .expr a => [50, 113, 165, 152][a.val]'(a.isLt)

def Source.provider (s : Source) : Interaction :=
  ⟨s.bus, [s.store.indexExpr, c s.flag], .neg (c s.mult), 0⟩

def Source.bitPoly (s : Source) : Swirl.Expr :=
  c 0 *ₑ (c s.flag *ₑ (k (-1) +ₑ c s.flag))

def exprRequest (id flag : Nat) (gate : Swirl.Expr) : Requirement :=
  .request 128 [id, flag] gate

def slotRequest (id flag : Nat) (gate : Swirl.Expr) : Requirement :=
  .request 127 [id, flag] gate

def product (lhs rhs : Swirl.Expr) (out : Nat) : Requirement :=
  .zero (lhs *ₑ rhs -ₑ c out)

def either (lhs rhs : Swirl.Expr) (prod : Nat) : Swirl.Expr :=
  lhs +ₑ rhs +ₑ c prod *ₑ k (-1)

def binary : List Requirement :=
  [exprRequest 11 157 (c 25), slotRequest 10 159 (c 62),
   exprRequest 10 161 binaryGate, exprRequest 11 162 binaryGate,
   product (c 25) (c 157) 158, product (c 62) (c 159) 160,
   product (c 161) (c 162) 163, product binaryGate (either (c 161) (c 162) 163) 164,
   .zero (c 0 *ₑ (c 156 -ₑ (c 158 +ₑ c 160 +ₑ c 164)))]

def ternary : List Requirement :=
  [exprRequest 10 142 (c 25), exprRequest 11 143 (c 25), exprRequest 12 144 (c 25),
   slotRequest 10 148 (c 84), exprRequest 12 149 (c 84),
   product (c 143) (c 144) 145, product (c 142) (either (c 143) (c 144) 145) 146,
   product (c 25) (c 142 +ₑ c 143 +ₑ c 144 +ₑ c 145 *ₑ k (-1) +ₑ c 146 *ₑ k (-1)) 147,
   product (c 148) (c 149) 150, product (c 84) (either (c 148) (c 149) 150) 151,
   .zero (c 0 *ₑ (c 141 -ₑ (c 147 +ₑ c 151)))]

def propagation (arity : Fin 4) : List Requirement :=
  match arity.val with
  | 0 => [.zero (c 0 *ₑ c 49)]
  | 1 => [.zero (c 0 *ₑ c 112)]
  | 2 => binary
  | _ => ternary

def Source.requirements (s : Source) : List Requirement :=
  .zero s.bitPoly :: (match s with | .slot => [] | .expr arity => propagation arity)

theorem Source.current (s : Source) : s.requirements.all Requirement.current = true := by
  cases s with
  | slot => decide
  | expr arity => fin_cases arity <;> decide

def Source.matches (s : Source) (a : Air) : Bool :=
  a.id == s.store.air && decide (s.provider ∈ a.interactions) &&
  decide (off s.mult ∈ a.zeros) && s.requirements.all (Requirement.matches a)

/-- Check every sender on both buses, including requests outside the stores. -/
def checkInventory (key : OracleCircuit) : Bool :=
  (sources.all fun s => (key.circuit.airs[s.store.air]?).any s.matches) &&
  key.circuit.airs.all fun a => a.interactions.all fun it =>
    (it.bus != 127 && it.bus != 128) || Range.requestCountBit a.zeros it.count ||
    sources.any fun s => a.id == s.store.air && it == s.provider

end VLean.K.Privacy
