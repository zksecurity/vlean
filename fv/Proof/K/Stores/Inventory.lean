import Proof.K.Stores.Range

set_option autoImplicit false
namespace VLean.K.Stores
open Swirl

/-- The sequence-ordered kernel stores. Only expressions split by arity. -/
inductive Store where
  | level
  | expr (arity : Fin 4)
  | exprArray
  | levelArray
  | slot
  deriving DecidableEq

def stores : List Store := [.level, .expr 0, .expr 1, .expr 2, .expr 3, .exprArray, .levelArray, .slot]

theorem Store.listed (s : Store) : s ∈ stores := by
  cases s with
  | level | exprArray | levelArray | slot => decide
  | expr arity => fin_cases arity <;> decide

def Store.air : Store → Nat
  | .level => 8
  | .exprArray => 9
  | .levelArray => 10
  | .slot => 11
  | .expr arity => 46 + arity.val

def Store.bus : Store → Nat
  | .level => 4
  | .exprArray => 5
  | .levelArray => 6
  | .slot => 7
  | .expr _ => 3

def Store.payload : Store → Nat × Nat
  | .level => (7, 6)
  | .exprArray => (7, 6)
  | .levelArray => (7, 5)
  | .slot => (7, 23)
  | .expr _ => (9, 8)

def Store.register : Store → Nat
  | .level => 27
  | .exprArray => 14
  | .levelArray => 12
  | .slot => 43
  | .expr a => [16, 24, 38, 42][a.val]'(a.isLt)

def Store.countCol : Store → Nat
  | .level => 82
  | .exprArray => 40
  | .levelArray => 32
  | .slot => 257
  | .expr a => [48, 111, 155, 140][a.val]'(a.isLt)

def Store.indexExpr : Store → Expr
  | .level | .exprArray | .levelArray | .slot => .cur 1
  | .expr a =>
    let scaled := Expr.mul (.cur 1) (.lit 4)
    if a.val = 0 then scaled else .add (.lit (ofNat a.val)) scaled

def Store.provider (s : Store) : Interaction :=
  ⟨s.bus, s.indexExpr :: (List.range' s.payload.1 s.payload.2).map Expr.cur,
    .neg (.cur s.countCol), 0⟩

def off (col : Nat) : Expr :=
  .mul (.add (.lit 1) (.mul (.cur 0) (.lit (-1)))) (.cur col)

def nextLive : Expr := .mul .transition (.sub (.cur 2) (.next 0))

def difference : Expr :=
  .add (.add (.lit (-1)) (.next 1)) (.mul (.cur 1) (.lit (-1)))

def Store.shapeMatches (s : Store) (a : Air) : Bool :=
  a.id == s.air && a.interactions[s.register]? == some s.provider &&
  Compression.countBit a.zeros (.cur 0) &&
  decide (off s.countCol ∈ a.zeros) && decide (off 2 ∈ a.zeros) &&
  decide (nextLive ∈ a.zeros) &&
  Range.splitMatches a (.cur 0) (.cur 1) (.cur 3) (.cur 4) &&
  Range.splitMatches a (.cur 2) difference (.cur 5) (.cur 6)

def storeBuses : List Nat := [3, 4, 5, 6, 7]

/-- Check the eight provider sites, their live prefix and sequence constraints,
and the count constraints of every other interaction on the five buses. -/
def checkInventory (key : OracleCircuit) : Bool :=
  Range.providersMatch key && Range.routingMatches key &&
  stores.all (fun s => (key.circuit.airs[s.air]?).any s.shapeMatches) &&
  key.circuit.airs.all (fun a => a.interactions.all fun it =>
    decide (it.bus ∉ storeBuses) ||
    Range.requestCountBit a.zeros it.count ||
    stores.any (fun s => a.id == s.air && it == s.provider))

theorem shape_of_inventory {key : OracleCircuit} {s : Store} {a : Air}
    (checked : checkInventory key = true) (airAt : key.circuit.airs[s.air]? = some a) :
    s.shapeMatches a = true := by
  simp only [checkInventory, Bool.and_eq_true] at checked
  have shape := List.all_eq_true.mp checked.1.2 s s.listed
  simpa only [airAt, Option.any_some] using shape

theorem route_of_inventory {key : OracleCircuit} {a : Air} {it : Interaction}
    (checked : checkInventory key = true) (airMem : a ∈ key.circuit.airs)
    (registered : it ∈ a.interactions) (bus : it.bus ∈ storeBuses) :
    Range.requestCountBit a.zeros it.count = true ∨
      ∃ s : Store, a.id = s.air ∧ it = s.provider := by
  simp only [checkInventory, Bool.and_eq_true] at checked
  have h := List.all_eq_true.mp (List.all_eq_true.mp checked.2 a airMem) it registered
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true,
    beq_iff_eq] at h
  rcases h with (other | bit) | ⟨s, _, air, provider⟩
  · exact (other bus).elim
  · exact .inl bit
  · exact .inr ⟨s, air, provider⟩

end VLean.K.Stores
