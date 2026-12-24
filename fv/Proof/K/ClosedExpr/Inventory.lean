import Proof.K.OpenExpr.Hash

/-! ExprHash providers from `hash_air.rs` and `literal.rs`. The inputs
specify the actual request buses and the columns for each id and digest. -/

set_option autoImplicit false
namespace VLean.K.ClosedExpr
open Swirl
local notation "c" => Swirl.Expr.cur

inductive Kind where
  | bvar | sort | const | app | lam | pi | letE | proj | literal
  deriving DecidableEq

def kinds : List Kind := [.bvar, .sort, .const, .app, .lam, .pi, .letE, .proj, .literal]

def Kind.air : Kind → Nat
  | .bvar => 57
  | .sort => 58
  | .const => 59
  | .app => 60
  | .lam => 61
  | .pi => 62
  | .letE => 63
  | .proj => 64
  | .literal => 86

/-- The structural Expr tags. The literal provider accepts tags 9 and 10
and uses its matched unary store row to distinguish them. -/
def Kind.code : Kind → F
  | .bvar => 0
  | .sort => 2
  | .const => 3
  | .app => 4
  | .lam => 5
  | .pi => 6
  | .letE => 7
  | .proj => 8
  | .literal => 9

def Kind.output : Kind → Nat
  | .bvar => 10
  | .sort => 18
  | .const | .app | .lam | .pi => 34
  | .proj => 42
  | .letE => 50
  | .literal => 217

def Kind.count : Kind → Nat
  | .literal => 233
  | k => k.output + 8

structure Input where
  bus : Nat
  idCol : Nat
  digestCol : Nat

def Input.request (s : Input) : Interaction :=
  OpenExpr.request s.bus s.idCol s.digestCol 8

def Kind.inputs : Kind → List Input
  | .bvar => []
  | .sort => [⟨30, 3, 10⟩]
  | .const => [⟨28, 3, 10⟩, ⟨31, 4, 18⟩]
  | .app | .lam | .pi => [⟨29, 3, 10⟩, ⟨29, 4, 18⟩]
  | .letE => [⟨29, 3, 10⟩, ⟨29, 4, 18⟩, ⟨29, 5, 26⟩]
  | .proj => [⟨28, 3, 10⟩, ⟨29, 5, 18⟩]
  | .literal => [⟨92, 1, 217⟩]

def Kind.provider (k : Kind) : Interaction :=
  ⟨29, c 1 :: (List.range' k.output 8).map c, .neg (c k.count), 0⟩

def Kind.codeCheck (k : Kind) : Swirl.Expr :=
  .mul (c 0) (if k = .bvar then c 2 else .sub (c 2) (.lit k.code))

def Kind.polynomials (k : Kind) : List Swirl.Expr :=
  Stores.off k.count :: if k = .literal then [] else [k.codeCheck]

def Kind.checkRow (k : Kind) (a : Air) : Bool :=
  k.polynomials.all a.zeros.contains &&
  (a.interactions.contains k.provider &&
    a.interactions.contains (OpenExpr.request 3 1 2 8)) &&
  k.inputs.all (fun s => a.interactions.contains s.request)

def checkInventory (key : OracleCircuit) : Bool :=
  (key.circuit.airs.all fun a =>
    a.interactions.all fun i => i.bus != 29 ||
      (if i.weight == 1 then Range.requestCountBit a.zeros i.count
       else kinds.any fun k => a.id == k.air && i == k.provider)) &&
  kinds.all fun k => (key.circuit.airs[k.air]?).any (k.checkRow)

theorem inventory_at {key : OracleCircuit} {a : Air} {i : Interaction}
    (checked : checkInventory key = true)
    (airMem : a ∈ key.circuit.airs) (registered : i ∈ a.interactions) (bus : i.bus = 29) :
    Range.requestCountBit a.zeros i.count = true ∨
      ∃ k : Kind, a.id = k.air ∧ i = k.provider := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp (Bool.and_eq_true_iff.mp checked).1 a airMem)
    i registered
  simp only [bus, bne_self_eq_false, Bool.false_or] at h
  split at h
  · exact .inl h
  · obtain ⟨k, _, hk⟩ := List.any_eq_true.mp h
    exact .inr ⟨k, by simpa only [Bool.and_eq_true, beq_iff_eq] using hk⟩

theorem Kind.listed (k : Kind) : k ∈ kinds := by
  cases k <;> decide

theorem row_inventory {key : OracleCircuit} {k : Kind} {a : Air}
    (checked : checkInventory key = true) (airAt : key.circuit.airs[k.air]? = some a) :
    k.checkRow a = true := by
  have h := List.all_eq_true.mp (Bool.and_eq_true_iff.mp checked).2 k k.listed
  simpa only [airAt, Option.any_some] using h

end VLean.K.ClosedExpr
