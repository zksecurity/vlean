import Proof.K.Expressions.Shape

/-! The OpenExprHash provider layouts from `crates/vlean-circuit/src/judgment.rs`.
A kind is the Expr record's constructor code, in the same order as AIRs 25–35. -/

set_option autoImplicit false
namespace VLean.K.OpenExpr
open Swirl
local notation "c" => Swirl.Expr.cur

abbrev Kind := Fin 11

def Kind.air (k : Kind) : Nat := 25 + k.val

def Kind.output (k : Kind) : Nat :=
  match k.val with
  | 1 => 32
  | 3 | 7 => 62
  | 4 | 5 | 6 => 43
  | 8 => 73
  | _ => 13

/-- The id is a column of the requested Expr record. The child bound
precedes the digest, and the difference limbs follow it. -/
structure ChildSite where
  idCol : Nat
  boundCol : Nat
  deriving DecidableEq

def Kind.children (k : Kind) : List ChildSite :=
  match k.val with
  | 1 => [⟨4, 13⟩]
  | 4 | 5 | 6 => [⟨3, 13⟩, ⟨4, 24⟩]
  | 7 => [⟨3, 13⟩, ⟨4, 24⟩, ⟨5, 35⟩]
  | 8 => [⟨5, 46⟩]
  | _ => []

def Kind.closed (k : Kind) : Bool := [0, 2, 9, 10].contains k.val

def Kind.hasOwner (k : Kind) : Bool := k.val == 3 || k.val == 8

def Kind.provider (k : Kind) : Interaction :=
  ⟨118, c 1 :: c 10 :: (List.range' k.output 8).map c, .neg (c (k.output + 8)), 0⟩

def request (bus idCol start width : Nat) : Interaction :=
  ⟨bus, c idCol :: (List.range' start width).map c, c 0, 1⟩

def kindCheck (k : Kind) : Swirl.Expr :=
  .mul (c 0) (if k.val = 0 then c 2 else .sub (c 2) (.lit (ofNat k.val)))

def difference (col : Nat) : Swirl.Expr :=
  .add (c 10) (.mul (c col) (.lit (-1)))

def ChildSite.check (a : Air) (s : ChildSite) : Bool :=
  a.interactions.contains (request 118 s.idCol s.boundCol 9) &&
  Range.splitMatches a (c 0) (difference s.boundCol) (c (s.boundCol + 9)) (c (s.boundCol + 10))

def Kind.checkRow (k : Kind) (a : Air) : Bool :=
  a.interactions.contains k.provider && a.zeros.contains (Stores.off (k.output + 8)) &&
  a.zeros.contains (kindCheck k) && a.interactions.contains (request 3 1 2 8) &&
  Range.splitMatches a (c 0) (c 10) (c 11) (c 12) &&
  k.children.all (ChildSite.check a) &&
  (!k.closed || (a.zeros.contains (.mul (c 0) (c 7)) &&
    a.interactions.contains (request 29 1 13 8))) &&
  (!k.hasOwner || (a.interactions.contains (request 7 3 13 23) &&
    a.interactions.contains (request 28 3 38 8) &&
    Range.splitMatches a (c 0) (difference 19) (c 36) (c 37))) &&
  (k.val != 3 || a.interactions.contains (request 31 4 46 8))

def kinds : List Kind := List.finRange 11

/-- Exhaustive routing check on bus 118, plus exact row-local checks
on the eleven providers. -/
def checkInventory (key : OracleCircuit) : Bool :=
  (key.circuit.airs.all fun a =>
    a.interactions.all fun i => i.bus != 118 ||
      (if i.weight == 1 then Range.requestCountBit a.zeros i.count
       else kinds.any fun k => a.id == k.air && i == k.provider)) &&
  kinds.all fun k => (key.circuit.airs[k.air]?).any (k.checkRow)

theorem inventory_at {key : OracleCircuit} {a : Air} {i : Interaction}
    (checked : checkInventory key = true)
    (airMem : a ∈ key.circuit.airs) (registered : i ∈ a.interactions) (bus : i.bus = 118) :
    Range.requestCountBit a.zeros i.count = true ∨
      ∃ k : Kind, a.id = k.air ∧ i = k.provider := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp (Bool.and_eq_true_iff.mp checked).1 a airMem)
    i registered
  simp only [bus, bne_self_eq_false, Bool.false_or] at h
  split at h
  · exact .inl h
  · obtain ⟨k, _, hk⟩ := List.any_eq_true.mp h
    exact .inr ⟨k, by simpa only [Bool.and_eq_true, beq_iff_eq] using hk⟩

theorem row_inventory {key : OracleCircuit} {k : Kind} {a : Air}
    (checked : checkInventory key = true) (airAt : key.circuit.airs[k.air]? = some a) :
    k.checkRow a = true := by
  have h := List.all_eq_true.mp (Bool.and_eq_true_iff.mp checked).2 k (List.mem_finRange k)
  simpa only [airAt, Option.any_some] using h

end VLean.K.OpenExpr
