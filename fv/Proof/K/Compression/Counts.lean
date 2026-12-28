import Proof.K.Bounds
import Proof.Swirl.BabyBear
import Proof.Swirl.Row

set_option autoImplicit false
namespace VLean.K.Compression

open Swirl

/-- Subtract one at the leading constant of the exporter's sum, inserting
that constant when the sum has none. -/
private def minusOne : Expr → Expr
  | .lit v => .lit (v - 1)
  | .add a b => .add (minusOne a) b
  | e => .add (.lit (-1)) e

private theorem total_minusOne (params : Array F) (r : Frame) (e : Expr) :
    total params r (minusOne e) = total params r e - 1 := by
  induction e <;> simp only [minusOne, total]
  all_goals grind

private def bitProduct (count : Expr) : Expr → Bool
  | .mul a b => decide (a = count) &&
      (decide (b = .sub count (.lit 1)) || decide (b = minusOne count))
  | _ => false

private def gatedBitProduct (selector count : Expr) : Expr → Bool
  | .mul gate product => decide (gate = selector) && bitProduct count product
  | _ => false

private def directBit (zeros : List Expr) (count : Expr) : Bool :=
  zeros.any (bitProduct count)

/-- The selector has its own unconditional boolean constraint. The second
constraint checks the count under that same selector. -/
def gatedBit (zeros : List Expr) : Expr → Bool
  | .mul (.cur col) count =>
    directBit zeros (.cur col) && zeros.any (gatedBitProduct (.cur col) count)
  | _ => false

def countBit (zeros : List Expr) (count : Expr) : Bool :=
  directBit zeros count || gatedBit zeros count

private theorem bitProduct_total {count poly : Expr} {params : Array F} {r : Frame}
    (checked : bitProduct count poly = true) :
    total params r poly = total params r count * (total params r count - 1) := by
  cases poly <;> simp [bitProduct] at checked
  obtain ⟨rfl, rfl | rfl⟩ := checked
  · rfl
  · rw [total, total_minusOne]

private theorem directBit_sound {zeros : List Expr} {count : Expr}
    {params : Array F} {r : Frame}
    (checked : directBit zeros count = true)
    (satisfied : ∀ poly ∈ zeros, total params r poly = 0) :
    total params r count = 0 ∨ total params r count = 1 := by
  obtain ⟨poly, hp, hc⟩ := List.any_eq_true.mp checked
  exact babyBear_bit _ ((bitProduct_total hc).symm.trans (satisfied poly hp))

private theorem gatedBitProduct_total {selector count poly : Expr}
    {params : Array F} {r : Frame}
    (checked : gatedBitProduct selector count poly = true) :
    total params r poly =
      total params r selector * (total params r count * (total params r count - 1)) := by
  cases poly <;> simp [gatedBitProduct] at checked
  obtain ⟨rfl, hc⟩ := checked
  rw [total, bitProduct_total hc]

private theorem gatedBit_sound {zeros : List Expr} {count : Expr}
    {params : Array F} {r : Frame}
    (checked : gatedBit zeros count = true)
    (satisfied : ∀ poly ∈ zeros, total params r poly = 0) :
    total params r count = 0 ∨ total params r count = 1 := by
  unfold gatedBit at checked
  split at checked
  · rename_i _ col localCount
    simp only [Bool.and_eq_true] at checked
    rcases directBit_sound checked.1 satisfied with off | on
    · left
      change total params r (.cur col) * total params r localCount = 0
      rw [off, Fin.zero_mul]
    · obtain ⟨poly, hp, hc⟩ := List.any_eq_true.mp checked.2
      have h := (gatedBitProduct_total hc).symm.trans (satisfied poly hp)
      rw [on, Fin.one_mul] at h
      change total params r (.cur col) * total params r localCount = 0 ∨
        total params r (.cur col) * total params r localCount = 1
      rw [on, Fin.one_mul]
      exact babyBear_bit _ h
  · contradiction

/-- A structural bit certificate applies to any frame satisfying the AIR's
constraints, with arbitrary setup parameters. -/
theorem countBit_sound {zeros : List Expr} {count : Expr} {params : Array F} {r : Frame}
    (checked : countBit zeros count = true)
    (satisfied : ∀ poly ∈ zeros, total params r poly = 0) :
    total params r count = 0 ∨ total params r count = 1 := by
  simp only [countBit, Bool.or_eq_true] at checked
  rcases checked with direct | gated
  · exact directBit_sound direct satisfied
  · exact gatedBit_sound gated satisfied

/-- Check every compression interaction, including those on grouped AIRs. -/
def checkCounts (key : OracleCircuit) : Bool :=
  key.circuit.airs.all fun a =>
    a.interactions.all fun i => i.bus != key.compressBus || countBit a.zeros i.count

end VLean.K.Compression

namespace VLean.K.Generated

open Swirl

/-- Decode the K layout and certify that every compression count is a bit. -/
def decodeCheckedKernel (slots : Nat → Array SetupSlot) : Option OracleCircuit := do
  let key ← decodeCircuitChecked slots
  guard (Compression.checkCounts key)
  return key

theorem decodeCheckedKernel_iff {slots : Nat → Array SetupSlot} {key : OracleCircuit} :
    decodeCheckedKernel slots = some key ↔
      decodeCircuitChecked slots = some key ∧ Compression.checkCounts key = true := by
  simp [decodeCheckedKernel, Option.bind_eq_bind, Option.bind_eq_some_iff, guard]

end VLean.K.Generated
