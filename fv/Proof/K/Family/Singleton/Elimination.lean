import Proof.K.Family.Singleton.Constructors

/-! The elimination conditions of a sealed block with one member. The seal
computes the large elimination flag from the sign of the level, the number of
constructors and the erasability bits, and the member row computes the K flag
from the level, the counts and the field counts. For the decoded block these
are the two equations of `IndexedElimination`. -/

set_option autoImplicit false
namespace VLean.K.Family.Singleton
open Swirl Core Core.Families
open Expressions hiding childDifference
open Decoded (block member)

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {traces : List (Option Trace)} {events : List Event}
  {d : Decoders} {labels : Nat → ConLeche.Name} {r : Frame} {e : Seal.Entry}

/-- The erasability bits 110 of the member's constructor rows, in order. -/
def erasure (e : Seal.Entry) : List Bool := e.ctors.map fun k => decide (cell k.2.cur 110 = 1)

/-- The recursive bits 160 of the member's constructor rows, in order. -/
def recursion (e : Seal.Entry) : List Bool := e.ctors.map fun k => decide (cell k.2.cur 160 = 1)

theorem ctors_single : Seal.allCtors [e] = e.ctors := by simp [Seal.allCtors]

/-- The seal's flag 36 for one member. -/
theorem large_iff (sealed : Seal.Block key params pvs d traces events r [e]) :
    cell r.cur 36 = 1 ↔ positive (Levels.read traces (cell r.cur 29)) = true ∨ e.ctors = [] ∨
      ∃ k, e.ctors = [k] ∧ Seal.Erasable k.2 := by
  simpa [ctors_single] using sealed.flags.large

/-- The member's flag 86 for one member. -/
theorem isK_iff (sealed : Seal.Block key params pvs d traces events r [e]) :
    cell e.row.2.cur 86 = 1 ↔ (Levels.read traces (cell r.cur 29)).isZero = true ∧
      ∃ k, e.ctors = [k] ∧ Seal.Nullary k.2 := by
  simpa using (sealed.placed e (List.mem_singleton_self e)).isK

/-- The elimination conditions hold at the seal's level and the rows' bits. -/
theorem elimination (level : d.readLevel = Levels.read traces)
    (sealed : Seal.Block key params pvs d traces events r [e]) :
    IndexedElimination (block d traces labels r [e]) (member d traces labels e)
      (d.readLevel (cell r.cur 29)) (erasure e) where
  large := by
    have flag := large_iff sealed
    rw [Bool.eq_iff_iff]
    simp only [block, decide_eq_true_eq, flag, level, member, erasure, Bool.or_eq_true, or_assoc,
      Seal.Erasable]
    refine or_congr Iff.rfl ?_
    rcases e.ctors with _ | ⟨k, _ | ⟨k', ks⟩⟩ <;> simp
  isK := by
    have flag := isK_iff sealed
    rw [Bool.eq_iff_iff]
    simp only [decide_eq_true_eq, flag, level, member, Bool.and_eq_true, and_assoc, Seal.Nullary]
    refine and_congr Iff.rfl ?_
    rcases e.ctors with _ | ⟨k, _ | ⟨k', ks⟩⟩ <;> simp [Decoded.constructor]

/-- The block is recursive when a recursive bit of its member is set. -/
theorem recursive_eq (sealed : Seal.Block key params pvs d traces events r [e]) :
    (block d traces labels r [e]).recursive = (recursion e).any id := by
  rw [Bool.eq_iff_iff]
  simp [block, recursion, sealed.flags.recursive, ctors_single, Seal.Recursive]

/-- No constructor of a block without the recursive flag is recursive. -/
theorem not_recursive (sealed : Seal.Block key params pvs d traces events r [e])
    (off : cell r.cur 120 ≠ 1) {k : Nat × Frame} (inside : k ∈ e.ctors) : ¬ Seal.Recursive k.2 :=
  fun on => off (sealed.flags.recursive.mpr ⟨k, by rwa [ctors_single], on⟩)

end VLean.K.Family.Singleton
