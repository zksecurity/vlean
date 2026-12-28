import Proof.L.Generated
import Proof.J0.Ports
import Proof.Swirl.BabyBear
import Proof.Swirl.Row

set_option autoImplicit false
namespace VLean.L
open Swirl J0

theorem row_zero {a : Air} {params : Array F} {r : Frame} {out : List Event}
    (h : row a params r = some out) {e : Expr} (mem : e ∈ a.zeros) : total params r e = 0 :=
  (row_total h).1 _ mem

theorem row_emit {a : Air} {params : Array F} {r : Frame} {out : List Event}
    (h : row a params r = some out) {i : Interaction} (mem : i ∈ a.interactions) :
    emit params r i ∈ out := by
  rw [(row_total h).2]
  exact List.mem_map.mpr ⟨i, mem, rfl⟩

theorem row_bit {a : Air} {params : Array F} {r : Frame} {out : List Event}
    (h : row a params r = some out) {e : Expr} (mem : .mul e (.sub e (.lit 1)) ∈ a.zeros) :
    total params r e = 0 ∨ total params r e = 1 :=
  babyBear_bit _ (row_zero h mem)

def Registers (a : Air) (sends receives : List (Nat × Expr)) : Prop :=
  ∀ i ∈ a.interactions, (i.bus, i.count) ∈ sends ∨
    ∃ src ∈ receives, i.bus = src.1 ∧ i.count = .neg src.2

private theorem signs {a : Air} {params : Array F} {r : Frame} {out : List Event}
    {sends receives : List (Nat × Expr)} (h : row a params r = some out)
    (regs : Registers a sends receives)
    (bs : ∀ i ∈ sends, total params r i.2 = 0 ∨ total params r i.2 = 1)
    (br : ∀ i ∈ receives, total params r i.2 = 0 ∨ total params r i.2 = 1) :
    Signed out (sends.map Prod.fst) (receives.map Prod.fst) := by
  intro event he
  rw [(row_total h).2] at he
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp he
  rcases regs i hi with hs | ⟨src, hm, hb, hc⟩
  · rcases bs _ hs with b | b
    · exact .inl b
    · exact .inr (.inl ⟨b, List.mem_map.mpr ⟨_, hs, rfl⟩⟩)
  · change total params r i.count = 0 ∨
      (total params r i.count = 1 ∧ i.bus ∈ sends.map Prod.fst) ∨
      (total params r i.count = -1 ∧ i.bus ∈ receives.map Prod.fst)
    rw [hb, hc]
    rcases br _ hm with b | b
    · exact .inl (by simp only [total, b]; decide)
    · exact .inr (.inr ⟨by simp only [total, b], List.mem_map_of_mem hm⟩)

theorem air0_signed {params : Array F} {r : Frame} {out : List Event}
    (h : row Generated.air0 params r = some out) : Signed out [17] [15, 35, 80, 36] := by
  have regs : Registers Generated.air0 [(17, .cur 1)]
      [(15, .mul (.cur 1) (.cur 2)), (35, .mul (.cur 1) (.cur 2)),
       (80, .cur 1), (36, .cur 1)] := by
    unfold Registers
    decide +kernel
  have b1 : cell r.cur 1 = 0 ∨ cell r.cur 1 = 1 :=
    row_bit h (e := .cur 1) (by decide +kernel)
  have b2 : cell r.cur 2 = 0 ∨ cell r.cur 2 = 1 :=
    row_bit h (e := .cur 2) (by decide +kernel)
  have b12 : cell r.cur 1 * cell r.cur 2 = 0 ∨ cell r.cur 1 * cell r.cur 2 = 1 := by
    rcases b1 with b1 | b1 <;> rcases b2 with b2 | b2 <;> rw [b1, b2] <;> decide
  apply signs h regs (by intro i hi; obtain rfl := List.mem_singleton.mp hi; exact b1)
  intro i hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl
  · exact b12
  · exact b12
  · exact b1
  · exact b1

theorem air1_signed {params : Array F} {r : Frame} {out : List Event}
    (h : row Generated.air1 params r = some out) :
    Signed out [80, 17, 81, 83, 2, 84] [15] := by
  have regs : Registers Generated.air1
      [(80, .cur 0), (17, .cur 0), (81, .cur 0), (83, .cur 1), (2, .cur 6),
       (84, .cur 0)] [(15, .cur 0)] := by
    unfold Registers
    decide +kernel
  have v := row_bit h (e := .cur 0) (by decide +kernel)
  have b := row_bit h (e := .cur 1) (by decide +kernel)
  have a := row_bit h (e := .cur 6) (by decide +kernel)
  apply signs h regs
  · intro i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  · intro i hi
    obtain rfl := List.mem_singleton.mp hi
    exact v

theorem air42_signed {params : Array F} {r : Frame} {out : List Event}
    (h : row Generated.air42 params r = some out)
    (headerBit : cell r.cur 45 = 0 ∨ cell r.cur 45 = 1) : Signed out [2, 2, 82] [81] := by
  have regs : Registers Generated.air42 [(2, .cur 45), (2, .cur 0), (82, .cur 0)]
      [(81, .cur 1)] := by
    unfold Registers
    decide +kernel
  have item := row_bit h (e := .cur 0) (by decide +kernel)
  have e := row_bit h (e := .cur 1) (by decide +kernel)
  apply signs h regs
  · intro i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl <;> assumption
  · intro i hi
    obtain rfl := List.mem_singleton.mp hi
    exact e

theorem air44_signed {params : Array F} {r : Frame} {out : List Event}
    (h : row Generated.air44 params r = some out) : Signed out [2] [83] := by
  have regs : Registers Generated.air44 [(2, .cur 0)] [(83, .cur 0)] := by
    unfold Registers
    decide +kernel
  have live := row_bit h (e := .cur 0) (by decide +kernel)
  apply signs h regs <;> intro i hi <;> obtain rfl := List.mem_singleton.mp hi <;> exact live

theorem air45_signed {params : Array F} {r : Frame} {out : List Event}
    (h : row Generated.air45 params r = some out) : Signed out [17, 18, 83, 2] [83] := by
  have regs : Registers Generated.air45 [(17, .cur 0), (18, .cur 0), (83, .cur 0), (2, .cur 0)]
      [(83, .cur 0)] := by
    unfold Registers
    decide +kernel
  have live := row_bit h (e := .cur 0) (by decide +kernel)
  apply signs h regs
  · intro i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl <;> exact live
  · intro i hi
    obtain rfl := List.mem_singleton.mp hi
    exact live

end VLean.L
