import Proof.K.Nested.Occur.Inventory
import ConLeche.Verify.LooseBVar

set_option autoImplicit false
namespace VLean.K.Nested.Occur
open Swirl Expressions
open Judgment.Normal (Active tagTests)
open CoreSoundness (Names term)
open LevelNorm (Member on eq need natural)
open Shift (readTerm readTerms)

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit
local infixl:65 " +ₑ " => Swirl.Expr.add
local infixl:65 " -ₑ " => Swirl.Expr.sub
local infixl:70 " *ₑ " => Swirl.Expr.mul

/-- Boolean results are field elements 0 and 1. -/
def bit : Bool → F
  | false => 0
  | true => 1

theorem bit_or (a b : Bool) : bit a + bit b - bit a * bit b = bit (a || b) := by
  cases a <;> cases b <;> decide

theorem bit_decide_eq (a b : F) : (if a - b = 0 then 1 else 0 : F) =
    bit (a.val == b.val) := by
  by_cases h : a = b
  · subst b
    simp [bit]
  · have ne : a.val ≠ b.val := fun e => h (Fin.ext e)
    have neq : (a.val == b.val) = false := beq_eq_false_iff_ne.mpr ne
    simp [sub_eq_zero, h, neq, bit]

variable {params : Array F} {events : List Event} {r : Frame} {m : Member}

theorem or2_of_live (live : Active params events m r) {x y product out : Nat}
    (mem : ∀ z ∈ or2 m.selector x y product out, z ∈ m.zeros) {a b : Bool}
    (hx : cell r.cur x = bit a) (hy : cell r.cur y = bit b) :
    cell r.cur out = bit (a || b) := by
  have mul := live.poly (e := c x *ₑ c y -ₑ c product) (mem _ (by simp [or2]))
  have sum := live.poly (e := c x +ₑ c y +ₑ c product *ₑ k (-1) -ₑ c out) (mem _ (by simp [or2]))
  simp only [total, hx, hy] at mul sum
  rw [← bit_or]
  grind

theorem or3_of_live (live : Active params events m r) {x y z p q out : Nat}
    (mem : ∀ e ∈ or3 m.selector x y z p q out, e ∈ m.zeros) {a b d : Bool}
    (hx : cell r.cur x = bit a) (hy : cell r.cur y = bit b) (hz : cell r.cur z = bit d) :
    cell r.cur out = bit (a || b || d) := by
  have hp := live.poly (e := c x *ₑ c y -ₑ c p) (mem _ (by simp [or3]))
  have hq := live.poly (e := (c x +ₑ c y +ₑ c p *ₑ k (-1)) *ₑ c z -ₑ c q) (mem _ (by simp [or3]))
  have sum := live.poly (e := c x +ₑ c y +ₑ c z +ₑ c p *ₑ k (-1) +ₑ c q *ₑ k (-1) -ₑ c out)
    (mem _ (by simp [or3]))
  simp only [total, hx, hy, hz] at hp hq sum
  rw [← bit_or (a || b) d, ← bit_or a b]
  grind

theorem kind_of_live (live : Active params events m r) {start : Nat} {tag : F}
    (mem : kind m.selector start tag ∈ m.zeros) : cell r.cur (start+1) = tag := by
  unfold kind at mem
  split at mem
  · next h => subst tag; exact live.poly mem
  · exact live.column mem

theorem literal_of_live (live : Active params events m r) {start natBit : Nat}
    (mem : ∀ z ∈ literal m.selector start natBit, z ∈ m.zeros) :
    cell r.cur (start+1) = 9 ∨ cell r.cur (start+1) = 10 := by
  have n := live.tag (col := start+1) (tag := 9) (bit := natBit) (inverse := natBit+1)
    (fun z hz => mem z (by simp only [literal, List.mem_append]; tauto))
  have s := live.tag (col := start+1) (tag := 10) (bit := natBit+2) (inverse := natBit+3)
    (fun z hz => mem z (by simp only [literal, List.mem_append]; tauto))
  by_contra! h
  have sum := live.poly (e := c natBit +ₑ c (natBit+2) -ₑ k 1) (mem _ (by simp [literal]))
  simp only [total, n.2 h.1, s.2 h.2] at sum
  exact (by decide : (0 : F) + 0 - 1 ≠ 0) sum

/-- Read the expression recorded by a concrete member and expose its constructor. -/
scoped macro "read_node " src:term " at " col:term " with " store:ident ", " live:ident
    " as " val:ident : tactic =>
  `(tactic|
    (obtain ⟨row, $val, ht, hx, hy, hz⟩ :=
       Apps.expr_at $store $live (start := $col) (by decide)
     have tag := kind_of_live $live (start := $col) (tag := $src) (by decide)
     simp [construct, ht, hx, hy, hz, tag, Core.Primitive.Literal.expr] at $(Lean.mkIdent val.getId):ident))

end VLean.K.Nested.Occur
