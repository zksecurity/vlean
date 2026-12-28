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

theorem excluded_of_live (live : Active params events m r) {start flag : Nat} {tag : F}
    (mem : ∀ z ∈ excludedKind m.selector start tag flag, z ∈ m.zeros) :
    cell r.cur (start+1) ≠ tag := by
  intro same
  have one := (live.tag (col := start+1) (bit := flag) (inverse := flag+1)
    (fun z hz => mem z (by simp [excludedKind, hz]))).1 same
  have zero := live.poly (e := c flag) (mem _ (by simp [excludedKind]))
  exact (by decide : (1 : F) ≠ 0) (one.symm.trans zero)

theorem compare_splits_of_live (live : Active params events m r) {flag : Nat}
    {left right : F} {ltDiff geDiff : Swirl.Expr}
    (zeros : ∀ z ∈ compareZeros m.selector flag, z ∈ m.zeros)
    (ltSplit : ⟨c m.selector *ₑ c (flag+1), ltDiff, flag+2, flag+3⟩ ∈ m.splits)
    (geSplit : ⟨c m.selector *ₑ (k 1 +ₑ c (flag+1) *ₑ k (-1)), geDiff, flag+4, flag+5⟩ ∈ m.splits)
    (ltEq : total params r ltDiff = right - left - 1)
    (geEq : total params r geDiff = left - right)
    (smallL : left.val < 2 ^ 28) (smallR : right.val < 2 ^ 28) :
    cell r.cur flag = bit (decide (left.val < right.val)) := by
  have bool := live.poly (e := c flag *ₑ (k (-1) +ₑ c flag)) (zeros _ (by simp [compareZeros]))
  have copy := live.poly (e := c flag -ₑ c (flag+1)) (zeros _ (by simp [compareZeros]))
  simp only [total] at bool copy
  have copyEq : cell r.cur flag = cell r.cur (flag+1) := by grind
  have polynomial : cell r.cur flag * (cell r.cur flag - 1) = 0 := by grind
  rcases babyBear_bit _ polynomial with zero | one
  · have off : cell r.cur (flag+1) = 0 := copyEq.symm.trans zero
    have gap := live.bound geSplit (by simp [total, live.live, off])
    have le := le28 smallR gap geEq
    simp [zero, Nat.not_lt_of_ge le, bit]
  · have on : cell r.cur (flag+1) = 1 := copyEq.symm.trans one
    have gap := live.bound ltSplit (by simp [total, live.live, on])
    have lt := Instantiation.lt_of_split smallL gap ltEq
    simp [one, lt, bit]

theorem compare_of_live (live : Active params events m r) {flag left right : Nat}
    (zeros : ∀ z ∈ compareZeros m.selector flag, z ∈ m.zeros)
    (splits : ∀ s ∈ compareSplits m.selector flag left right, s ∈ m.splits)
    (smallL : (cell r.cur left).val < 2 ^ 28) (smallR : (cell r.cur right).val < 2 ^ 28) :
    cell r.cur flag = bit (decide ((cell r.cur left).val < (cell r.cur right).val)) :=
  compare_splits_of_live live zeros
    (ltDiff := k (-1) +ₑ c left *ₑ k (-1) +ₑ c right) (geDiff := c left +ₑ c right *ₑ k (-1))
    (splits _ (by simp [compareSplits])) (splits _ (by simp [compareSplits]))
    (by simp only [total]; grind) (by simp only [total]; grind) smallL smallR

/-- The selected constant slots of the expression array used by IndMember. -/
def constantSlots (xs : List VLean.Expr) : List Nat :=
  xs.filterMap fun e => match e with | .const slot _ => some slot | _ => none

noncomputable abbrev readSlots (d : Decoders) (traces : List (Option Trace)) (xs : F) : List Nat :=
  constantSlots (Arrays.readArray d traces xs)

noncomputable abbrev readNames (names : Names) (d : Decoders) (traces : List (Option Trace)) (xs : F) :
    List ConLeche.Name := (readSlots d traces xs).map names.constant

/-- The only external occurrence semantics used here: a unit IndMember
request must return the Boolean membership of the decoded slot. -/
def IndMemberReads (events : List Event) (slot : F → Nat) (readArray : F → List VLean.Expr) : Prop :=
  ∀ {s xs b : F}, ((46, [s, xs, b]), (1 : F)) ∈ events →
    b = bit ((constantSlots (readArray xs)).contains (slot s))

theorem indMemberReads_satisfiable :
    ∃ (events : List Event) (slot : F → Nat) (readArray : F → List VLean.Expr),
      ((46, [1, 3, 1]), (1 : F)) ∈ events ∧ ((46, [2, 3, 0]), (1 : F)) ∈ events ∧
        IndMemberReads events slot readArray := by
  refine ⟨[((46, [1, 3, 1]), 1), ((46, [2, 3, 0]), 1)], Fin.val,
    fun _ => [.const 1 []], by decide, by decide, ?_⟩
  intro s xs b sent
  simp only [List.mem_cons, Prod.mk.injEq, List.cons.injEq, List.not_mem_nil, or_false] at sent
  rcases sent with ⟨⟨_, rfl, rfl, rfl, _⟩, _⟩ | ⟨⟨_, rfl, rfl, rfl, _⟩, _⟩ <;> decide

theorem contains_names (names : Names) (injective : Function.Injective names.constant)
    (slots : List Nat) (slot : Nat) :
    (slots.map names.constant).contains (names.constant slot) = slots.contains slot := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.contains_iff_mem, List.mem_map]
  exact ⟨fun ⟨_, mem, e⟩ => injective e ▸ mem, fun mem => ⟨_, mem, rfl⟩⟩

end VLean.K.Nested.Occur
