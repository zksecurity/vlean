import Proof.K.Family.Tele.Rows
import Proof.K.Slot.Type
import Spec.Rules.Families.Mutual

/-! A request on bus 65 states that one type of a staged block was formed
before the block. The row reads the slot of the type, finds it in the block,
checks that the type mentions no member of the block, and checks the type at
a rank below the block's first rank. -/

set_option autoImplicit false
namespace VLean.K.Family.Tele
open Swirl Core Core.Families
open Expressions hiding childDifference
open Judgment.Normal (Active provider_of_request childDifference)
open LevelNorm (on eq need natural)

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit
local infixl:65 " +ₑ " => Swirl.Expr.add
local infixl:70 " *ₑ " => Swirl.Expr.mul

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders} {Γ : Context}

/-- The facts of `adm-family-type` for the slot `s` of the block. The row's
request on bus 67 for the completion of the block's interval is recorded, not
interpreted: only the seal of the block provides it. -/
structure Formed (params : Array F) (events : List Event) (d : Decoders)
    (traces : List (Option Trace)) (Γ : Context) (block s last rank universes type : F) : Prop where
  /-- The slot holds an inductive type whose rank is the block's last rank. -/
  slot : ∃ (value hasValue ax : F) (tail : List F),
    ((7, s :: 4 :: universes :: type :: value :: hasValue :: ax :: last :: tail), (1 : F)) ∈ events
  /-- The block has an entry for the slot, without universe arguments. -/
  entry : ∃ i, Get (Arrays.readArray d traces block) i (.const (d.slot s) [])
  /-- The interval of the block starts at the row's rank. -/
  span : ((59, [1, block, rank, last]), (1 : F)) ∈ events
  positive : 0 < rank.val
  staged : rank.val < last.val
  bounded : last.val < 2 ^ 28
  done : ((67, [block, rank, last]), (1 : F)) ∈ events
  independent : Occurs (readExpr d traces type) (Arrays.readArray d traces block) false
  formed : ∃ u, HasSort Γ (readExpr d traces type) u

/-- A request on bus 65 has these facts in every context that interprets the
judgments below the block's first rank. -/
theorem formed_of_request (sup : Support key params pvs heights traces events d)
    (checked : checkFormation key = true) (spans : Spans.checkInventory key = true)
    (levels : d.readLevels = Arrays.readLevels traces) {block s last rank : F}
    (sent : ((65, [block, s, last, rank]), (1 : F)) ∈ events)
    (below : Point.Below key params pvs traces events (d.reading traces) Γ rank.val) :
    ∃ universes type, Formed params events d traces Γ block s last rank universes type := by
  have store := sup.store
  obtain ⟨m, among, r, live, message⟩ := provider_of_request store.batch
    (Bool.and_eq_true_iff.mp checked).1 (by decide : 65 ≠ 2) sent
  simp only [List.mem_cons, List.not_mem_nil, or_false] at among
  subst among
  simp only [formation, List.map_cons, List.map_nil, total, List.cons.injEq, and_true] at message
  obtain ⟨rfl, rfl, rfl, rfl⟩ := message
  have span := live.request (bus := 59) (message := [k 1, c 17, c 72, c 60]) (by decide)
  obtain ⟨positive, staged, bounded⟩ := Spans.staged_bounds store.batch spans span
  refine ⟨cell r.cur 26, cell r.cur 27, ?_, ?_, span, positive, staged, bounded,
    live.request (bus := 67) (message := [c 17, c 72, c 60]) (by decide),
    sup.absent (live.request (bus := 47) (message := [c 27, c 17, k 0]) (by decide)), ?_⟩
  · have slot := live.record (bus := 7) (start := 24) (width := 24) (by decide)
    have kind := live.column (col := 25) (rhs := k 4) (by decide)
    have final := live.column (col := 31) (rhs := c 60) (by decide)
    simp only [total] at kind final
    refine ⟨cell r.cur 28, cell r.cur 29, cell r.cur 30, L.cols r.cur 32 16, ?_⟩
    rw [← kind, ← final]
    exact slot
  · have get := Arrays.get store.batch store.arrays sup.gets
      (live.request (bus := 8) (message := [c 17, c 57, c 48]) (by decide)) (readExpr d traces)
    have constant := Judgment.Normal.const_read store (live.expr (start := 48) (by decide))
      (live.column (col := 49) (rhs := k 3) (by decide))
    have empty : d.readLevels (cell r.cur 51) = [] := by
      have view := Arrays.view (b := .level) (id := cell r.cur 51) (len := cell r.cur 80)
        store.batch store.arrays
        (live.request (bus := 6) (message := [c 51, c 77, c 78, c 79, c 80, c 81]) (by decide))
      have zero := live.poly (e := c 80) (by decide)
      simp only [total] at zero
      rw [levels, ← List.length_eq_zero_iff]
      simpa [Arrays.readLevels, zero] using view.length
    rw [live.column (col := 50) (rhs := c 24) (by decide), empty] at constant
    simp only [total] at constant get ⊢
    rw [constant] at get
    exact ⟨_, get⟩
  · have request := live.request (bus := 18) (message := [c 27, c 8, c 82]) (by decide)
    obtain ⟨bound, provider⟩ := sup.routing.ranked (bus := 18)
      (pre := [cell r.cur 27, cell r.cur 8]) (by decide) request
    have lt := live.child_lt (parent := 72) (child := 82) (lo := 83) (hi := 84) (by decide)
      (by decide) bound
    have reduces := reduces_of_live sup live (parent := 72) (source := 8) (target := 63)
      (child := 88) (lo := 89) (bit := 85) (gate := 87) (difference := c 8 +ₑ c 63 *ₑ k (-1))
      (by decide) (by decide) (fun h => by simp only [total] at h; grind) (by decide) (by decide) below
    have record := (live.expr (start := 63) (by decide)).fields
    rw [live.column (col := 64) (rhs := k 2) (by decide)] at record
    rw [sort_of_request store record] at reduces
    exact ⟨_, _, below.check lt provider, reduces⟩

/-! ### The premises of the family rules -/

theorem sameSlots_map {α : Type} (index : α → Nat) (f g : α → List Level) (xs : List α) :
    SameSlots (xs.map fun x => .const (index x) (f x)) (xs.map fun x => .const (index x) (g x)) := by
  induction xs using List.reverseRecOn with
  | nil => exact .nil
  | append_singleton xs x ih =>
    simp only [List.map_append, List.map_singleton]
    exact .snoc ih _ _ _

/-- The stored array of a block: one entry for each member, in order. -/
def ReadsBlock (d : Decoders) (traces : List (Option Trace)) (block : F) (b : Block) : Prop :=
  Arrays.readArray d traces block = b.members.map fun m => .const m.former.index []

theorem ReadsBlock.heads {block : F} {b : Block} (reads : ReadsBlock d traces block b) :
    SameSlots (Arrays.readArray d traces block) (blockHeads b) := by
  rw [reads]
  exact sameSlots_map _ _ _ _

variable {b : Block} {m : Families.Member} {block s last rank universes type : F}

/-- The premises `formed` and `independent` of `MutualFamily` for one member. -/
theorem Formed.mutual (h : Formed params events d traces Γ block s last rank universes type)
    (reads : ReadsBlock d traces block b) (same : m.former.type = readExpr d traces type) :
    (∃ u, HasSort Γ m.former.type u) ∧ Occurs m.former.type (blockHeads b) false := by
  rw [same]
  exact ⟨h.formed, h.independent.of_sameSlots reads.heads⟩

/-- The premises `formed` and `independent` of `IndexedMember`. -/
theorem Formed.indexed (h : Formed params events d traces Γ block s last rank universes type)
    (single : b.members = [m]) (reads : ReadsBlock d traces block b)
    (same : m.former.type = readExpr d traces type) :
    (∃ u, HasSort Γ m.former.type u) ∧
      Occurs m.former.type [.const m.former.index []] false := by
  have absent := h.independent
  rw [reads, single] at absent
  exact ⟨same ▸ h.formed, same ▸ absent⟩

/-- The type that the row provides on bus 24 is one of the types of the
context in which the rest of the block is checked. -/
theorem provisional_type {roles : Roles} (member : m ∈ b.members)
    (index : m.former.index = d.slot s) (arity : b.numUniverses = universes.val)
    (same : m.former.type = readExpr d traces type) :
    (withTypes Γ b roles b.formers).1.constType (d.slot s) universes.val (readExpr d traces type)
      rank.val := by
  obtain ⟨i, at_i⟩ := List.mem_iff_getElem?.mp member
  refine .inr ⟨⟨m.former, .former i, b.numUniverses⟩, ?_, index, arity, same⟩
  exact List.mem_map.mpr ⟨(m, i), List.mem_zipIdx_iff_getElem?.mpr at_i, rfl⟩

end VLean.K.Family.Tele
