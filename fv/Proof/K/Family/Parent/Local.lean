import Proof.K.Family.Parent.Inventory

/-! The parent of a constructor that a staged or a direct block admits.

The constructor's row requests the bus that the row of its inductive type
provides. The two rows have the same rank, root and member index, and the
same privacy flag. -/

set_option autoImplicit false
namespace VLean.K.Family.Parent
open Swirl J0 Expressions ExportCore
open LevelNorm (Member need)
open Judgment.Normal (Active provider_of_request)
open Nested.Publication (digest digest_total flag_unique)

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event} {log : Log}
  {r : Frame} {arena : Nat → Vector F 8}

/-- The constructor of a staged block. -/
theorem staged_parent (batch : Batch key params pvs heights traces events)
    (checked : checkInventory key = true) (header : Nested.Header.checkInventory key = true)
    (privacy : Privacy.checkInventory key = true) (replay : SetupReplay arena params log)
    (compress : UnitCompressLogged log events) (functional : Functional log)
    (h : Active params events stagedChild r) :
    ∃ p, Paired log traces events (cell r.cur 166) p (cell r.cur 424) := by
  simp only [checkInventory, Bool.and_eq_true] at checked
  have asked := h.request (bus := 70) (message := Seal.ctorContext.map c) (by decide)
  obtain ⟨m, among, s, parent, msg⟩ := provider_of_request batch checked.1.1.2 (by decide) asked
  obtain rfl := List.mem_singleton.mp among
  simp only [stagedParent, Seal.familyContext, Seal.ctorContext, List.map_cons, List.map_nil, total,
    List.cons.injEq, and_true] at msg
  have ctor := stagedCtor.placed (by intro h; cases h) batch replay compress (active_with h)
  have former := stagedFormer.placed (by intro h; cases h) batch replay compress
    (active_block parent rfl rfl fun _ mem => List.mem_append_left _ mem)
  have id : cell s.cur 29 = cell r.cur 38 := by grind
  have rank : cell s.cur 372 = cell r.cur 424 := by grind
  have member : cell s.cur 89 = cell r.cur 148 := by grind
  have root : rowDigest s 425 = rowDigest r 431 := by
    simp only [rowDigest, List.range_succ, List.range_zero, List.nil_append, List.cons_append,
      List.map_cons, List.map_nil, Nat.reduceAdd, List.cons.injEq, and_true]
    grind
  have ofFormer := h.request (bus := 127) (message := [c 38, c 429]) (by decide)
  have ofCtor := h.request (bus := 127) (message := [c 166, c 429]) (by decide)
  have shown : ((127, [cell r.cur 38, cell s.cur 606]), (1 : F)) ∈ events := by
    rw [← id]
    exact former.privacy
  have flags : cell s.cur 606 = cell r.cur 621 :=
    (flag_unique batch privacy shown ofFormer).trans
      (flag_unique batch privacy ofCtor ctor.privacy)
  refine ⟨cell s.cur 29, paired_of_placed batch checked.1.1.1 header functional
    (member := cell r.cur 148) (ordinal := cell r.cur 163) (flag := cell r.cur 621)
    (root := rowDigest r 431) ?_ ctor⟩
  have same := former
  simp only [stagedFormer, total] at same
  rwa [rank, member, root, flags] at same

/-- A constructor of a directly admitted family. -/
theorem direct_parent (batch : Batch key params pvs heights traces events)
    (checked : checkInventory key = true) (header : Nested.Header.checkInventory key = true)
    (privacy : Privacy.checkInventory key = true) (replay : SetupReplay arena params log)
    (compress : UnitCompressLogged log events) (functional : Functional log) {b : Block}
    (listed : b ∈ directCtors) (h : Active params events (directChild b) r) :
    ∃ p, Paired log traces events (cell r.cur 13) p (cell r.cur b.rank) := by
  simp only [checkInventory, Bool.and_eq_true] at checked
  have shape : b.direct = false ∧ b.slot = 13 ∧ b.role = 1 ∧ b.member = k 0 := by
    simp only [directCtors, List.mem_cons, List.not_mem_nil, or_false] at listed
    rcases listed with rfl | rfl | rfl <;> exact ⟨rfl, rfl, rfl, rfl⟩
  obtain ⟨plain, slot, role, member⟩ := shape
  have asked := h.request (bus := 52)
    (message := [c 4, c 5, c 6, c 7, c 8, c 12, c 11, c b.rank, c 20] ++ digest b.root)
    (List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have isPublic := h.request (bus := 127) (message := [c 13, k 0])
    (List.mem_append_right _ List.mem_cons_self)
  obtain ⟨m, among, s, parent, msg⟩ := provider_of_request batch checked.1.2 (by decide) asked
  have ctor := b.placed (by intro h; rw [plain] at h; cases h) batch replay compress (active_with h)
  rw [slot, role, member] at ctor
  have zero := flag_unique batch privacy ctor.privacy isPublic
  have conclude : ∀ {gate late mult eliminator : Nat} {prop : F},
      Active params events (directParent gate late mult eliminator prop) s →
      (directParent gate late mult eliminator prop).message.map (total params s) =
        ([c 4, c 5, c 6, c 7, c 8, c 12, c 11, c b.rank, c 20] ++ digest b.root).map (total params r) →
      ∃ p, Paired log traces events (cell r.cur 13) p (cell r.cur b.rank) := by
    intro gate late mult eliminator prop parent msg
    simp only [directParent, List.map_cons, total, digest_total, List.cons_append, List.nil_append,
      List.cons.injEq] at msg
    obtain ⟨_, _, _, _, _, _, _, rank, _, root⟩ := msg
    have former := (directFormer gate late).placed (fun _ => ⟨rfl, rfl, rfl⟩) batch replay compress
      (active_block parent rfl rfl fun _ mem => List.mem_append_left _ mem)
    have shown := parent.request (bus := 127) (message := [c 8, k 0])
      (List.mem_append_right _ List.mem_cons_self)
    have zero' := flag_unique batch privacy former.privacy shown
    simp only [directFormer, total] at former zero' zero
    rw [rank, root, zero'] at former
    simp only [total] at ctor
    rw [zero] at ctor
    exact ⟨_, paired_of_placed batch checked.1.1.1 header functional former ctor⟩
  simp only [directParents, List.mem_cons, List.not_mem_nil, or_false] at among
  rcases among with rfl | rfl <;> exact conclude parent msg

end VLean.K.Family.Parent
