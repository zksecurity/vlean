import Proof.K.History.Evidence.Direct.Loop

/-! The addresses behind one row of a direct block.

A constructor row of AIR 214 requests the header of its block (bus 52) and
computes the address of its constructor from the root in this request. The row
of AIR 213 that answers computes the address of the former from the same root,
at the same rank. So the two addresses open to one payload, and the ordinal in
the address of the constructor is the one that the row computes.

A header row opens the address of the former as the member zero of a block
root whose header has one former, no parameters and the universe count in the
record of the former. -/

set_option autoImplicit false
namespace VLean.K.History.Direct
open Swirl J0 Expressions ExportCore
open LevelNorm (Member)
open Judgment.Normal (Active provider_of_request)
open Nested.Publication (digest digest_total flag_unique)
open Nested.Formation.SourceGroup (MemberAddress blockHeader)
open Family.Parent (PairAt directChild directCtors directParent directParents directFormer active_block
  active_with)

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event} {log : Log}
  {r : Frame} {arena : Nat → Vector F 8}

/-- **The pair of a constructor row.** The former in the key of the row and the
constructor of the row have paired addresses at the ordinal of the row. -/
theorem pair_of_row (batch : Expressions.Batch key params pvs heights traces events)
    (checked : Family.Parent.checkInventory key = true) (header : Nested.Header.checkInventory key = true)
    (privacy : Privacy.checkInventory key = true) (replay : SetupReplay arena params log)
    (compress : UnitCompressLogged log events) (functional : Functional log) {b : Family.Parent.Block}
    (listed : b ∈ directCtors) (h : Active params events (directChild b) r) :
    PairAt log (Address.read traces (cell r.cur 4)) (Address.read traces (cell r.cur 13))
      (total params r b.ordinal).val := by
  simp only [Family.Parent.checkInventory, Bool.and_eq_true] at checked
  have shape : b.direct = false ∧ b.slot = 13 ∧ b.role = 1 ∧ b.member = k 0 := by
    simp only [directCtors, List.mem_cons, List.not_mem_nil, or_false] at listed
    rcases listed with rfl | rfl | rfl <;> exact ⟨rfl, rfl, rfl, rfl⟩
  obtain ⟨plain, slot, role, member⟩ := shape
  have asked := h.request (bus := 52)
    (message := [c 4, c 5, c 6, c 7, c 8, c 12, c 11, c b.rank, c 20] ++ digest b.root)
    (List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have isPublic := h.request (bus := 127) (message := [c 13, k 0])
    (List.mem_append_right _ List.mem_cons_self)
  have ctor := b.placed (by intro h; rw [plain] at h; cases h) batch replay compress (active_with h)
  rw [slot, role, member] at ctor
  have zero := flag_unique batch privacy ctor.privacy isPublic
  have conclude : ∀ {gate late mult eliminator : Nat} {prop : F} {s : Frame},
      Active params events (directParent gate late mult eliminator prop) s →
      (directParent gate late mult eliminator prop).message.map (total params s) =
        ([c 4, c 5, c 6, c 7, c 8, c 12, c 11, c b.rank, c 20] ++ digest b.root).map (total params r) →
      PairAt log (Address.read traces (cell r.cur 4)) (Address.read traces (cell r.cur 13))
        (total params r b.ordinal).val := by
    intro gate late mult eliminator prop s parent msg
    simp only [directParent, List.map_cons, total, digest_total, List.cons_append, List.nil_append,
      List.cons.injEq] at msg
    obtain ⟨own, _, _, _, _, _, _, rank, _, root⟩ := msg
    have former := (directFormer gate late).placed (fun _ => ⟨rfl, rfl, rfl⟩) batch replay compress
      (active_block parent rfl rfl fun _ mem => List.mem_append_left _ mem)
    have shown := parent.request (bus := 127) (message := [c 8, k 0])
      (List.mem_append_right _ List.mem_cons_self)
    have zero' := flag_unique batch privacy former.privacy shown
    simp only [directFormer, total] at former zero' zero
    rw [own, rank, root, zero'] at former
    simp only [total] at ctor
    rw [zero] at ctor
    obtain ⟨x, left, openedX⟩ := former.opened
    obtain ⟨y, right, openedY⟩ := ctor.opened
    obtain rfl := left.unique batch checked.1.1.1 header functional right
    refine ⟨0, x, openedX, ?_⟩
    rw [show ofNat (total params r b.ordinal).val = total params r b.ordinal from
      Fin.ext (Nat.mod_eq_of_lt (total params r b.ordinal).isLt)]
    exact openedY
  obtain ⟨m, among, s, parent, msg⟩ := provider_of_request batch checked.1.2 (by decide) asked
  simp only [directParents, List.mem_cons, List.not_mem_nil, or_false] at among
  rcases among with rfl | rfl <;> exact conclude parent msg

/-- **The root of a header row.** The former of the row is the only member of a
block root. The universe count in the header of this root is the one in the
record of the slot of the former. -/
theorem root_of_row (setup : History.Setup params log) (compress : UnitCompressLogged log events)
    (batch : Expressions.Batch key params pvs heights traces events) (privacy : Privacy.checkInventory key = true)
    {t : EndToEnd.Recursors.Direct.Rule} (live : Active params events (EndToEnd.Recursors.Direct.header t) r) :
    ∃ (root interfaces spec : Digest) (u : F) (tail : List F),
      Absorb log zero (blockHeader u 0 1 :: [spec]) root ∧
      MemberAddress log root interfaces 0 (Address.read traces (cell r.cur 8)) ∧
      ((7, cell r.cur 8 :: cell r.cur 9 :: u :: tail), (1 : F)) ∈ events := by
  open EndToEnd.Recursors.Direct in
  obtain ⟨_, replay⟩ := setup.replay
  have site := site_opening (x := formerSite t) (interfaces := 294 + t.late) setup compress batch privacy
    live (fun _ mem => List.mem_append_left _ mem)
    (fun _ mem => List.mem_append_left _ (List.mem_append_right _ mem)) rfl
    (Family.Empty.headers_of_replay replay).former
  have sent := live.record (bus := 7) (start := 8) (width := 24) (List.mem_append_left _
    (List.mem_append_right _ (List.mem_cons_self ..)))
  exact ⟨_, _, _, cell r.cur 10, L.cols r.cur 11 21, root_opening compress live,
    ⟨_, site.1, site.2⟩, sent⟩

end VLean.K.History.Direct
