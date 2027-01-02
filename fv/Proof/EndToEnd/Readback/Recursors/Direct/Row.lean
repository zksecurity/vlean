import Proof.J0.AddressHeader
import Proof.EndToEnd.Readback.Recursors.Direct.Inventory
import Proof.EndToEnd.Readback.Recursors.Link

/-! A header row of a direct block links the addresses of its two slots. The
row computes one block root, whose header has one former, and binds both
addresses to one interface of this root. -/

set_option autoImplicit false
namespace VLean.EndToEnd.Recursors.Direct
open Swirl J0 K K.Expressions K.ExportCore
open K.LevelNorm (Member on)
open K.Judgment.Normal (Active)
open K.Family.Empty (open_setup headers_of_replay setupStep cols shifted)
open K.GroupedExport (logged_compressStep absorb_append)

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit
local infixl:65 " +ₑ " => Swirl.Expr.add
local infixl:65 " -ₑ " => Swirl.Expr.sub
local infixl:70 " *ₑ " => Swirl.Expr.mul

/-- The addresses at the only member of a block of one former. -/
theorem link_of_root {log : Log} {root interfaces bound parent child : J0.Digest} {u np : F}
    {rest : List J0.Digest}
    (block : Absorb log J0.zero ([52, u, np, 1, 0, 0, 0, 0] :: rest) root)
    (interface : Absorb log J0.zero [[58, 0, 0, 0, 0, 0, 0, 0], root, interfaces] bound)
    (former : Absorb log J0.zero [address![54, 0, 0, 0], bound] parent)
    (recursor : Absorb log J0.zero [address![54, 2, 0, 0], bound] child) :
    Link log parent child 0 :=
  ⟨bound, 1, 0, 0, ⟨root, interfaces, u, np, rest, interface, block⟩,
    .inl ⟨by decide, rfl, rfl⟩, former, recursor⟩

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {log : Log} {r : Frame} {m : Member}

/-- One slot of an active row: the slot is public, so its address opens to the
interface of the block root, and it is the address in the slot store. -/
theorem site_opening {x : Site} {root interfaces slot : Nat} {words : J0.Digest}
    (setup : History.Setup params log) (compress : UnitCompressLogged log events)
    (batch : Batch key params pvs heights traces events) (privacy : Privacy.checkInventory key = true)
    (live : Active params events m r) (zeros : ∀ e ∈ x.zeros m.selector root, e ∈ m.zeros)
    (reads : ∀ it ∈ x.reads m.selector root interfaces slot, it ∈ m.reads)
    (offset : x.stored = x.slot + 16) (header : Family.Empty.Header params log slot words) :
    Absorb log J0.zero [[58, 0, 0, 0, 0, 0, 0, 0], rowDigest r root, rowDigest r interfaces]
      (rowDigest r x.bound) ∧
    Absorb log J0.zero [words, rowDigest r x.bound] (Address.read traces (cell r.cur x.slot)) := by
  obtain ⟨_, replay⟩ := setup.replay
  have on_ : cell r.cur m.selector = 1 := live.live
  have isPublic : cell r.cur x.flag = 0 := Family.Empty.flag_unique batch privacy
    (live.request (bus := 127) (message := [c x.slot, c x.flag]) (reads _ (by simp [Site.reads])))
    (live.request (bus := 127) (message := [c x.slot, k 0]) (reads _ (by simp [Site.reads])))
  have visible : cell r.cur x.visible = 1 := by
    have z := live.poly (e := (k 1 +ₑ c x.flag *ₑ k (-1)) -ₑ c x.visible)
      (zeros _ (by simp [Site.zeros]))
    simp only [total, isPublic] at z
    grind
  have shift : (shifted x.bound x.shift).map (total params r) = rowDigest r x.bound := by
    simp only [shifted, List.map_map, Function.comp_def, total, rowDigest]
    refine List.map_congr_left fun i hi => ?_
    have z := live.poly
      (e := c x.flag *ₑ (c (root + i) +ₑ c (x.bound + i) *ₑ k (-1)) -ₑ c (x.shift + i))
      (zeros _ (List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨i, hi, rfl⟩))))
    simp only [total, isPublic] at z
    grind
  have stored : rowDigest r x.address = rowDigest r x.stored := by
    refine List.map_congr_left fun i hi => ?_
    exact live.column (rhs := c (x.stored + i))
      (zeros _ (List.mem_append_right _ (List.mem_map.mpr ⟨i, hi, rfl⟩)))
  have address : Address.read traces (cell r.cur x.slot) = rowDigest r x.stored := by
    have sent := live.record (bus := 7) (start := x.slot) (width := 24)
      (reads _ (by simp [Site.reads]))
    rw [offset]
    exact Address.read_slot (fields := L.cols r.cur (x.slot + 1) 23) batch sent
  have counted : total params r (c m.selector *ₑ c x.visible) = 1 := by simp [total, on_, visible]
  have first := open_setup (right := cols root) (out := x.start) (headers_of_replay replay).interface
    compress (by simp [cols]) counted (live.send (reads _ (by simp [Site.reads])))
  have second := logged_compressStep (gate := m.selector) (left := x.start) (right := interfaces)
    (out := x.bound) compress on_ (by
      simpa only [emit, GroupedExport.compressStep, total, on_, visible, one_mul] using
        live.send (reads { GroupedExport.compressStep m.selector x.start interfaces x.bound with
          count := c m.selector *ₑ c x.visible } (by simp [Site.reads])))
  have last := open_setup (count := c m.selector) (right := shifted x.bound x.shift) (out := x.address)
    header compress (by simp [shifted]) on_ (live.send (reads _ (by simp [Site.reads])))
  have body : (cols root).map (total params r) = rowDigest r root := by simp [cols, rowDigest, total]
  rw [body] at first
  rw [shift, stored, ← address] at last
  exact ⟨absorb_append first (.step second .done), last⟩

/-- The root of an active header row absorbs a block header with one former. -/
theorem root_opening {t : Rule} (compress : UnitCompressLogged log events)
    (live : Active params events (header t) r) :
    Absorb log J0.zero ([52, cell r.cur 10, 0, 1, 0, 0, 0, 0] :: [rowDigest r (205 + t.late)])
      (rowDigest r (238 + t.late)) := by
  have on_ : cell r.cur t.selector = 1 := live.live
  have sent := live.send (show GroupedExport.headerStep t.selector 52 10
    [k 0, k 1, k 0, k 0, k 0, k 0] (230 + t.late) ∈ (header t).reads from List.mem_cons_self ..)
  have event : ((2, J0.zero ++ [52, cell r.cur 10, 0, 1, 0, 0, 0, 0] ++ rowDigest r (230 + t.late)),
      (1 : F)) ∈ events := by
    simpa only [emit, GroupedExport.headerStep, List.map_append, List.map_replicate, List.map_cons,
      List.map_nil, total, J0.zero, on_, Limbs.exprs, rowDigest, List.map_map, Function.comp_def] using
      sent
  have call := compress _ _ _ (by decide) (by simp) (by simp [rowDigest]) event
  have feed : List.zipWith (· + ·) (rowDigest r (230 + t.late)) J0.zero = rowDigest r (230 + t.late) := by
    apply List.ext_getElem (by simp [rowDigest, J0.zero])
    intro i _ _
    simp only [J0.zero, List.getElem_zipWith, List.getElem_replicate, Fin.add_zero]
  rw [feed] at call
  exact .step call (.step (logged_compressStep compress on_
    (live.send (List.mem_cons_of_mem _ (List.mem_cons_self ..)))) .done)

/-- **The link of a header row.** -/
theorem link_of_row {t : Rule} (setup : History.Setup params log)
    (compress : UnitCompressLogged log events) (batch : Batch key params pvs heights traces events)
    (privacy : Privacy.checkInventory key = true) (live : Active params events (header t) r) :
    Link log (Address.read traces (cell r.cur 8)) (Address.read traces (cell r.cur 48)) 0 := by
  obtain ⟨_, replay⟩ := setup.replay
  have opened := headers_of_replay replay
  have former := site_opening (x := formerSite t) (interfaces := 294 + t.late) setup compress batch
    privacy live (fun _ mem => List.mem_append_left _ mem)
    (fun _ mem => List.mem_append_left _ (List.mem_append_right _ mem)) rfl opened.former
  have recursor := site_opening (x := recursorSite t) (interfaces := 294 + t.late) setup compress batch
    privacy live (fun _ mem => List.mem_append_right _ mem)
    (fun _ mem => List.mem_append_right _ mem) rfl opened.recursor
  have same := K.Slot.CtorPositions.absorb_functional setup.functional recursor.1 former.1
  exact link_of_root (root_opening compress live) former.1 former.2 (same ▸ recursor.2)

end VLean.EndToEnd.Recursors.Direct
