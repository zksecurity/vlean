import Proof.J0.AddressHeader
import Proof.K.Slot.CtorPositions.Inventory
import Proof.K.Address
import Proof.K.Imports

/-! The provider row of a constructor-owner request.

A unit request `[ctor, former, ordinal]` on bus 86 has a selected row of AIR 226.
The row reads the slot record of the former with kind 4 and that of the constructor
with kind 5. Its two address lookups tie the addresses of these records to two
openings in the oracle log, which share the member index and the block root. -/

set_option autoImplicit false
namespace VLean.K.Slot.CtorPositions
open Swirl J0 Expressions
open Judgment.Normal (Active)

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {log : Log} {r : Frame}

/-- The facts of one constructor-owner request. The two addresses are those of the
slot records, read by `Address.read`. -/
structure Owner (log : Log) (traces : List (Option Trace)) (events : List Event)
    (kid parent j : F) : Prop where
  formerSlot : ∃ tail, ((7, parent :: 4 :: tail), (1 : F)) ∈ events
  ctorSlot : ∃ tail, ((7, kid :: 5 :: tail), (1 : F)) ∈ events
  privacy : ∃ flag, ((127, [parent, flag]), (1 : F)) ∈ events ∧
    ((127, [kid, flag]), (1 : F)) ∈ events
  opened : ∃ (member : F) (root : Digest), member.val < 2 ^ 28 ∧ root.length = 8 ∧
    Absorb log zero [address![54, 0, member, 0], root] (Address.read traces parent) ∧
    Absorb log zero [address![54, 1, member, j], root] (Address.read traces kid)
  ordinal : j.val < 2 ^ 28

private theorem header_call (compress : UnitCompressLogged log events)
    (live : Active params events ctorOwner r) {role member ordinal : Swirl.Expr} {state : Nat}
    (mem : headerStep role member ordinal state ∈ ctorOwner.reads) :
    (⟨zero, address![54, total params r role, total params r member, total params r ordinal],
      L.cols r.cur state 8⟩ : Call) ∈ log := by
  have sent := live.request (bus := 2) mem
  have event : ((2, zero ++ address![54, total params r role, total params r member,
      total params r ordinal] ++ L.cols r.cur state 8), (1 : F)) ∈ events := by
    simpa only [List.map_append, List.map_replicate, List.map_cons, List.map_nil, List.map_map,
      Function.comp_def, total, zero, L.cols] using sent
  have call := compress _ _ _ (by simp [zero]) (by simp) (by simp) event
  have feed : List.zipWith (· + ·) (L.cols r.cur state 8) zero = L.cols r.cur state 8 := by
    apply List.ext_getElem (by simp [zero])
    intro i _ _
    simp only [zero, List.getElem_zipWith, List.getElem_replicate, Fin.add_zero]
  rwa [feed] at call

private theorem root_call (compress : UnitCompressLogged log events)
    (live : Active params events ctorOwner r) {state out : Nat}
    (mem : rootStep state out ∈ ctorOwner.reads) :
    (⟨L.cols r.cur state 8, L.cols r.cur 59 8, L.cols r.cur out 8⟩ : Call) ∈ log := by
  have sent := live.request (bus := 2) mem
  let raw : List F := (List.range 8).map fun i =>
    cell r.cur (state + i) * (-1) + cell r.cur (out + i)
  have event : ((2, L.cols r.cur state 8 ++ L.cols r.cur 59 8 ++ raw), (1 : F)) ∈ events := by
    simpa only [List.map_append, List.map_map, Function.comp_def, total, L.cols, raw] using sent
  have call := compress _ _ _ (by simp) (by simp) (by simp [raw]) event
  have feed : List.zipWith (· + ·) raw (L.cols r.cur state 8) = L.cols r.cur out 8 := by
    apply List.ext_getElem (by simp [raw])
    intro i hi _
    simp only [raw, L.cols, List.getElem_zipWith, List.getElem_map, List.getElem_range,
      List.getElem_range', Nat.one_mul]
    grind
  rwa [feed] at call

private theorem address_of_read (batch : Batch key params pvs heights traces events)
    (addresses : Address.checkInventory key = true) (live : Active params events ctorOwner r)
    {slot digest : Nat} (mem : addressRead slot digest ∈ ctorOwner.reads) :
    Address.read traces (cell r.cur slot) = L.cols r.cur digest 8 := by
  have sent := live.request (bus := 28) mem
  have event : ((28, cell r.cur slot :: L.cols r.cur digest 8), (1 : F)) ∈ events := by
    simpa only [List.map_cons, List.map_map, Function.comp_def, total, L.cols] using sent
  exact Address.read_address batch addresses event

/-- The provider row of a constructor-owner request reads a former and a constructor
slot, and opens both addresses at one member index and one block root. -/
theorem owner_of_request (batch : Batch key params pvs heights traces events)
    (checked : checkInventory key = true) (addresses : Address.checkInventory key = true)
    (compress : UnitCompressLogged log events) {kid parent j : F}
    (sent : ((86, [kid, parent, j]), (1 : F)) ∈ events) : Owner log traces events kid parent j := by
  obtain ⟨m, among, r, live, msg⟩ :=
    Judgment.Normal.provider_of_request batch checked (by decide) sent
  obtain rfl := List.mem_singleton.mp among
  simp only [ctorOwner, List.map_cons, List.map_nil, total, List.cons.injEq, and_true] at msg
  obtain ⟨rfl, rfl, rfl⟩ := msg
  have formerKind : cell r.cur 6 = 4 := live.column (col := 6) (rhs := k 4) (by decide)
  have ctorKind : cell r.cur 36 = 5 := live.column (col := 36) (rhs := k 5) (by decide)
  have formerRead := live.record (bus := 7) (start := 5) (width := 24) (by decide)
  have ctorRead := live.record (bus := 7) (start := 35) (width := 24) (by decide)
  change ((7, cell r.cur 5 :: cell r.cur 6 :: L.cols r.cur 7 22), (1 : F)) ∈ events at formerRead
  change ((7, cell r.cur 35 :: cell r.cur 36 :: L.cols r.cur 37 22), (1 : F)) ∈ events at ctorRead
  rw [formerKind] at formerRead
  rw [ctorKind] at ctorRead
  have formerAddress := address_of_read batch addresses live (slot := 5) (digest := 76) (by decide)
  have ctorAddress := address_of_read batch addresses live (slot := 35) (digest := 92) (by decide)
  have formerHeader := header_call compress live (role := k 0) (member := c 29) (ordinal := k 0)
    (state := 68) (by decide)
  have ctorHeader := header_call compress live (role := k 1) (member := c 29) (ordinal := c 32)
    (state := 84) (by decide)
  have formerRoot := root_call compress live (state := 68) (out := 76) (by decide)
  have ctorRoot := root_call compress live (state := 84) (out := 92) (by decide)
  exact {
    formerSlot := ⟨_, formerRead⟩
    ctorSlot := ⟨_, ctorRead⟩
    privacy := ⟨cell r.cur 67, live.request (bus := 127) (message := [c 5, c 67]) (by decide),
      live.request (bus := 127) (message := [c 35, c 67]) (by decide)⟩
    opened := ⟨cell r.cur 29, L.cols r.cur 59 8, live.natBound (col := 29) (by decide), by simp,
      formerAddress ▸ .step formerHeader (.step formerRoot .done),
      ctorAddress ▸ .step ctorHeader (.step ctorRoot .done)⟩
    ordinal := live.natBound (col := 32) (by decide) }

#print axioms owner_of_request

end VLean.K.Slot.CtorPositions
