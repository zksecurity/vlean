import Proof.K.Family.Parent.Address
import Proof.K.Family.Parent.BlockDigest
import Proof.K.Nested.Publication
import Proof.K.Nested.Publication.Determinism

/-! The parent of a constructor of a nested block.

A constructor's row and the row of its inductive type publish entries of the
same header tables. Each row requests the root of the block on its own. The
root opens to the names and to the relative type digests of the tables. A slot
has one name and bus 55 gives one digest for each type, so both rows have the
same root. -/

set_option autoImplicit false
namespace VLean.K.Family.Parent
open Swirl J0 Expressions ExportCore
open Judgment.Normal (Active)
open Slot.CtorPositions (absorb_functional)
open Nested.Publication
open Nested.Header (Row hdr Recovers Tables MemData CtorData tables_of_read ofNat_val)

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event} {log : Log}
  {r ra : Frame} {arena : Nat → Vector F 8}

private theorem entry_ctor {T : Tables} {i n kind slot arity type : F}
    (h : Nested.Publication.Entry r T 1 i n kind slot arity type) : kind = 5 ∧ ∃ x, T.members[i.val]? = some x := by
  generalize role : (1 : F) = one at h
  cases h with
  | former | recursor => exact absurd role (by decide)
  | ctor at_ _ => exact ⟨rfl, _, at_⟩

private theorem entry_former {T : Tables} {i n kind slot arity type : F}
    (h : Nested.Publication.Entry r T 0 i n kind slot arity type) : kind = 4 := by
  generalize role : (0 : F) = zero at h
  cases h with
  | ctor | recursor => exact absurd role (by decide)
  | former => rfl

section
variable (batch : Batch key params pvs heights traces events)
  (relative : BlockDigest.checkInventory key = true) (inv : Judgment.Inventory key)
  (replay : SetupReplay arena params log) (functional : Functional log)
  (compress : UnitCompressLogged log events)
include batch relative inv replay functional compress

theorem blockHashes : BlockHashes events :=
  fun left right => BlockDigest.block_unique batch relative inv replay functional compress left right

/-- The constructor of a nested block. -/
theorem nested_parent (checked : Nested.Publication.checkInventory key = true)
    (interface : checkInterface key = true) (live : Active params events publishCtor ra) :
    ∃ p, Paired log traces events (cell ra.cur 74) p (cell ra.cur 258) := by
  have header := header_checked checked
  obtain ⟨j, r, T, row, block, first, tables, _⟩ := tables_of_read batch header (live.request (bus := 222)
    (message := [c 67, c 116, c 179, c 173, c 158, c 140, c 137, c 161, c 143, c 167, c 146, c 155, c 164, c 170,
      c 236, c 251, c 131, c 239]) (List.mem_append_left _ (by decide)))
  obtain ⟨own, rank⟩ := original_ctor batch checked compress replay row tables live
    block.symm first.symm
  have entry := own.entry
  obtain ⟨_, _, _, _, at_, record, _⟩ := entry
  obtain ⟨rfl, _, at_⟩ := entry_ctor at_
  obtain ⟨rp, start⟩ := recursor_rows batch checked row tables
    (Nat.lt_of_lt_of_le (List.getElem?_eq_some_iff.mp at_).1 (members_le row tables))
  rw [ofNat_val] at start
  rcases start with ⟨parent, block', first', index⟩ | ⟨aux, block', first', index⟩
  · have former := original_former batch checked compress replay row tables
      inv.arrays inv.get parent block' first'
    obtain ⟨_, _, _, _, at', record', _⟩ := former.entry
    obtain rfl := entry_former at'
    obtain ⟨_, _, _, slot⟩ := slot_at live (start := 74) (List.mem_append_left _ (by decide))
    obtain ⟨_, _, _, slot'⟩ := slot_at parent (start := 74) (List.mem_append_left _ (by decide))
    have address : Address.read traces (cell ra.cur 74) = rowDigest ra 90 := by
      rw [Address.read_slot batch slot]; simp [rowDigest, List.range_succ]
    have address' : Address.read traces (cell rp.cur 74) = rowDigest rp 90 := by
      rw [Address.read_slot batch slot']; simp [rowDigest, List.range_succ]
    obtain ⟨root, _, opened, interfaces, bound, sent, payload, opens⟩ := own.opens
    obtain ⟨root', _, opened', interfaces', bound', sent', payload', opens'⟩ := former.opens
    obtain rfl := RootOpens.same batch (blockHashes batch relative inv replay functional compress)
      functional opened opened'
    obtain rfl := interface_unique batch interface header sent sent'
    obtain rfl := absorb_functional functional payload payload'
    obtain ⟨_, _, _, record⟩ := record
    obtain ⟨_, _, _, record'⟩ := record'
    refine ⟨cell rp.cur 74, ⟨_, _, _, _, _, _, rank ▸ record'⟩, ⟨_, _, _, _, _, _, rank ▸ record⟩, ?_⟩
    rw [index] at opens'
    exact ⟨cell ra.cur 128, cell ra.cur 134, bound, address' ▸ opens',
      address ▸ opens⟩
  · have above := (auxiliary_recursor batch checked compress replay row tables
      aux block' first').2.2
    have below := (List.getElem?_eq_some_iff.mp at_).1
    rw [index] at above
    omega

end

end VLean.K.Family.Parent
