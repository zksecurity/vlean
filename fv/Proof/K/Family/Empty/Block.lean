import Proof.K.Family.Empty.Shape
import Proof.K.Family.Empty.Commitment
import Proof.EndToEnd.Readback.Pins.Name

/-! The two entries of the block: their addresses carry the roles of a
former and a recursor, so their indices differ, and the recursor's name is
the former's name followed by `rec`. -/

set_option autoImplicit false
namespace VLean.K.Family.Empty
open Swirl J0 Core Core.Families Expressions ExportCore
open Judgment.Normal (Active)
open EndToEnd.Encoder (ReadsName nameAt)
open private read_string from Proof.EndToEnd.Readback.Pins.Name

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {r : Frame} {log : Log} {slot : Digest → Nat} {name : Digest → ConLeche.Name}

/-- The slot store holds the two addresses read by the row. -/
theorem former_read (batch : Batch key params pvs heights traces events)
    (h : Active params events rule r) : Address.read traces (cell r.cur 8) = rowDigest r 24 :=
  Address.read_slot (fields := L.cols r.cur 9 23) batch (slots_of_active h).former

theorem recursor_read (batch : Batch key params pvs heights traces events)
    (h : Active params events rule r) : Address.read traces (cell r.cur 35) = rowDigest r 51 :=
  Address.read_slot (fields := L.cols r.cur 36 23) batch (slots_of_active h).recursor

/-- The two addresses have different role limbs in their headers. -/
theorem Commitment.addresses_ne (h : Commitment log events r) (good : ¬Bad log) :
    rowDigest r 24 ≠ rowDigest r 51 := by
  intro same
  have eq := (blocks_of_absorb good h.former).symm.trans
    ((congrArg (blocks log) same).trans (blocks_of_absorb good h.recursor))
  have role := congrArg (fun header : Digest => header.getD 5 0) (List.cons.inj eq).1
  exact absurd role (by decide)

theorem slots_ne (batch : Batch key params pvs heights traces events)
    (h : Active params events rule r) (hashes : Commitment log events r) (good : ¬Bad log)
    (distinct : Function.Injective slot) :
    (Judgment.decoder key params events slot traces).slot (cell r.cur 8) ≠
      (Judgment.decoder key params events slot traces).slot (cell r.cur 35) := by
  intro same
  change slot (Address.read traces (cell r.cur 8)) = slot (Address.read traces (cell r.cur 35)) at same
  rw [former_read batch h, recursor_read batch h] at same
  exact hashes.addresses_ne good (distinct same)

/-- Each entry of the block has an address of its role. -/
theorem bound_family (batch : Batch key params pvs heights traces events)
    (h : Active params events rule r) (hashes : Commitment log events r) :
    Point.BoundFamily log (Judgment.references log slot)
      (block (Judgment.decoder key params events slot traces) traces name r) := by
  intro e mem
  rw [entries_eq] at mem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · exact ⟨_, congrArg slot (former_read batch h), _, _, hashes.former⟩
  · exact ⟨_, congrArg slot (recursor_read batch h), _, _, hashes.recursor⟩

/-- If the former's name digest denotes `n`, the recursor's denotes `n.rec`. -/
theorem Commitment.reads_name (h : Commitment log events r) (good : ¬Bad log) {n : ConLeche.Name}
    (former : ReadsName log (rowDigest r 16) n) :
    ReadsName log (rowDigest r 43) (.str n "rec") :=
  read_string (inline := [114, 101, 99, 0, 0, 0]) (count := 3) (tail := []) former
    (blocks_of_absorb good h.name) rfl

theorem Commitment.nameAt (h : Commitment log events r) (good : ¬Bad log)
    (former : ∃ n, ReadsName log (rowDigest r 16) n) :
    EndToEnd.Encoder.nameAt log (rowDigest r 43) =
      .str (EndToEnd.Encoder.nameAt log (rowDigest r 16)) "rec" := by
  obtain ⟨n, read⟩ := former
  rw [(h.reads_name good read).eq, read.eq]

theorem name_ne (n : ConLeche.Name) (s : String) : n ≠ .str n s := by
  intro same
  have size := congrArg sizeOf same
  simp at size
  omega

end VLean.K.Family.Empty
