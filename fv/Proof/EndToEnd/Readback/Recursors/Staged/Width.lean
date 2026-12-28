import Proof.EndToEnd.Readback.Recursors.Link
import Proof.EndToEnd.Readback.Recursors.Staged.Inventory

/-! The block root in a member row opens to the number of members. The seal
logs the header, each member row absorbs one digest, and the chain of states
on bus 73 ends at the root that the seal shares with its members. -/

set_option autoImplicit false
namespace VLean.EndToEnd.Recursors
open Swirl J0 K K.Expressions K.ExportCore
open K.Family.Seal
open K.Nested.Publication (opened compressed)

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event} {log : Log}

private theorem values_digest (r : Frame) (n : Nat) :
    valuesAt r (List.range' n 8) = rowDigest r n := by
  simp only [valuesAt, rowDigest, List.range'_eq_map_range, List.map_map, Function.comp_def]

/-- Each member of a path absorbs one digest into the running state. -/
theorem path_absorbs (compress : UnitCompressLogged log events) {x y : State}
    {ms : List (Nat × Frame)} (path : Path key params pvs traces events x ms y)
    {start : J0.Digest} {bs : List J0.Digest} (base : Absorb log start bs x.spec) :
    ∃ rest, rest.length = ms.length ∧ Absorb log start (bs ++ rest) y.spec := by
  induction path with
  | nil => exact ⟨[], rfl, by simpa using base⟩
  | @snoc ms j r _ row ih =>
    obtain ⟨rest, size, prior⟩ := ih
    have call := compressed row.active (left := 436) (right := 409) (out := 447) compress (by decide)
    simp only [before, values_digest] at prior
    refine ⟨rest ++ [rowDigest r 409], by simp [size], ?_⟩
    simp only [after, values_digest]
    rw [← List.append_assoc]
    exact Literals.absorb_snoc prior call

/-- The seal row logs its header with the number of its members. -/
theorem seal_header (batch : Batch key params pvs heights traces events)
    (checked : checkHeader key = true) (compress : UnitCompressLogged log events)
    {j : Nat} {r : Frame} (row : Row key params pvs traces events group j r) :
    Absorb log J0.zero [[52, cell r.cur 88, cell r.cur 57, cell r.cur 23, 0, 0, 0, 0]]
      (rowDigest r 109) := by
  obtain ⟨a, at_⟩ := row.place
  have content := checked
  unfold checkHeader at content
  rw [show key.circuit.airs[headerRow.air]? = some a from at_.1, Option.any_some] at content
  have active := (Slot.FamilyIds.row_of_contains batch (m := headerRow) at_ content row.active.live).active
  exact .step (opened active (state := 109) compress (fields := _) rfl List.mem_cons_self) .done

/-- The root of a seal opens to its header and one digest for each member. -/
theorem seal_root (batch : Batch key params pvs heights traces events)
    (checks : StagedKey key) (compress : UnitCompressLogged log events)
    {j : Nat} {r : Frame} (row : Row key params pvs traces events group j r) :
    ∃ rest, rest.length = (cell r.cur 23).val ∧
      Absorb log J0.zero ([52, cell r.cur 88, cell r.cur 57, cell r.cur 23, 0, 0, 0, 0] :: rest)
        (rowDigest r 101) := by
  obtain ⟨ms, members⟩ := members_of_seal batch checks.sealed row
  have base := seal_header batch checks.header compress row
  rw [← values_digest] at base
  obtain ⟨rest, size, chain⟩ := path_absorbs compress members.path (x := initial r) base
  refine ⟨rest, size.trans members.length, ?_⟩
  simpa only [final, values_digest, List.singleton_append] using chain

/-- The seal of a member row has more members than the index of the row, and
the root in the member row opens to their number. -/
theorem member_root (batch : Batch key params pvs heights traces events)
    (checks : StagedKey key) (compress : UnitCompressLogged log events)
    {j : Nat} {m : Frame} (row : Row key params pvs traces events member j m) :
    ∃ k : F, (cell m.cur 89).val < k.val ∧ ∃ u np rest,
      Absorb log J0.zero ([52, u, np, k, 0, 0, 0, 0] :: rest) (rowDigest m 425) := by
  obtain ⟨i, r, block, same⟩ := seal_of_member batch checks.sealed row
  obtain ⟨ms, members⟩ := members_of_seal batch checks.sealed block
  have rank : cell m.cur 372 = cell r.cur 90 :=
    Option.some.inj (congrArg (fun l : List F => l[12]?) same)
  obtain ⟨less, _⟩ := List.getElem?_eq_some_iff.mp (members.complete row rank)
  obtain ⟨rest, _, chain⟩ := seal_root batch checks compress block
  have root : rowDigest m 425 = rowDigest r 101 := congrArg (fun l : List F => l.drop 14) same
  exact ⟨_, members.length ▸ less, _, _, rest, root ▸ chain⟩

end VLean.EndToEnd.Recursors
