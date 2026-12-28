import Proof.K.History.Evidence.Fields
import Proof.K.History.Evidence.Staged
import Proof.K.History.Evidence.StagedFields.Columns
import Proof.K.Family.RecFields

/-! The interface fields of an ordinary block, from its seal.

Each member row and each constructor row of the seal opens the interface at
the address of its slot. The header of this interface has the columns of the
row, and these columns are the counts of the decoded block. The rows are the
declarations themselves, so the result holds also when no row of the batch
requests IndData, CtorData, RecData or RecK for the block, and all
multiplicities of these messages are zero. -/

set_option autoImplicit false
namespace VLean.K.History.Batch
open Swirl J0 Expressions ExportCore
open Family (Seal.Row Seal.Entry)
open Family.DataFields (Describes locals)

variable {key : OracleCircuit} {params : Array F} {log : Log} (b : Batch key params log)
  (ids : Assignment) {r : Frame} {j : Nat} {es : List Seal.Entry}

/-- A selected row of a local provider describes the address of its slot. -/
private theorem describes_of_row (layout : Layout key) (setup : Setup params log)
    (checks : Slot.FamilyIds.Checks key) {s : Family.DataFields.Source} (listed : s ∈ locals)
    {m : LevelNorm.Member} {n : Nat} {f : Frame} (air : m.air = s.air) (gate : m.selector = s.gate)
    (row : Seal.Row key params b.w.publicValues b.w.traces b.events m n f) :
    Describes log (Address.read b.w.traces (cell f.cur s.slot)) s.bus (s.values.map (total params f)) := by
  obtain ⟨a, out, mem, _, airId, accepted, included⟩ := Family.RecFields.row_origin b.evaluated row
  exact Family.DataFields.local_describes b layout setup checks listed mem (airId.trans air) accepted
    included (gate ▸ row.active.live)

/-- **The interface fields of a staged block.** The address of each inductive
type, constructor and recursor of the block opens to an interface with the
counts and flags of the block. This holds for every assignment, with no
admission history and for all multiplicities of the data messages. -/
theorem staged_fields (layout : Layout key) (setup : Setup params log) (checks : EvidenceChecks key)
    (_data : Family.DataFields.checkInventory key = true) (recursors : Family.RecFields.Checks key)
    (row : Seal.Row key params b.w.publicValues b.w.traces b.events Family.Seal.group j r)
    (sealed : Family.Seal.Block key params b.w.publicValues (b.localReader ids) b.w.traces b.events r es) :
    FamilyFields ids log (b.familyBlock ids r es) := by
  have batch := b.evaluated
  have arrays := layout.judgments.arrays
  have address (id : F) : ids.address ((b.localReader ids).slot id) = Address.read b.w.traces id :=
    ids.address_slot _
  have member {m : Core.Families.Member} (mem : m ∈ (b.familyBlock ids r es).members) :
      ∃ (i : Nat) (e : Seal.Entry), es[i]? = some e ∧
        m = Family.Decoded.member (b.localReader ids) b.w.traces ids.name e ∧
        StagedFields.MemberColumns (b.familyBlock ids r es) m e.row.2 := by
    obtain ⟨i, at_⟩ := List.mem_iff_getElem?.mp mem
    obtain ⟨e, listed, rfl⟩ := Family.Decoded.entry_of_member at_
    exact ⟨i, e, listed, rfl, StagedFields.member_columns batch arrays sealed checks.members.sealed
      checks.assembly.member row listed⟩
  refine ⟨⟨fun m mem => ?_, fun m mem x inside => ?_⟩, fun m mem => ?_⟩
  · obtain ⟨i, e, at_, rfl, columns⟩ := member mem
    refine ⟨_, _, _, _, ?_, columns.numParams, columns.numIndices, columns.ctors, columns.recursive⟩
    have found := b.describes_of_row layout setup checks.members (s := locals[0]) (List.getElem_mem _)
      rfl rfl (sealed.rows.entry at_).1
    exact (address _).symm ▸ found
  · obtain ⟨i, e, at_, rfl, _⟩ := member mem
    obtain ⟨n, listed⟩ := List.mem_iff_getElem?.mp inside
    simp only [Family.Decoded.member, List.getElem?_map, Option.map_eq_some_iff] at listed
    obtain ⟨k, listed, rfl⟩ := listed
    have own := ((sealed.rows.constructors e (List.mem_of_getElem? at_)).row listed).1
    refine ⟨_, _, ?_, StagedFields.ctor_params batch arrays sealed
      checks.assembly.constructor.rows at_ listed, rfl⟩
    have found := b.describes_of_row layout setup checks.members (s := locals[1]) (List.getElem_mem _)
      rfl rfl own
    exact (address _).symm ▸ found
  · obtain ⟨i, e, at_, rfl, columns⟩ := member mem
    have own := (sealed.rows.entry at_).1
    obtain ⟨a, place⟩ := own.place
    obtain ⟨⟨info, exposed, header⟩, _⟩ := b.declaration_exposed layout setup recursors
      (p := .ordinary) (by decide) place own.active.live
    refine ⟨info, (address _).symm ▸ exposed, _, _, _, _, _, header, columns.numParams, ?_,
      columns.numIndices, columns.isK⟩
    exact congr (congrArg _ (congr (congrArg _ columns.numParams) columns.motives)) columns.minors

end VLean.K.History.Batch

#print axioms VLean.K.History.Batch.staged_fields
