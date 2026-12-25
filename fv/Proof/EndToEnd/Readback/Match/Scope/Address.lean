import Proof.EndToEnd.Readback.Match.Relative.Slot
import Proof.EndToEnd.Readback.Match.Block
import Proof.EndToEnd.Readback.Match.Point.Opening
import Proof.EndToEnd.Readback.Match.Quotient.Table

/-! The addresses of the submitted context are not hashes of coordinates.

Each address that the consumer's encoder makes absorbs at least two blocks: a
header and a name, a package or the bound digest of a block. The hash of
coordinates under tag 60 absorbs one block. So `relativeSlot` gives every
address of the context its own slot, for any bound root. The kind of each
address comes from the declaration that owns it, not from an assumption. -/

set_option autoImplicit false
namespace VLean.EndToEnd
open Swirl J0
open K.Expressions (blocks_of_absorb)
open Encoder (ClaimExecution digestAt)
open Match (relativeSlot relativeSlot_other)
open private declNames resolveClaim encodeDeclaration from Proof.EndToEnd.Encoder
open private build_bind_iff from Proof.EndToEnd.EncodingSchedule

variable {log : J0.Log} {claim : Claim} {z : J0.Digest}

private theorem not_local_of_absorb (good : ¬Bad log) {header arg : J0.Digest}
    {tail : List J0.Digest} (opened : Absorb log J0.zero (header :: arg :: tail) z) (role i j : F) :
    ¬Absorb log J0.zero [[60, role, i, j, 0, 0, 0, 0]] z := by
  intro hash
  have eq := (blocks_of_absorb good hash).symm.trans (blocks_of_absorb good opened)
  simp only [List.cons.injEq, List.nil_eq, reduceCtorEq, and_false] at eq

namespace Encoder

variable {ds : Array Digest} {table prior next : Addresses} {s f : Schedule}
  {records : List ConLeche.ConstantInfo} {params : Nat}

/-- The step of an inductive block, with its reading in the log. The table after
the step is the table of the block before the older entries. -/
theorem EncodedAt.block
    (at_ : EncodedAt log ds table (.indDecl records params) prior next s f) :
    ∃ b new rows specs structureRoot interfaceRoot block,
      inspectBlock records params = some b ∧ next = new ++ prior ∧
      BlockReading log ds prior b new rows specs structureRoot interfaceRoot block := by
  have built := at_.built
  rw [encodeDeclaration] at built
  obtain ⟨b, _, inspect, tail⟩ := build_bind_iff.mp built
  obtain ⟨inspected, rfl⟩ := built_option inspect
  obtain ⟨new, last, step, done⟩ := build_bind_iff.mp tail
  have eq : (new ++ prior, last) = (next, f) := Option.some.inj done
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
  obtain ⟨rows, specs, structureRoot, interfaceRoot, block, reading⟩ :=
    block_reading inspected at_.wellFormed step at_.logged
  exact ⟨b, new, rows, specs, structureRoot, interfaceRoot, block, inspected, rfl, reading⟩

/-- The final table of the claim has the public address of each member. -/
theorem BlockReading.lookup_final {b : BlockShape} {new : Addresses} {rows : List MemberRow}
    {specs : List Ref} {structureRoot interfaceRoot block : Ref} {decl : ConLeche.Declaration}
    (reading : BlockReading log ds prior b new rows specs structureRoot interfaceRoot block)
    (at_ : EncodedAt log ds table decl prior (new ++ prior) s f) {r : MemberRow} (mem : r ∈ rows) :
    table.lookup r.member.cv.name = some r.address :=
  at_.lookup (List.mem_append_left _ (reading.table ▸ List.mem_map_of_mem mem))

/-- Each record of an inspected block has a row. -/
theorem BlockReading.row_of_name {b : BlockShape} {new : Addresses} {rows : List MemberRow}
    {specs : List Ref} {structureRoot interfaceRoot block : Ref}
    (reading : BlockReading log ds prior b new rows specs structureRoot interfaceRoot block)
    (inspected : inspectBlock records params = some b) {n : ConLeche.Name}
    (mem : n ∈ records.map ConLeche.ConstantInfo.name) : ∃ r ∈ rows, r.member.cv.name = n := by
  have perm := (inspectBlock_members_records_perm inspected).map ConLeche.ConstantInfo.name
  rw [List.map_map] at perm
  obtain ⟨m, inside, rfl⟩ := List.mem_map.mp (perm.mem_iff.mpr mem)
  obtain ⟨r, row, rfl⟩ := reading.row inside
  exact ⟨r, row, rfl⟩

end Encoder

/-- An address of the submitted context is not a hash of coordinates. -/
theorem ContextAddress.not_local (context : ContextAddress log claim z) (good : ¬Bad log)
    (functional : Functional log) (role i j : F) :
    ¬Absorb log J0.zero [[60, role, i, j, 0, 0, 0, 0]] z := by
  obtain ⟨_, _, _, ds, _, _, _, table, _, n, record, run, resolved, built, found, rfl⟩ := context
  obtain ⟨d, mem, owns⟩ := List.mem_flatMap.mp
    ((run.table_lookup_iff good resolved built).mp ⟨record, found⟩)
  obtain ⟨_, _, _, _, at_⟩ := run.encoded_at good resolved built mem
  have point {tag : F} (kind : Encoder.pointTag d = some tag)
      (declared : declNames d = [(Encoder.pointHeader d).name]) :
      ¬Absorb log J0.zero [[60, role, i, j, 0, 0, 0, 0]] (digestAt ds record.digest) := by
    obtain ⟨own, hit, _, _, _, _, _, opened, _⟩ :=
      at_.point good (Encoder.contextNames_of_log claim good run resolved built) kind
    rw [declared, List.mem_singleton] at owns
    obtain rfl := Option.some.inj (hit.symm.trans (owns ▸ found))
    exact not_local_of_absorb good opened role i j
  cases d with
  | axiomDecl | defnDecl | thmDecl | opaqueDecl => exact point rfl rfl
  | quotDecl kind cv =>
    obtain ⟨_, all⟩ := run.quotient_package good functional resolved built
    obtain ⟨_, _, own, hit, opened⟩ := all mem
    obtain rfl := List.mem_singleton.mp owns
    obtain rfl := Option.some.inj (hit.symm.trans found)
    exact not_local_of_absorb good opened role i j
  | indDecl records params =>
    obtain ⟨_, _, _, _, _, _, _, inspected, rfl, reading⟩ := at_.block
    obtain ⟨r, row, rfl⟩ := reading.row_of_name inspected owns
    obtain rfl := Option.some.inj ((reading.lookup_final at_ row).symm.trans found)
    exact not_local_of_absorb good (reading.opened r row).address role i j

/-- Inside any block, an address of the context means its own slot. -/
theorem ContextAddress.relativeSlot (context : ContextAddress log claim z) (good : ¬Bad log)
    (functional : Functional log) (slot : J0.Digest → Nat) (bound : J0.Digest) :
    Match.relativeSlot log slot bound z = slot z :=
  relativeSlot_other (context.not_local good functional)

end VLean.EndToEnd

#print axioms VLean.EndToEnd.Encoder.EncodedAt.block
#print axioms VLean.EndToEnd.ContextAddress.not_local
#print axioms VLean.EndToEnd.ContextAddress.relativeSlot
