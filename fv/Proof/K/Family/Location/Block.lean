import Proof.K.Family.Location.Rows

/-! The indices and addresses of the decoded block of a seal.

Each entry of the block has the index of an address that opens to the entry's
role and position. In a log without collisions one address has one position, so
the indices of the entries are distinct. The same addresses are the evidence
that an admission history records for the block. The theorems need the rows of
the block only, and no judgment. -/

set_option autoImplicit false
namespace VLean.K.Family.Location
open Swirl J0 Core Core.Families
open Expressions hiding childDifference
open ExportCore (SetupReplay checkBlockAddresses)
open GroupedExport (checkInterfaces)
open Nested.Formation (ReadsAddresses)
open Nested.Formation.Distinct (Located placements nodup_of_located bound_of_located)
open Decoded (block member entry_of_member)

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event} {log : Log}
  {r : Frame} {arena : Nat → Vector F 8} {d : Decoders} {slot : Digest → Nat} {es : List Seal.Entry}

section Rows
variable (batch : Batch key params pvs heights traces events) (interfaces : checkInterfaces key = true)
  (addresses : checkBlockAddresses key = true) (replay : SetupReplay arena params log)
  (compress : UnitCompressLogged log events) (rows : Seal.Rows key params pvs traces events r es)
include batch interfaces addresses replay compress rows

/-- Each entry of the decoded block has the index of an address that opens to
the entry's position. -/
theorem located (reads : ReadsAddresses events traces d slot) (labels : Nat → ConLeche.Name) :
    ∀ x ∈ (block d traces labels r es).entries, Located log slot x.constant.index x.position := by
  have at_entry : ∀ {m : Families.Member} {i : Nat}, (m, i) ∈ (block d traces labels r es).members.zipIdx →
      ∃ e, es[i]? = some e ∧ m = member d traces labels e := fun mem =>
    entry_of_member (List.mem_zipIdx_iff_getElem?.mp mem)
  intro x mem
  simp only [Block.entries, Block.formers, Block.constructors, Block.recursors, List.mem_append,
    List.mem_map, List.mem_flatMap, Prod.exists] at mem
  rcases mem with (⟨m, i, inside, rfl⟩ | ⟨m, i, inside, z, n, within, rfl⟩) | ⟨m, i, inside, rfl⟩
  · obtain ⟨e, at_, rfl⟩ := at_entry inside
    obtain ⟨row, index, _⟩ := rows.entry at_
    exact index ▸ former_located batch interfaces addresses replay compress reads row
  · obtain ⟨e, at_, rfl⟩ := at_entry inside
    obtain ⟨_, outer, _⟩ := rows.entry at_
    have at' := List.mem_zipIdx_iff_getElem?.mp within
    simp only [member, List.getElem?_map, Option.map_eq_some_iff] at at'
    obtain ⟨k, at', rfl⟩ := at'
    obtain ⟨row, inner, same⟩ := (rows.constructors e (List.mem_of_getElem? at_)).row at'
    have own : cell k.2.cur 148 = cell e.row.2.cur 89 :=
      Option.some.inj (congrArg (fun l : List F => l[8]?) same)
    have found := ctor_located batch interfaces addresses replay compress reads row
    rw [own, outer, inner] at found
    exact found
  · obtain ⟨e, at_, rfl⟩ := at_entry inside
    obtain ⟨row, index, _⟩ := rows.entry at_
    exact index ▸ recursor_located batch interfaces addresses replay compress reads row

private theorem placed (reads : ReadsAddresses events traces d slot) (labels : Nat → ConLeche.Name) :
    ∀ x ∈ placements ⟨block d traces labels r es, []⟩, Located log slot x.1.index x.2 := by
  intro x mem
  simp only [placements, List.zipIdx_nil, List.map_nil, List.append_nil, List.mem_map] at mem
  obtain ⟨e, mem, rfl⟩ := mem
  exact located batch interfaces addresses replay compress rows reads labels e mem

/-- **Distinct indices.** The entries of the decoded block have distinct
declaration indices. -/
theorem indices_nodup (good : ¬Bad log) (inj : Function.Injective slot)
    (reads : ReadsAddresses events traces d slot) (labels : Nat → ConLeche.Name) :
    ((block d traces labels r es).entries.map (·.constant.index)).Nodup := by
  have nodup := nodup_of_located good inj
    (placed batch interfaces addresses replay compress rows reads labels)
  simpa only [Nested.PublicBlock.constants, List.map_nil, List.append_nil, List.map_map,
    Function.comp_def] using nodup

/-- **Address evidence.** Each entry of the decoded block has a package address
of its role. This needs neither a log without collisions nor an injective
assignment. -/
theorem bound_of_rows {refs : References} (reads : ReadsAddresses events traces d refs.slot)
    (labels : Nat → ConLeche.Name) :
    Point.BoundDeclaration log refs (.family (block d traces labels r es)) :=
  (bound_of_located (placed batch interfaces addresses replay compress rows reads labels)).1

end Rows

end VLean.K.Family.Location
