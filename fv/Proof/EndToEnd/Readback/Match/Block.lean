import Proof.J0.AddressHeader
import Proof.EndToEnd.Readback.Match.Block.Rows

/-! The interface that each member address of an encoded block exposes.

`blockAddresses` hashes the block in a fixed order: the structure root, the
relative addresses, the interfaces, the interface root, the block and the
public addresses. `BlockReading` states what the log has for all of them, at
the positions of the members. From this follows `Exposes` for each address in
the returned table, with the interface that `memberInfo` made for the member.
The kernel reads the same relation, so the two sides can be compared by
`Exposes.eq` and `Fold.eq`. -/

set_option autoImplicit false
namespace VLean.EndToEnd.Encoder
open Swirl
open J0 (Absorb)
open K.Expressions (blocks_of_absorb)
open K.Slot.FamilyIds (Coords Before Exposes Fold)
open private BlockShape.members Member.address BlockShape.projection from
  Proof.EndToEnd.Encoder.Declaration
open private build_bind_iff Preserves preserves_bind preserves_pure preserves_liftOption
  preserves_memberInfo preserves_nameHash preserves_termHash preserves_mapM preserves_object
  from Proof.EndToEnd.EncodingSchedule

/-- Coordinates after each member of a block, because no member has role 3. A
fold needs an upper bound for its members with components below `2 ^ 28`. The
encoder only checks its numbers against `2 ^ 30`, so the coordinates of the
last member are not known to be such a bound. -/
def pastMembers : Coords := (3, 0, 0)

theorem Member.Fits.before_past {m : Member} (fits : m.Fits) (role : m.role < 3) :
    Before m.coords pastMembers := .inl (by rw [fits.coords.1]; exact role)

/-- The log content of an encoded block. The rows are in the order of the
members, and the two tables are exactly the entries of the rows. -/
structure BlockReading (log : J0.Log) (ds : Array Digest) (addresses : Addresses)
    (b : BlockShape) (table : Addresses) (rows : List MemberRow)
    (specs : List Ref) (structureRoot interfaceRoot block : Ref) : Prop where
  numbered : b.Numbered
  names : ((BlockShape.members b).map fun m => m.cv.name).Nodup
  members : rows.map MemberRow.member = BlockShape.members b
  /-- The returned table has one entry for each row, in order. -/
  table : rows.map MemberRow.outer = table
  /-- Each interface was made with the relative table before the outer one. -/
  opened : ∀ r ∈ rows, r.Opened log ds b (rows.map MemberRow.inner ++ addresses) block
  block : Absorb log J0.zero
    [[58, 0, 0, 0, 0, 0, 0, 0], digestAt ds structureRoot, digestAt ds interfaceRoot]
    (digestAt ds block)
  interfaces : Fold log (ofNat rows.length) (ofNat rows.length) pastMembers
    (digestAt ds interfaceRoot) (rows.map (MemberRow.listed ds))
  specCount : specs.length = b.formers.length
  /-- The structure root holds the three counts of the block. -/
  structure_ : ∃ first, b.formers.head? = some first ∧
    (ofNat first.cv.levelParams.length).val = first.cv.levelParams.length ∧
    (ofNat b.params).val = b.params ∧ (ofNat b.formers.length).val = b.formers.length ∧
    Absorb log J0.zero
      ([52, ofNat first.cv.levelParams.length, ofNat b.params, ofNat b.formers.length, 0, 0, 0, 0] ::
        specs.map (digestAt ds)) (digestAt ds structureRoot)

variable {log : J0.Log} {s f : Schedule} {ds : Array Digest}
    {addresses table : Addresses} {b : BlockShape}

private theorem preserves_entry (m : Member) (tag : Nat) (words : List Nat) (refs : List Ref) : Preserves (do
    let a ← object tag (words ++ m.fields) refs
    return (m.cv.name, Member.address m a (BlockShape.projection b m))) :=
  preserves_bind (preserves_object _ _ _) fun _ => preserves_pure _

private theorem preserves_item (m : Member) (scope : Addresses) : Preserves (do
    let info ← memberInfo b scope m
    object 59 m.fields [info]) :=
  preserves_bind (preserves_memberInfo _ _ _) fun _ => preserves_object _ _ _

private theorem mapM_length {α β : Type} {xs : List α} {ys : List β} {make : α → Build β}
    (built : (xs.mapM make).run s = some (ys, f)) : ys.length = xs.length := by
  induction xs generalizing s ys with
  | nil =>
    have eq : (([] : List β), s) = (ys, f) := Option.some.inj built
    obtain ⟨rfl, _⟩ := Prod.mk.inj eq
    rfl
  | cons x xs ih =>
    rw [List.mapM_cons] at built
    obtain ⟨y, _, _, rest⟩ := build_bind_iff.mp built
    obtain ⟨tail, last, more, done⟩ := build_bind_iff.mp rest
    have eq : (y :: tail, last) = (ys, f) := Option.some.inj done
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    rw [List.length_cons, List.length_cons, ih more]

private theorem fold_of_rows {rows : List MemberRow} {scope : Addresses} {root block : Ref}
    (numbered : b.Numbered) (members : rows.map MemberRow.member = BlockShape.members b)
    (opened : ∀ r ∈ rows, r.Opened log ds b scope block)
    (small : (ofNat rows.length).val = rows.length)
    (chain : Absorb log J0.zero
      ([61, ofNat rows.length, 0, 0, 0, 0, 0, 0] :: (rows.map MemberRow.item).map (digestAt ds))
      (digestAt ds root)) :
    Fold log (ofNat rows.length) (ofNat rows.length) pastMembers (digestAt ds root)
      (rows.map (MemberRow.listed ds)) := by
  refine ⟨by rw [small, List.length_map], ?_, ?_, ?_, fun _ => by
    unfold pastMembers Coords.Small; decide, ?_⟩
  · intro x mem
    obtain ⟨r, among, rfl⟩ := List.mem_map.mp mem
    exact (opened r among).item
  · have sorted := numbered.sorted
    rw [← members] at sorted
    refine List.pairwise_map.mpr ((List.pairwise_map.mp sorted).imp_of_mem ?_)
    intro x y hx hy earlier
    exact earlier.before (opened x hx).fits (opened y hy).fits
  · intro x mem
    obtain ⟨r, among, rfl⟩ := List.mem_map.mp mem
    exact .inr ((opened r among).fits.before_past
      (numbered.role (members ▸ List.mem_map_of_mem among)))
  · rw [List.map_map] at chain ⊢
    exact chain

/-- A successful encoding of an inspected block has a reading in the log. This
does not need that the log has no collision. Only the comparison with another
opening of the same digests needs it. -/
theorem block_reading {records : List ConLeche.ConstantInfo} {params : Nat}
    (inspected : inspectBlock records params = some b)
    (wf : s.WellFormed)
    (built : (blockAddresses addresses b).run s = some (table, f))
    (h : Logged log ds f) :
    ∃ rows specs structureRoot interfaceRoot block,
      BlockReading log ds addresses b table rows specs structureRoot interfaceRoot block := by
  have numbered := inspectBlock_numbered inspected
  unfold blockAddresses at built
  obtain ⟨first, _, makeFirst, tail⟩ := build_bind_iff.mp built
  obtain ⟨head, rfl⟩ := built_option makeFirst
  clear built makeFirst
  obtain ⟨specs, _, makeSpecs, tail⟩ := build_bind_iff.mp tail
  obtain ⟨structureRoot, _, makeStructure, tail⟩ := build_bind_iff.mp tail
  obtain ⟨relative, _, makeRelative, tail⟩ := build_bind_iff.mp tail
  obtain ⟨items, _, makeItems, tail⟩ := build_bind_iff.mp tail
  obtain ⟨interfaceRoot, _, makeRoot, tail⟩ := build_bind_iff.mp tail
  obtain ⟨block, _, makeBlock, makeTable⟩ := build_bind_iff.mp tail
  have stepSpecs := preserves_mapM _ (by
    rintro ⟨m, cs⟩ _
    apply preserves_bind (preserves_nameHash _)
    intro n
    apply preserves_bind (preserves_termHash _ _)
    intro t
    apply preserves_bind
    · apply preserves_mapM
      intro c _
      apply preserves_bind (preserves_nameHash _)
      intro cn
      apply preserves_bind (preserves_termHash _ _)
      intro ct
      apply preserves_pure
    · intro ctors
      apply preserves_object) wf makeSpecs
  have stepStructure := preserves_object _ _ _ stepSpecs.1 makeStructure
  have stepRelative := preserves_mapM _ (fun m _ => preserves_entry m 60 [] []) stepStructure.1 makeRelative
  have stepItems := preserves_mapM _ (fun m _ => preserves_item m _) stepRelative.1 makeItems
  have stepRoot := preserves_object _ _ _ stepItems.1 makeRoot
  have stepBlock := preserves_object _ _ _ stepRoot.1 makeBlock
  have stepTable := preserves_mapM _ (fun m _ => preserves_entry m 54 addressFields [block]) stepBlock.1 makeTable
  obtain ⟨rootLog, blockHash⟩ := logged_hash makeBlock (h.restrict stepBlock.1 stepTable.2)
  obtain ⟨itemLog, size, rootHash⟩ := logged_scalar makeRoot rootLog
  have relativeLog := itemLog.restrict stepRelative.1 stepItems.2
  obtain ⟨_, structureHash⟩ := (relativeLog.restrict stepStructure.1 stepRelative.2).object makeStructure
  have inner := mapM_logged (view := id) stepStructure.1 (fun m => preserves_entry m 60 [] [])
    (fun _ step endLog => entry_of_run [] step endLog) makeRelative relativeLog
  have made := mapM_logged (view := id) stepRelative.1 (fun m => preserves_item m _)
    (fun w step endLog => item_of_run w step endLog) makeItems itemLog
  have outer := mapM_logged (view := id) stepBlock.1 (fun m => preserves_entry m 54 addressFields [block])
    (fun _ step endLog => entry_of_run addressFields step endLog) makeTable h
  rw [List.map_id] at inner made outer
  obtain ⟨rows, members, rfl, rfl, rfl, opened⟩ := rows_of_passes inner made outer
  rw [List.length_map] at size rootHash
  have count : specs.length = b.formers.length := by
    rw [mapM_length makeSpecs, List.length_zip, numbered.groups, Nat.min_self]
  have counts := object_small makeStructure
  rw [count] at counts structureHash
  exact ⟨rows, specs, structureRoot, interfaceRoot, block, numbered,
    inspectBlock_members_names_nodup inspected, members, rfl, opened, blockHash,
    fold_of_rows numbered members opened size rootHash, count,
    first, head, counts _ (by simp), counts _ (by simp), counts _ (by simp), structureHash⟩

namespace BlockReading

variable {rows : List MemberRow} {specs : List Ref} {structureRoot interfaceRoot block : Ref}
  {r : MemberRow} {m : Member}

/-- Each member has a row. -/
theorem row (h : BlockReading log ds addresses b table rows specs structureRoot interfaceRoot block)
    (mem : m ∈ BlockShape.members b) : ∃ r ∈ rows, r.member = m := by
  rw [← h.members] at mem
  exact List.mem_map.mp mem

/-- The row at a position holds the member and the table entry at this position. -/
theorem row_at (h : BlockReading log ds addresses b table rows specs structureRoot interfaceRoot block)
    {k : Nat} (found : (BlockShape.members b)[k]? = some m) :
    ∃ r, rows[k]? = some r ∧ r.member = m ∧ table[k]? = some (m.cv.name, r.address) ∧
      (rows.map MemberRow.inner)[k]? = some (m.cv.name, r.relative) := by
  rw [← h.members, List.getElem?_map, Option.map_eq_some_iff] at found
  obtain ⟨r, at_, rfl⟩ := found
  exact ⟨r, at_, rfl, by rw [← h.table, List.getElem?_map, at_]; rfl,
    by rw [List.getElem?_map, at_]; rfl⟩

/-- A public address of the block exposes the interface of its member. -/
theorem exposes (h : BlockReading log ds addresses b table rows specs structureRoot interfaceRoot block)
    (mem : r ∈ rows) : Exposes log (digestAt ds r.address.digest) (digestAt ds r.info) :=
  ⟨r.member.coords, digestAt ds structureRoot, digestAt ds interfaceRoot, digestAt ds block,
    _, _, _, (h.opened r mem).address, h.block, h.interfaces,
    r.listed ds, List.mem_map_of_mem mem, rfl, rfl⟩

/-- Any interface that the kernel exposes at this address is the one of the
member. -/
theorem exposed_eq
    (h : BlockReading log ds addresses b table rows specs structureRoot interfaceRoot block)
    (good : ¬J0.Bad log) (mem : r ∈ rows) {info : J0.Digest}
    (exposed : Exposes log (digestAt ds r.address.digest) info) : info = digestAt ds r.info :=
  exposed.eq good (h.exposes mem)

/-- Any opening of a public address as a member has the coordinates of the
member and the bound digest of the block. -/
theorem address_eq
    (h : BlockReading log ds addresses b table rows specs structureRoot interfaceRoot block)
    (good : ¬J0.Bad log) (mem : r ∈ rows) {at_ : Coords} {bound : J0.Digest}
    (opened : Absorb log J0.zero [address![54, at_.1, at_.2.1, at_.2.2], bound]
      (digestAt ds r.address.digest)) : at_ = r.member.coords ∧ bound = digestAt ds block := by
  have eq := (blocks_of_absorb good opened).symm.trans (blocks_of_absorb good (h.opened r mem).address)
  simp only [List.cons.injEq, and_true, true_and] at eq
  exact ⟨Prod.ext eq.1.1 (Prod.ext eq.1.2.1 eq.1.2.2), eq.2⟩

/-- Any opening of the bound digest has the two roots of the block, and any
fold at its interface root lists exactly the rows, in order. -/
theorem root_eq
    (h : BlockReading log ds addresses b table rows specs structureRoot interfaceRoot block)
    (good : ¬J0.Bad log) {root interfaces : J0.Digest}
    (opened : Absorb log J0.zero [[58, 0, 0, 0, 0, 0, 0, 0], root, interfaces] (digestAt ds block)) :
    root = digestAt ds structureRoot ∧ interfaces = digestAt ds interfaceRoot ∧
      ∀ {total position : F} {last : Coords} {items : List K.Slot.FamilyIds.Item},
        Fold log total position last interfaces items → items = rows.map (MemberRow.listed ds) := by
  have eq := (blocks_of_absorb good opened).symm.trans (blocks_of_absorb good h.block)
  simp only [List.cons.injEq, and_true, true_and] at eq
  obtain ⟨rfl, rfl⟩ := eq
  exact ⟨rfl, rfl, fun fold => fold.eq good h.interfaces⟩

private theorem lookup_of_nodup {xs rest : Addresses} {n : ConLeche.Name} {a : Address}
    (nodup : (xs.map Prod.fst).Nodup) (mem : (n, a) ∈ xs) : (xs ++ rest).lookup n = some a := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    obtain ⟨m, a'⟩ := x
    obtain ⟨fresh, nodup⟩ := List.nodup_cons.mp nodup
    rw [List.cons_append, List.lookup_cons]
    rcases List.mem_cons.mp mem with eq | later
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
      simp
    · have ne : n ≠ m := by
        rintro rfl
        exact fresh (List.mem_map.mpr ⟨_, later, rfl⟩)
      rw [beq_eq_false_iff_ne.mpr ne]
      exact ih nodup later

private theorem names_of_rows
    (h : BlockReading log ds addresses b table rows specs structureRoot interfaceRoot block) :
    (rows.map fun r => r.member.cv.name).Nodup := by
  have names := h.names
  rw [← h.members, List.map_map] at names
  exact names

/-- The new table gives the public address of each member, before any older
entry. -/
theorem lookup (h : BlockReading log ds addresses b table rows specs structureRoot interfaceRoot block)
    (mem : r ∈ rows) (rest : Addresses) :
    (table ++ rest).lookup r.member.cv.name = some r.address := by
  rw [← h.table]
  exact lookup_of_nodup (by rw [List.map_map]; exact h.names_of_rows) (List.mem_map_of_mem mem)

/-- Inside the interfaces, the name of a member means its relative address. -/
theorem lookup_relative
    (h : BlockReading log ds addresses b table rows specs structureRoot interfaceRoot block)
    (mem : r ∈ rows) :
    (rows.map MemberRow.inner ++ addresses).lookup r.member.cv.name = some r.relative :=
  lookup_of_nodup (by rw [List.map_map]; exact h.names_of_rows) (List.mem_map_of_mem mem)

end BlockReading

/-- Every member address in the table of an encoded block commits to one bound
digest, and it exposes the interface that `memberInfo` made for the member. -/
theorem block_exposes {records : List ConLeche.ConstantInfo} {params : Nat}
    (inspected : inspectBlock records params = some b)
    (wf : s.WellFormed)
    (built : (blockAddresses addresses b).run s = some (table, f))
    (h : Logged log ds f) :
    ∃ (bound : J0.Digest) (relative : Addresses),
      List.Forall₂ (TableEntry log ds b 60 [] []) (BlockShape.members b) relative ∧
      ∀ m ∈ BlockShape.members b, ∃ a info start finish,
        (m.cv.name, a) ∈ table ∧ m.Fits ∧
        Absorb log J0.zero [address![54, ofNat m.role, ofNat m.i, ofNat m.j], bound]
          (digestAt ds a.digest) ∧
        InfoRun log ds b (relative ++ addresses) m info start finish ∧
        Exposes log (digestAt ds a.digest) (digestAt ds info) := by
  obtain ⟨rows, _, _, _, block, reading⟩ := block_reading inspected wf built h
  refine ⟨digestAt ds block, rows.map MemberRow.inner, ?_, ?_⟩
  · rw [← reading.members, List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
    intro r mem
    have opened := reading.opened r mem
    exact ⟨rfl, opened.fits, opened.innerRecord, opened.relative⟩
  · intro m mem
    obtain ⟨r, among, rfl⟩ := reading.row mem
    have opened := reading.opened r among
    obtain ⟨start, finish, run⟩ := opened.info
    exact ⟨r.address, r.info, start, finish, reading.table ▸ List.mem_map_of_mem among, opened.fits,
      opened.address, run, reading.exposes among⟩

end VLean.EndToEnd.Encoder

#print axioms VLean.EndToEnd.Encoder.block_reading
#print axioms VLean.EndToEnd.Encoder.block_exposes
