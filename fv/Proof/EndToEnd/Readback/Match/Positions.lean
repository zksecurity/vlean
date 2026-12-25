import Proof.EndToEnd.Readback.Match.Positions.Addresses
import Proof.EndToEnd.Readback.Match.Positions.Counts
import Proof.K.History.Reuse.Shapes

/-! The constants of an installed block at the member addresses of an encoded
block.

Suppose one constant of an installed block has the address of one member of
the encoded block. Then the two blocks have the same members at the same
positions. The common address opens to one bound root, so all the addresses
of both blocks open under this root. The header of the block root gives the
number of formers. The interface of a former gives the number of its
constructors.

No header gives the number of auxiliary recursors of the installed block. Its
`Shape` only has the sum of this number and the number of minor premises. The
parser of the encoded block computes the same sum from the lists of rules.
Recursors at a common position have a common address, so they have the same
number of rules. Then the lists have one length. -/
set_option autoImplicit false
namespace VLean.EndToEnd.Encoder
open Swirl
open J0 (Absorb)
open Core.Families.Nested (PublicBlock RecursorRecord)
open K.Expressions (blocks_of_absorb)
open K.History (Assignment RuleCount)
open K.History.Reuse (Shape Placed Coordinates ruleCount_unique length_eq_of_total)
open K.Slot.CtorPositions (absorb_functional)

variable {log : J0.Log} {ds : Array Digest} {addresses table : Addresses} {b : BlockShape}
  {rows : List MemberRow} {specs : List Ref} {structureRoot interfaceRoot block : Ref}
  {ids : Assignment} {p : PublicBlock}

/-- The interface of a former opens to a header with the number of its
constructors. The other fields are free. -/
def FormerCount (log : J0.Log) (ds : Array Digest) (b : BlockShape) (r : MemberRow) : Prop :=
  ∃ (u np ni nc rf : F) (rest : List J0.Digest),
    Absorb log J0.zero ([68, u, np, ni, nc, rf, 0, 0] :: rest) (digestAt ds r.info) ∧
    ∀ cs, b.constructors[r.member.i]? = some cs → nc.val = cs.length

/-- The interface of a recursor opens to a header with the numbers of motives
and minor premises of the block, and has one more block for each rule. The
other fields are free. -/
def RecursorCount (log : J0.Log) (ds : Array Digest) (b : BlockShape) (r : MemberRow) : Prop :=
  ∃ (u np ni motives minors isK count : F) (name type : J0.Digest) (rules : List J0.Digest),
    Absorb log J0.zero ([70, u, np, ni, motives, minors, isK, count] :: name :: type :: rules)
      (digestAt ds r.info) ∧
    motives.val = b.recursors.length ∧ minors.val = b.minors ∧
    rules.length = r.member.ruleCount

/-- The counts in the interfaces of the formers and recursors. The interface
of a constructor is not used. -/
structure Counted (log : J0.Log) (ds : Array Digest) (b : BlockShape) (rows : List MemberRow) :
    Prop where
  former : ∀ r ∈ rows, r.member.role = 0 → FormerCount log ds b r
  recursor : ∀ r ∈ rows, r.member.role = 2 → RecursorCount log ds b r

/-- The constant of the installed block at the position of a member. The
recursors include the auxiliary ones, after those of the formers. -/
inductive AtPosition (p : PublicBlock) (m : Member) : Core.Families.Constant → Prop where
  | former {o : Core.Families.Member} : m.role = 0 →
      p.original.members[m.i]? = some o → AtPosition p m o.former
  | ctor {o : Core.Families.Member} {k : Core.Families.Constructor} : m.role = 1 →
      p.original.members[m.i]? = some o → o.ctors[m.j]? = some k → AtPosition p m k.toConstant
  | recursor {a : RecursorRecord} : m.role = 2 →
      p.recursors[m.i]? = some a → AtPosition p m a.constant

/-- The two blocks have the same number of members of each role. -/
structure SameCounts (b : BlockShape) (p : PublicBlock) : Prop where
  formers : p.original.members.length = b.formers.length
  constructors : ∀ {i : Nat} {o : Core.Families.Member} {cs : List Member},
    p.original.members[i]? = some o → b.constructors[i]? = some cs →
    o.ctors.length = cs.length
  recursors : p.recursors.length = b.recursors.length

theorem recursor_mem {a : RecursorRecord} (mem : a ∈ p.recursors) : a.constant ∈ p.constants := by
  apply K.History.Reuse.mem_constants.mpr
  rcases List.mem_append.mp mem with mem | mem
  · obtain ⟨m, among, rfl⟩ := List.mem_map.mp mem
    obtain ⟨_, at_⟩ := List.mem_iff_getElem?.mp among
    exact .recursor at_
  · obtain ⟨_, at_⟩ := List.mem_iff_getElem?.mp mem
    exact .auxiliary at_

theorem AtPosition.mem {m : Member} {c : Core.Families.Constant} (h : AtPosition p m c) :
    c ∈ p.constants := by
  cases h with
  | former _ at_ => exact K.History.Reuse.mem_constants.mpr (.former at_)
  | ctor _ at_ sub => exact K.History.Reuse.mem_constants.mpr (.ctor at_ sub)
  | recursor _ at_ => exact recursor_mem (List.mem_of_getElem? at_)

namespace BlockReading

private theorem small_coords {m : Member} (fits : m.Fits) {x : F} (at_ : x.val = m.i) :
    m.coords.2.1 = x := Fin.ext (fits.coords.2.1.trans at_.symm)

/-- The constant at a position of the installed block has the address of the
member at this position. -/
theorem address_at
    (h : BlockReading log ds addresses b table rows specs structureRoot interfaceRoot block)
    (functional : J0.Functional log) (coords : Coordinates ids log p (digestAt ds block))
    {r : MemberRow} (mem : r ∈ rows) {c : Core.Families.Constant}
    (at_ : AtPosition p r.member c) : ids.address c.index = digestAt ds r.address.digest := by
  have opened := (h.opened r mem).address
  have fits := (h.opened r mem).fits
  have place := h.numbered.holds (h.members ▸ List.mem_map_of_mem mem)
  cases at_ with
  | former role at_ =>
    obtain ⟨x, pos, here⟩ := coords.former at_
    rw [small_coords fits pos] at opened
    cases place with
    | former _ j =>
      simp only [Member.coords, role, j] at opened
      exact absorb_functional functional here opened
    | ctor other => omega
    | recursor other => omega
  | ctor role at_ sub =>
    obtain ⟨x, pos, here⟩ := coords.ctor at_ sub
    rw [small_coords fits pos] at opened
    simp only [Member.coords, role] at opened
    exact absorb_functional functional here opened
  | recursor role at_ =>
    obtain ⟨x, pos, here⟩ := coords.recursor at_
    rw [small_coords fits pos] at opened
    cases place with
    | former other => omega
    | ctor other => omega
    | recursor _ j =>
      simp only [Member.coords, role, j] at opened
      exact absorb_functional functional here opened

/-- One common address puts the constants of the installed block under the
bound root of the encoded block, at their positions. -/
theorem coordinates
    (h : BlockReading log ds addresses b table rows specs structureRoot interfaceRoot block)
    (good : ¬J0.Bad log) (functional : J0.Functional log) (shape : Shape ids log p)
    (shared : ∃ r ∈ rows, ∃ c ∈ p.constants, ids.address c.index = digestAt ds r.address.digest) :
    Coordinates ids log p (digestAt ds block) ∧
      p.original.members.length = b.formers.length := by
  obtain ⟨r, mem, c, inside, eq⟩ := shared
  obtain ⟨_, _, _, _, count, header⟩ := h.structure_
  have found := shape.coordinates good functional inside
    (eq ▸ ⟨_, _, _, (h.opened r mem).address⟩) h.block header
    (by rw [List.length_map, h.specCount, count])
  exact ⟨found.1, found.2.trans count⟩

private theorem constructor_count
    (h : BlockReading log ds addresses b table rows specs structureRoot interfaceRoot block)
    (good : ¬J0.Bad log) (functional : J0.Functional log) (shape : Shape ids log p)
    (counted : Counted log ds b rows) (coords : Coordinates ids log p (digestAt ds block))
    {i : Nat} {o : Core.Families.Member} {cs : List Member}
    (at_ : p.original.members[i]? = some o) (group : b.constructors[i]? = some cs) :
    o.ctors.length = cs.length := by
  have inside : i < b.formers.length :=
    h.numbered.groups ▸ (List.getElem?_eq_some_iff.mp group).1
  have found := List.getElem?_eq_getElem inside
  obtain ⟨role, index, _⟩ := h.numbered.former found
  obtain ⟨r, mem, eq⟩ := h.row (m := b.formers[i])
    (List.mem_append_left _ (List.mem_append_left _ (List.mem_of_getElem? found)))
  rw [← eq] at role index
  obtain ⟨u, np, ni, nc, rf, rest, header, count⟩ := counted.former r mem role
  rw [← count cs (index ▸ group)]
  have same := h.address_at functional coords mem (.former role (index ▸ at_))
  obtain ⟨_, _, _, _, ⟨info, exposed, _, _, opened⟩, _, _, size, _⟩ :=
    shape.members.former o (List.mem_of_getElem? at_)
  rw [same] at exposed
  cases h.exposed_eq good mem exposed
  have eq := (blocks_of_absorb good opened).symm.trans (blocks_of_absorb good header)
  have eq := (List.cons.inj eq).1
  simp only [K.Family.DataFields.header, List.cons_append, List.cons.injEq] at eq
  rw [← size, eq.2.2.2.2.1]

private theorem recursor_count
    (h : BlockReading log ds addresses b table rows specs structureRoot interfaceRoot block)
    (total : b.minors = (b.recursors.map Member.ruleCount).sum)
    (good : ¬J0.Bad log) (functional : J0.Functional log) (shape : Shape ids log p)
    (counted : Counted log ds b rows) (coords : Coordinates ids log p (digestAt ds block))
    (formers : p.original.members.length = b.formers.length) :
    p.recursors.length = b.recursors.length := by
  have row {i : Nat} {m : Member} {a : RecursorRecord} (found : b.recursors[i]? = some m)
      (at_ : p.recursors[i]? = some a) : ∃ r ∈ rows, r.member = m ∧
        ids.address a.constant.index = digestAt ds r.address.digest ∧ RecursorCount log ds b r := by
    obtain ⟨role, index, _⟩ := h.numbered.recursor found
    obtain ⟨r, mem, rfl⟩ := h.row (List.mem_append_right _ (List.mem_of_getElem? found))
    exact ⟨r, mem, rfl, h.address_at functional coords mem (.recursor role (index ▸ at_)),
      counted.recursor r mem role⟩
  obtain ⟨first, head, _⟩ := h.structure_
  have some_ : 0 < b.formers.length := by
    cases eq : b.formers with
    | nil => rw [eq] at head; contradiction
    | cons => simp
  have enough := h.numbered.enough
  have here : 0 < p.recursors.length := by
    simp only [PublicBlock.recursors, List.length_append, List.length_map]
    omega
  have there : 0 < b.recursors.length := by omega
  have sums : p.recursors.length + (p.recursors.map (·.rules.length)).sum =
      b.recursors.length + (b.recursors.map Member.ruleCount).sum := by
    have at_ := List.getElem?_eq_getElem here
    obtain ⟨r, mem, _, same, _, _, _, motives, minors, _, _, _, _, _, header, hm, hn, _⟩ :=
      row (List.getElem?_eq_getElem there) at_
    obtain ⟨_, _, exposed, np, _, motives', minors', _, mine, hp, sum, _⟩ :=
      shape.prefix_ _ (List.mem_of_getElem? at_)
    rw [same] at exposed
    cases h.exposed_eq good mem exposed
    obtain ⟨_, _, rfl, rfl, _⟩ := mine.unique good ⟨_, _, _, _, _, header⟩
    unfold PublicBlock.recPrefix at sum
    omega
  have lengths := length_eq_of_total (xs := p.recursors.map (·.rules.length))
    (ys := b.recursors.map Member.ruleCount) (by
      intro i x y hx hy
      simp only [List.getElem?_map, Option.map_eq_some_iff] at hx hy
      obtain ⟨a, ha, rfl⟩ := hx
      obtain ⟨m, hm, rfl⟩ := hy
      obtain ⟨r, mem, rfl, same, _, _, _, _, _, _, _, _, _, _, header, _, _, size⟩ := row hm ha
      have count := shape.counts a (List.mem_of_getElem? ha)
      rw [same] at count
      exact ruleCount_unique good count ⟨_, h.exposes mem, _, _, _, _, header, size⟩)
    (by simpa only [List.length_map] using sums)
  simpa only [List.length_map] using lengths

variable {records : List ConLeche.ConstantInfo} {params : Nat}

/-- An installed block that shares an address with the encoded block has the
same number of members of each role. -/
theorem same_counts
    (h : BlockReading log ds addresses b table rows specs structureRoot interfaceRoot block)
    (inspected : inspectBlock records params = some b)
    (good : ¬J0.Bad log) (functional : J0.Functional log) (shape : Shape ids log p)
    (counted : Counted log ds b rows)
    (shared : ∃ r ∈ rows, ∃ c ∈ p.constants, ids.address c.index = digestAt ds r.address.digest) :
    SameCounts b p := by
  obtain ⟨coords, formers⟩ := h.coordinates good functional shape shared
  exact ⟨formers, h.constructor_count good functional shape counted coords,
    h.recursor_count (inspectBlock_minors inspected) good functional shape counted coords formers⟩

/-- An installed block that shares an address with the encoded block has a
constant at the address of each member, at the position of this member. -/
theorem positions_of_shape
    (h : BlockReading log ds addresses b table rows specs structureRoot interfaceRoot block)
    (inspected : inspectBlock records params = some b)
    (good : ¬J0.Bad log) (functional : J0.Functional log) (shape : Shape ids log p)
    (counted : Counted log ds b rows)
    (shared : ∃ r ∈ rows, ∃ c ∈ p.constants, ids.address c.index = digestAt ds r.address.digest) :
    ∀ r ∈ rows, ∃ c ∈ p.constants, AtPosition p r.member c ∧
      ids.address c.index = digestAt ds r.address.digest := by
  have counts := h.same_counts inspected good functional shape counted shared
  obtain ⟨coords, _⟩ := h.coordinates good functional shape shared
  intro r mem
  suffices found : ∃ c, AtPosition p r.member c by
    obtain ⟨c, at_⟩ := found
    exact ⟨c, at_.mem, at_, h.address_at functional coords mem at_⟩
  cases h.numbered.holds (h.members ▸ List.mem_map_of_mem mem) with
  | former role _ found =>
    have inside := counts.formers ▸ (List.getElem?_eq_some_iff.mp found).1
    exact ⟨_, .former role (List.getElem?_eq_getElem inside)⟩
  | ctor role group found =>
    have inside : r.member.i < p.original.members.length := by
      rw [counts.formers, ← h.numbered.groups]
      exact (List.getElem?_eq_some_iff.mp group).1
    have at_ := List.getElem?_eq_getElem inside
    have sub := counts.constructors at_ group ▸ (List.getElem?_eq_some_iff.mp found).1
    exact ⟨_, .ctor role at_ (List.getElem?_eq_getElem sub)⟩
  | recursor role _ found =>
    have inside := counts.recursors ▸ (List.getElem?_eq_some_iff.mp found).1
    exact ⟨_, .recursor role (List.getElem?_eq_getElem inside)⟩

/-- The same result for a placed block. Its constants have the slots of their
addresses, so the constant of a member is at the slot of the member address. -/
theorem positions {key : OracleCircuit} {publics : Array F} {batch : K.History.Batch key publics log}
    (h : BlockReading log ds addresses b table rows specs structureRoot interfaceRoot block)
    (inspected : inspectBlock records params = some b)
    (good : ¬J0.Bad log) (functional : J0.Functional log) (placed : Placed batch ids p)
    (counted : Counted log ds b rows)
    (shared : ∃ r ∈ rows, ∃ c ∈ p.constants, ids.address c.index = digestAt ds r.address.digest) :
    ∀ r ∈ rows, ∃ c ∈ p.constants, AtPosition p r.member c ∧
      ids.address c.index = digestAt ds r.address.digest ∧
      c.index = ids.slot (digestAt ds r.address.digest) := by
  intro r mem
  obtain ⟨c, inside, at_, eq⟩ :=
    h.positions_of_shape inspected good functional placed.shape counted shared r mem
  exact ⟨c, inside, at_, eq, by rw [← eq, placed.slots.addressed c inside]⟩

end BlockReading
end VLean.EndToEnd.Encoder

#print axioms VLean.EndToEnd.Encoder.BlockReading.same_counts
#print axioms VLean.EndToEnd.Encoder.BlockReading.positions_of_shape
#print axioms VLean.EndToEnd.Encoder.BlockReading.positions
