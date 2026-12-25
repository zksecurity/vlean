import Proof.EndToEnd.Readback.Match.Family.Kinds
import Proof.EndToEnd.Readback.Match.Family.Placed
import Proof.EndToEnd.Readback.Match.Positions.Headers
import Proof.EndToEnd.Readback.Match.Recursor
import Proof.EndToEnd.Readback.Match.Scope

/-! Each constant of a submitted inductive block has a matching record in the
admitted history if one address of the block is a typed slot there.

The address opens with tag 54, so the history declares a family or a nested
block with a constant at the slot. This block has the bound digest and the
counts of the submitted block. Then each submitted member has the address of the
history constant at the same position, and both sides read one interface.

- `ScopedBlock.record_match`: the match for one member, given this block.
- `family_dependency`: the inductive case of `Slice.dependencies`. -/

set_option autoImplicit false
namespace VLean.EndToEnd
open Swirl J0 Core.Admission TermAdmission
open Core.Families (Context)
open Core.Families.Nested (PublicBlock)
open Encoder (AtPosition BlockShape MemberRow addressName digestAt inspectBlock)
open K.History (Assignment Layout Admitted Retains)
open K.History.Batch (PackageChecks)
open K.History.Reuse (Presents)
open Match (RecursorReading former_match constructor_match family_constantMatch
  nested_constantMatch placed_of_opening)

variable {key : OracleCircuit} {params : Array F} {log : J0.Log} {ids : Assignment}
  {kept : List Declaration} {Γ : Context} {claim : Claim} {names : ConLeche.Name → ConLeche.Name}

/-- The record of a member of a submitted block matches a record of the history.
`p` is the block of the history, and `at_` says that it has a constant at the
address of each member. The recursors include the auxiliary ones. -/
theorem ScopedBlock.record_match (layout : Layout key) (setup : K.History.Setup params log)
    (packages : PackageChecks key) (retain : Retains key params ids log)
    (ok : Admitted ids log kept Γ) (shared : SharedNames log claim ids.slot kept names)
    {records : List ConLeche.ConstantInfo} {n : Nat} {ds : Array Digest}
    {prior table : Encoder.Addresses} {b : BlockShape} {rows : List MemberRow}
    {specs : List Encoder.Ref} {structureRoot interfaceRoot block : Encoder.Ref}
    (inspected : inspectBlock records n = some b)
    (inBlock : ScopedBlock log claim ids.slot (scopeNames log ids.slot kept names) ds prior b table
      rows specs structureRoot interfaceRoot block)
    {p : PublicBlock} {d : Declaration} (here : Presents p d) (mem : d ∈ kept)
    (at_ : ∀ r ∈ rows, ∃ c, AtPosition p r.member c ∧
      ids.address c.index = digestAt ds r.address.digest)
    {r : MemberRow} (row : r ∈ rows) :
    ∃ src ∈ ConLeche.constantsOf (translate kept), ConstantMatch names src r.member.record := by
  have reading := inBlock.reading
  have context := inBlock.context r row
  have named := inBlock.named r row
  have under := inBlock.under row
  have exposed := reading.exposes row
  have info := inBlock.info r row
  obtain ⟨c, place, address⟩ := at_ r row
  rw [← address] at context named under exposed
  cases reading.numbered.holds (reading.members ▸ List.mem_map_of_mem row) with
  | former role _ found =>
    obtain ⟨_, _, kind⟩ := Encoder.inspectBlock_former_kind inspected (List.mem_of_getElem? found)
    cases place with
    | former _ inside =>
      exact former_match layout setup packages retain ok shared here mem inside kind context named
        exposed under info
    | ctor other => omega
    | recursor other => omega
  | @ctor cs role group found =>
    obtain ⟨_, _, _, _, kind⟩ := Encoder.inspectBlock_constructor_kind inspected
      (List.mem_of_getElem? group) (List.mem_of_getElem? found)
    cases place with
    | former other => omega
    | recursor other => omega
    | ctor _ inside child =>
      -- The parent has its own row, with the address of the former of the history.
      have first := List.getElem?_eq_getElem
        (reading.numbered.groups ▸ (List.getElem?_eq_some_iff.mp group).1)
      obtain ⟨parentRole, index, _⟩ := reading.numbered.former first
      obtain ⟨q, parent, eq⟩ := reading.row
        (List.mem_append_left _ (List.mem_append_left _ (List.mem_of_getElem? first)))
      obtain ⟨c', place', address'⟩ := at_ q parent
      have parentContext := inBlock.context q parent
      have parentNamed := inBlock.named q parent
      rw [← address'] at parentContext parentNamed
      rw [eq] at place' parentNamed
      cases place' with
      | ctor other => omega
      | recursor other => omega
      | former _ inside' =>
        rw [index] at inside'
        obtain rfl := Option.some.inj (inside.symm.trans inside')
        exact constructor_match layout setup packages retain ok shared here mem inside child
          inspected first group found kind parentContext parentNamed context named exposed under
          info
  | recursor role _ found =>
    have listed := List.mem_of_getElem? found
    cases place with
    | former other => omega
    | ctor other => omega
    | recursor _ inside =>
      have consumer : RecursorReading log claim ids.slot kept names (ids.address _) b r.member :=
        ⟨⟨_, _, inspected⟩, listed, Encoder.inspectBlock_recursor_kind inspected listed, context,
          named, _, _, _, _, under, exposed, info⟩
      have recursor := List.mem_of_getElem? inside
      cases here with
      | nested =>
        exact nested_constantMatch layout setup packages retain ok shared mem recursor consumer
      | ordinary empty =>
        obtain ⟨B, aux⟩ := p
        dsimp only at empty
        subst empty
        exact family_constantMatch layout setup packages retain ok shared mem recursor consumer

/-- The inductive case of `Slice.dependencies`. One address of the submitted
block must have a type in the kept context. Then every constant of the block has
a matching record, also each auxiliary recursor. -/
theorem family_dependency (layout : K.History.Layout key) (setup : K.History.Setup params log)
    (packages : K.History.Batch.PackageChecks key) (retain : K.History.Retains key params ids log)
    (ok : K.History.Admitted ids log kept Γ) (shared : SharedNames log claim ids.slot kept names)
    {records : List ConLeche.ConstantInfo} {parameters : Nat}
    (member : ConLeche.Declaration.indDecl records parameters ∈ claim.context) {z : J0.Digest}
    (context : ContextAddress log claim z)
    (named : Encoder.addressName log z ∈
      (ConLeche.Declaration.indDecl records parameters).constants.map (·.name))
    (typed : HasType Γ (ids.slot z)) :
    ∀ k ∈ (ConLeche.Declaration.indDecl records parameters).constants,
      ∃ src ∈ ConLeche.constantsOf (translate kept), ConstantMatch names src k := by
  intro k has
  obtain ⟨_, _, _, _, _, _, _, _, _, inspected, inBlock, r, row, rfl⟩ :=
    admitted_block_scope setup.good setup.functional ok shared member context named
  have reading := inBlock.reading
  obtain ⟨_, _, _, mem, here, placed, c, inside, address⟩ :=
    placed_of_opening setup.good retain ok (inBlock.under row) typed
  have at_ := reading.positions inspected setup.good setup.functional placed
    (reading.counted inspected) ⟨r, row, c, inside, address⟩
  have perm := Encoder.inspectBlock_members_records_perm inspected
  obtain ⟨_, among, rfl⟩ := List.mem_map.mp (perm.mem_iff.mpr has)
  obtain ⟨_, row', rfl⟩ := reading.row among
  exact inBlock.record_match layout setup packages retain ok shared inspected here mem
    (fun q found => let ⟨c, _, place, eq, _⟩ := at_ q found; ⟨c, place, eq⟩) row'

end VLean.EndToEnd

#print axioms VLean.EndToEnd.ScopedBlock.record_match
#print axioms VLean.EndToEnd.family_dependency
