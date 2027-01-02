import Proof.J0.AddressHeader
import Proof.EndToEnd.Readback.Reserved.Auto.Missing
import Proof.EndToEnd.Readback.Reserved.Names
import Proof.K.History.Evidence.Retention

/-! Authentication of the reserved point `autoParam`.

A point bound to pin 33 has the type and the body of the setup transcript, over
the slot of `Lean.Syntax` (node 9640). Its type is checked in the history, so
this slot is declared before the point. The address of the slot is that of a
block member, and the evidence kept with the block gives the rest: the block is
nested, it has no parameters and no universes, and its first constructor is
`missing`, without fields and with the type `Lean.Syntax`.

The two names come from the assignment. `Labels` gives the one of node 9640,
and `missing` is the premise on the address of the first constructor. -/

set_option autoImplicit false
namespace VLean.EndToEnd.Pins
open Swirl K Core.Admission
open K.History (Assignment Admitted Retains)
open K.History.Batch (PackageChecks)
open K.Slot.Reserved (addressPin)
open K.Point (Binding)
open Core.Families (Context)
open Core.Families.Nested (PublicBlock)
open TermAdmission (HasType References)

variable {arena : Nat → Vector F 8} {params : Array F} {log : J0.Log} {ids : Assignment}
  {key : OracleCircuit} {ds : List Declaration} {Γ : Context} {q : Point}

/-- The assignment names the address of the first constructor of `Lean.Syntax`. -/
def MissingLabel (arena : Nat → Vector F 8) (log : J0.Log) (ids : Assignment) : Prop :=
  ∀ d, J0.Absorb log J0.zero [address![54, 1, 0, 0], (arena 9639).toList] d →
    ids.name (ids.slot d) = .str Reserved.leanSyntaxName "missing"

/-- **The declaration of `Lean.Syntax`.** If its slot has a type in the history,
then a nested block of the history declares it with a nullary `missing`. -/
theorem syntax_witness (replay : ExportCore.SetupReplay arena params log)
    (layout : K.History.Layout key) (setup : K.History.Setup params log)
    (checks : PackageChecks key) (retain : Retains key params ids log)
    (labels : ReservedNames.Labels arena ids) (missing : MissingLabel arena log ids)
    (ok : Admitted ids log ds Γ) (typed : HasType Γ (ids.slot (arena 9640).toList)) :
    ∃ p ∈ nestedBlocks ds, Reserved.syntaxWitness (ids.slot (arena 9640).toList) p = true := by
  have good := setup.good
  have tag : Slot.Kind.tag log (ids.address (ids.slot (arena 9640).toList)) = 54 := by
    rw [ids.address_slot, Slot.Kind.tag, syntax_address replay good]
    rfl
  obtain ⟨p, d, b, presents, mem, placed, c, inside, index⟩ :=
    (ok.placements retain).at_index (ok.groupedAt good tag typed)
  obtain ⟨m, among, former⟩ := syntax_member replay good placed.shape inside index
  cases presents with
  | ordinary none => exact (syntax_nested replay good placed.shape among former none).elim
  | nested =>
    obtain ⟨universes, parameters, _⟩ := syntax_dims replay good placed.shape among former
    obtain ⟨k, first, fields, opened⟩ := missing_ctor replay good placed.shape among former
    obtain ⟨j, position⟩ := List.getElem?_of_mem among
    have formerEntry := FamilySoundness.NestedSourceEnv.former_entry position
    have ctorEntry := FamilySoundness.NestedSourceEnv.ctor_entry position first
    have stored := placed.slots.entries _ ctorEntry
    have type := missing_stored replay layout setup checks stored opened
    have named : ∀ {e}, e ∈ p.original.entries → ids.name e.constant.index = e.constant.name :=
      fun hit => ok.recorded.named (List.mem_flatMap.mpr ⟨_, mem, List.mem_map.mpr
        ⟨_, List.mem_append_left _ (List.mem_map_of_mem hit), rfl⟩⟩)
    have formerName : m.former.name = Reserved.leanSyntaxName := by
      refine (named formerEntry).symm.trans ?_
      rw [show (_ : Core.Families.Entry).constant.index = _ from former]
      exact labels 9640 _ (by decide)
    have ctorName : k.name = m.former.name.str "missing" := by
      refine (named ctorEntry).symm.trans ?_
      obtain ⟨id, _, _, _, _, _, _, _, _, _, _, _, at_, _⟩ := stored
      change ids.slot (Address.read b.w.traces id) = k.index at at_
      change ids.name k.index = _
      rw [formerName, ← at_]
      rw [← at_, ids.address_slot] at opened
      exact missing _ opened
    refine ⟨p, List.mem_filterMap.mpr ⟨_, mem, rfl⟩, ?_⟩
    change k.type = _ at type
    simp only [Reserved.syntaxWitness, Bool.and_eq_true, beq_iff_eq, List.any_eq_true]
    refine ⟨⟨universes, parameters⟩, m, among, ⟨former, formerName⟩, k, List.mem_of_getElem? first,
      ⟨ctorName, fields⟩, ?_⟩
    rw [type]
    exact beq_self_eq_true _

/-- **The `autoParam` point passes the reserved check** over the nested blocks
of the history in which its type is checked. -/
theorem autoParam_matches (replay : ExportCore.SetupReplay arena params log)
    (layout : K.History.Layout key) (setup : K.History.Setup params log)
    (checks : PackageChecks key) (retain : Retains key params ids log)
    (labels : ReservedNames.Labels arena ids) (missing : MissingLabel arena log ids)
    (ok : Admitted ids log ds Γ)
    (binding : Binding log (Judgment.references log ids.slot) (addressPin params autoParamIndex) q)
    (name : q.name = label autoParamIndex) (typed : References (HasType Γ) q.type) :
    Reserved.autoParamMatches (nestedBlocks ds) q = true := by
  obtain ⟨index, n, universes, type, value⟩ := q
  obtain ⟨rfl, rfl, rfl⟩ := autoParam_definition replay setup.good binding
  obtain ⟨p, mem, witness⟩ :=
    syntax_witness replay layout setup checks retain labels missing ok typed.2.1
  cases name
  change (_ && _ && _) = true
  simp only [Bool.and_eq_true, beq_iff_eq, List.any_eq_true]
  exact ⟨⟨by decide, by decide⟩, trivial, p, mem, witness⟩

/-- The form that the admission of a point asks for. -/
theorem autoParam_authentic (replay : ExportCore.SetupReplay arena params log)
    (layout : K.History.Layout key) (setup : K.History.Setup params log)
    (checks : PackageChecks key) (retain : Retains key params ids log)
    (labels : ReservedNames.Labels arena ids) (missing : MissingLabel arena log ids)
    (ok : Admitted ids log ds Γ)
    (binding : Binding log (Judgment.references log ids.slot) (addressPin params autoParamIndex) q)
    (name : q.name = label autoParamIndex) (typed : References (HasType Γ) q.type) :
    Reserved.pointMatchesWithAutoParam (nestedBlocks ds) (canonical ds) q = true := by
  rw [Reserved.pointMatchesWithAutoParam, autoParam_matches replay layout setup checks retain labels
    missing ok binding name typed, Bool.or_true]

end VLean.EndToEnd.Pins

#print axioms VLean.EndToEnd.Pins.syntax_witness
#print axioms VLean.EndToEnd.Pins.autoParam_matches
#print axioms VLean.EndToEnd.Pins.autoParam_authentic
