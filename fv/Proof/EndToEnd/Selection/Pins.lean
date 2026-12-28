import Proof.EndToEnd.Selection.Pins.Application
import Proof.EndToEnd.Selection.Pins.Checked
import Proof.EndToEnd.Selection.Basis

/-! Address agreement at each implicit dependency of a string literal.
The consumer checks the reference exports at these names. The proof follows
the resolver's order and compares their preimages to the setup graph. -/

set_option autoImplicit false
namespace VLean.EndToEnd.Selection
open Encoder (addressName)
open Encoder.Pin (edge table values slice_value writes_of_run faithful_of_functional table_checked)
open K.Slot.Reserved (addressPin addressNode pinDigests_of_replay)
open private interfacePins declNames from Proof.EndToEnd.Encoder

variable {params : Array Swirl.F} {log : J0.Log} {c : Claim} {z : J0.Digest} {n : ConLeche.Name}

def stringPins : List Pins.Index :=
  [⟨5, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩,
    ⟨8, by decide⟩, ⟨9, by decide⟩, ⟨10, by decide⟩]

private theorem listed : stringPins.map Pins.label = interfacePins := by decide +kernel

set_option maxRecDepth 3000 in
private theorem nodes : stringPins.all (fun i => edge table (Pins.label i) (addressNode i)) = true := by
  decide +kernel

theorem context_interface_pin (setup : K.History.Setup params log)
    (context : ContextAddress log c z) (named : addressName log z = n)
    (listed_ : n ∈ interfacePins) :
    ∃ i : Pins.Index, Pins.label i = n ∧ z = addressPin params i := by
  obtain ⟨arena, replay⟩ := setup.replay
  obtain ⟨h, faithful⟩ := faithful_of_functional setup.functional
  obtain ⟨_, _, _, ds, _, _, order, all, _, m, record, run, resolved, built, found, rfl⟩ :=
    context
  rw [(run.table_named setup.good resolved built).lookup found] at named
  subst named
  obtain ⟨d, mem, owns⟩ := List.mem_flatMap.mp
    ((run.table_lookup_iff setup.good resolved built).mp ⟨record, found⟩)
  have pin := Encoder.interfacePins_subset listed_
  obtain ⟨slice, closed⟩ := Encoder.resolveClaim_pinSlice resolved pin mem owns
  obtain ⟨i, inside, label⟩ := List.mem_map.mp (listed ▸ listed_ : m ∈ stringPins.map Pins.label)
  have used := List.all_eq_true.mp nodes i inside
  rw [label] at used
  have eq := slice_value replay faithful closed table_checked
    (writes_of_run run setup.good faithful resolved built) pin ⟨_,mem,owns⟩ used
  refine ⟨i, label, ?_⟩
  rw [(pinDigests_of_replay replay i.isLt).2]
  rw [values, found] at eq
  exact eq

theorem context_literal_pin (setup : K.History.Setup params log)
    (context : ContextAddress log c z) (named : addressName log z = n)
    (lit : n ∈ [ConLeche.stringName, ConLeche.stringOfListName, ConLeche.listNilName,
      ConLeche.listConsName, ConLeche.charName, ConLeche.charOfNatName, ConLeche.natName]) :
    ∃ i : Pins.Index, Pins.label i = n ∧ z = addressPin params i := by
  by_cases nat : n = ConLeche.natName
  · subst nat; exact context_nat_pin setup context named
  apply context_interface_pin setup context named
  simp only [interfacePins, List.mem_cons, List.not_mem_nil] at lit ⊢
  tauto

end VLean.EndToEnd.Selection

#print axioms VLean.EndToEnd.Selection.context_literal_pin
