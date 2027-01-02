import Proof.EndToEnd.Selection.Basis.Setup
import Proof.EndToEnd.Readback.Pins
import Proof.K.History.Batch

/-! The names `Nat` and `Eq` in a claim belong to the reserved addresses.

The consumer accepts a claim only if the declaration with such a name is the
pinned block of con-leche, up to the names of its level parameters. Its
encoding does not depend on these names, so its addresses are the ones that
the setup of the kernel signs. Nothing here uses a history or a typing
judgment. -/

set_option autoImplicit false
namespace VLean.EndToEnd.Selection
open VLean.EndToEnd.Selection.Basis (At Shared basis_owner nat_copy eq_copy nat_nodes eq_node)
open Encoder (addressName)
open ConLeche (eqName natName natZeroName natSuccName)
open K.Slot.Reserved (addressPin addressNode pinDigests_of_replay)

/-- The reserved indices of the names whose address is fixed by a basis block. -/
def basisPins : List (ConLeche.Name × Pins.Index) :=
  [(natName, ⟨0, by decide⟩), (natZeroName, ⟨1, by decide⟩), (natSuccName, ⟨2, by decide⟩),
    (eqName, ⟨11, by decide⟩)]

theorem basisPins_label : ∀ e ∈ basisPins, Pins.label e.2 = e.1 := by decide

variable {params : Array Swirl.F} {log : J0.Log} {c : Claim} {z : J0.Digest}

/-- An address of the context whose name is in the list is the reserved
address with this name. -/
theorem context_basis_pin (setup : K.History.Setup params log)
    (context : ContextAddress log c z) {n : ConLeche.Name} {i : Pins.Index}
    (listed : (n, i) ∈ basisPins) (named : addressName log z = n) :
    z = addressPin params i := by
  obtain ⟨arena, replay⟩ := setup.replay
  have shared : Shared arena params log := ⟨replay, setup.functional⟩
  obtain ⟨_, _, _, ds, _, _, order, table, _, m, record, run, resolved, built, found, rfl⟩ :=
    context
  rw [(run.table_named setup.good resolved built).lookup found] at named
  subst named
  obtain ⟨d, mem, owns⟩ := List.mem_flatMap.mp
    ((run.table_lookup_iff setup.good resolved built).mp ⟨record, found⟩)
  obtain ⟨_, _, _, _, at_⟩ := run.encoded_at setup.good resolved built mem
  have finish {k : Nat} (node : addressNode i = k)
      (made : ∃ a, table.lookup m = some a ∧ At arena ds a.digest k) :
      Encoder.digestAt ds record.digest = addressPin params i := by
    obtain ⟨a, hit, eq⟩ := made
    obtain rfl := Option.some.inj (hit.symm.trans found)
    rw [(pinDigests_of_replay replay i.isLt).2, node]
    exact eq
  simp only [basisPins, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at listed
  rcases listed with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · obtain ⟨_, _, rfl, ok⟩ := basis_owner (kind := .natK) (by decide) (by decide) resolved mem owns
    obtain ⟨_, _, rfl⟩ := nat_copy ok
    exact finish (k := 614) (by decide +kernel) (nat_nodes shared at_ (natName, 614) (by decide))
  · obtain ⟨_, _, rfl, ok⟩ := basis_owner (kind := .natK) (by decide) (by decide) resolved mem owns
    obtain ⟨_, _, rfl⟩ := nat_copy ok
    exact finish (k := 616) (by decide +kernel)
      (nat_nodes shared at_ (natZeroName, 616) (by decide))
  · obtain ⟨_, _, rfl, ok⟩ := basis_owner (kind := .natK) (by decide) (by decide) resolved mem owns
    obtain ⟨_, _, rfl⟩ := nat_copy ok
    exact finish (k := 618) (by decide +kernel)
      (nat_nodes shared at_ (natSuccName, 618) (by decide))
  · obtain ⟨_, _, rfl, ok⟩ := basis_owner (kind := .eqK) (by decide) (by decide) resolved mem owns
    obtain ⟨_, _, _, nodup, rfl⟩ := eq_copy ok
    exact finish (k := 3072) (by decide +kernel) (eq_node shared nodup at_)

/-- The address named `Nat` in a claim is the reserved address of `Nat`. -/
theorem context_nat_pin (setup : K.History.Setup params log)
    (context : ContextAddress log c z) (named : addressName log z = natName) :
    ∃ i : Pins.Index, Pins.label i = natName ∧ z = addressPin params i :=
  ⟨⟨0, by decide⟩, by decide, context_basis_pin setup context (by simp [basisPins]) named⟩

/-- The address named `Eq` in a claim is the reserved address of `Eq`. -/
theorem context_eq_pin (setup : K.History.Setup params log)
    (context : ContextAddress log c z) (named : addressName log z = eqName) :
    ∃ i : Pins.Index, Pins.label i = eqName ∧ z = addressPin params i :=
  ⟨⟨11, by decide⟩, by decide, context_basis_pin setup context (by simp [basisPins]) named⟩

end VLean.EndToEnd.Selection

#print axioms VLean.EndToEnd.Selection.context_basis_pin
#print axioms VLean.EndToEnd.Selection.context_nat_pin
#print axioms VLean.EndToEnd.Selection.context_eq_pin
