import Proof.EndToEnd.Readback.Pins
import Proof.EndToEnd.Readback.Names
import Proof.K.History.PrimitiveNames

/-! Give each address a stable slot. Start with distinct numeric names,
then assign the 36 reserved names to the slots of the setup addresses.
The rest of the history may use fresh internal names. -/

set_option autoImplicit false
namespace VLean.EndToEnd.Pins
open Swirl K Core Core.Admission Encoder
open K.History (Assignment)
open K.Slot.Reserved (addressPin addressSlot)
open private extend_names from Proof.EndToEnd.Readback.Names

def Named (params : Array F) (ids : Assignment) : Prop :=
  ∀ i : Index, ids.name (ids.slot (addressPin params i)) = label i

variable {params : Array F} {log : J0.Log} {ids : Assignment}

theorem assign (setup : K.History.Setup params log)
    (keep : List Declaration → Families.Context → Prop) :
    ∃ ids : Assignment, ids.slot = Encoder.addressSlot ∧ ids.keep = keep ∧ Named params ids := by
  obtain ⟨_, replay⟩ := setup.replay
  let fresh := ConLeche.Name.num .anonymous
  have inj : Function.Injective fresh := by intro i j h; exact (ConLeche.Name.num.inj h).2
  obtain ⟨rename, _, agree⟩ := extend_names
    (fresh ∘ Encoder.addressSlot ∘ (fun i : Index => addressPin params i)) label
    (fun _ => False) Set.univ (Set.finite_univ)
    (inj.comp (addressSlot_injective.comp (distinct replay setup.good)))
    label_injective.injOn (by simp)
  exact ⟨⟨Encoder.addressSlot, rename ∘ fresh, addressSlot_injective,
    rename.injective.comp inj, keep⟩, rfl, rfl, fun i => agree i (Set.mem_univ _)⟩

theorem Named.at_label (named : Named params ids) {d : J0.Digest} {i : Index} :
    ids.name (ids.slot d) = label i ↔ d = addressPin params i := by
  rw [← named i]
  exact (ids.labels.comp ids.distinct).eq_iff

theorem Named.protected (named : Named params ids) {d : J0.Digest} :
    ids.name (ids.slot d) ∈ Reserved.protectedNames ↔
      ∃ i : Index, d = addressPin params i := by
  simp only [protected_iff, named.at_label]

theorem Named.read (named : Named params ids) (setup : K.History.Setup params log)
    {d : J0.Digest} (locked : ids.name (ids.slot d) ∈ Reserved.protectedNames) :
    ids.name (ids.slot d) = addressName log d := by
  obtain ⟨_, replay⟩ := setup.replay
  obtain ⟨i, rfl⟩ := named.protected.mp locked
  exact (named i).trans (Pins.read replay setup.good i).2.symm

private theorem fixed_protected : ∀ n ∈ fixedNames, n ∈ Reserved.protectedNames := by
  decide

theorem Named.fixed (named : Named params ids) {p : Equiv.Perm Block} {seen : Finset Block}
    (setup : K.History.Setup params (J0.Encoding.logOf p seen)) {c : Claim} {e : K.Entry}
    (statement : StatementOpening p seen c e)
    (reached : ∀ d, ContextAddress (J0.Encoding.logOf p seen) c d →
      addressName (J0.Encoding.logOf p seen) d ∈ fixedNames →
      ∃ i : Index, d = addressPin params i) :
    FixedAgreement ids (J0.Encoding.logOf p seen) c e := by
  intro d vis relevant
  apply named.read setup
  rcases relevant with h | h
  · exact fixed_protected _ h
  rcases vis with rfl | dep
  · obtain ⟨_, _, _, _, _, _, _, _, run, eq, _⟩ := statement
    rw [eq, run.target_name setup.good] at h
    exact ((claimProgram_target run.program).1 (fixed_protected _ h)).elim
  exact named.protected.mpr (reached d dep h)

theorem Named.primitive (named : Named params ids) (n : Nat) (lt : n < 15) :
    ids.name (ids.slot (NatOp.pinDigest params n)) =
      (if n = 14 then ConLeche.natSuccName else primitiveName (n + 1)) := by
  have table : ∀ j < 15, ∃ i : Index, NatOp.pin j = K.Slot.Reserved.addressSlot i ∧
      (if j = 14 then ConLeche.natSuccName else primitiveName (j + 1)) = label i := by
    decide
  obtain ⟨i, eq, name⟩ := table n lt
  rw [NatOp.pinDigest, eq, name]
  exact named i

end VLean.EndToEnd.Pins
