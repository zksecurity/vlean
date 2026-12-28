import Proof.EndToEnd.Selection.Archive
import Proof.EndToEnd.Selection.Source
import Proof.EndToEnd.Readback.Fixed.Slots
import Proof.EndToEnd.Readback.Assignment

/-! An address of the consumer that has a type and a reserved name is a pin.

The archive gives the row that introduced each declaration, with its batch.
This batch stores a record for every slot of the declaration, so the
constraints of the slot table apply to the address. The proof does not use
the kind of the declaration after this point. -/

set_option autoImplicit false
namespace VLean.EndToEnd.Selection
open Swirl Core.Admission TermAdmission
open Core.Families (Context)
open Encoder (addressName)
open K.History
open K.Slot.Reserved (addressPin)

variable {key : OracleCircuit} {params : Array F} {log : J0.Log} {ids : Assignment}
  {ds kept : List Declaration} {Γ Δ : Context} {b : Batch key params log} {d : Declaration}
  {bound : List J0.Digest} {c : Claim} {z : J0.Digest} {i : Nat} {n : ConLeche.Name}

/-- The batch requests the slot record of the address with unit count. -/
def Recorded (b : Batch key params log) (z : J0.Digest) : Prop :=
  ∃ id tail, ((7, id :: tail), (1 : F)) ∈ b.events ∧ K.Address.read b.w.traces id = z

/-- The slot record of an enabled declaration row. -/
theorem recorded_of_active (setup : K.History.Setup params log) (checks : Checks key)
    {a : Air} {r : Frame} {out : List Event} {route : K.ExportCore.Route}
    (mem : a ∈ key.circuit.airs) (active : K.ExportCore.ActiveRow route a params r out b.events)
    (air : route.air ∈ K.AxiomSets.Source.localAirs) :
    Recorded b (route.entry params r).address := by
  obtain ⟨_, replay⟩ := setup.replay
  obtain ⟨_, _, _, _, _, _, _, _, requests⟩ :=
    K.AxiomSets.Source.requests_of_active checks.sources mem active air
  exact ⟨_, _, requests.slot, K.Slot.address_of_slot b.evaluated replay
    (K.AxiomSets.Source.local_listed active.listed air) active.accepted active.included
    active.live rfl requests.tied⟩

theorem recorded_of_stored {u : Nat} {type : VLean.Expr} (stored : Reuse.Stored b ids i u type) :
    ∃ z, i = ids.slot z ∧ Recorded b z := by
  obtain ⟨id, _, _, _, _, _, _, _, _, _, _, sent, slot, _⟩ := stored
  exact ⟨_, slot.symm, id, _, sent, rfl⟩

/-- Each constant of a placed block has a slot record in its batch. -/
theorem recorded_of_placed {p : Core.Families.Nested.PublicBlock} (placed : Reuse.Placed b ids p)
    {x : Core.Families.Constant} (mem : x ∈ p.constants) :
    ∃ z, x.index = ids.slot z ∧ Recorded b z := by
  rcases List.mem_append.mp mem with orig | aux
  · obtain ⟨e, he, rfl⟩ := List.mem_map.mp orig
    exact recorded_of_stored (placed.slots.entries e he)
  · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp aux
    exact recorded_of_stored (placed.slots.auxiliary r hr)

/-- The batch that introduced a declaration has a slot record for each of its
constants. -/
theorem recorded_of_origin (env : SelectionSetup key params log ids) (checks : Checks key)
    (origin : b.Origin ids ds Γ d) (mem : (i, n) ∈ d.constants) :
    ∃ z, i = ids.slot z ∧ Recorded b z := by
  have packages := env.rules.packages
  have ordinary {B : Core.Families.Block} (rows : b.OrdinaryRows ids B)
      (mem : (i, n) ∈ (Declaration.family B).constants) : ∃ z, i = ids.slot z ∧ Recorded b z := by
    obtain ⟨e, he, eq⟩ := List.mem_map.mp mem
    obtain rfl := congrArg Prod.fst eq
    exact recorded_of_placed rows.2.2.2 (List.mem_append_left _ (List.mem_map_of_mem he))
  cases origin with
  | @point a r out route member active single =>
    obtain rfl := congrArg Prod.fst (List.mem_singleton.mp mem)
    refine ⟨_, K.Point.point_index member active single env.layout.points b.evaluated _,
      recorded_of_active env.setup checks member active ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at single
    rcases single with h | h | h | h <;> rw [h] <;> decide
  | @quotient j a r out member active =>
    obtain rfl := congrArg Prod.fst (List.mem_singleton.mp mem)
    obtain ⟨_, _, _, _, _, _, _, _, requests⟩ := K.AxiomSets.Source.requests_of_active
      checks.sources member active (by decide : 211 ∈ K.AxiomSets.Source.localAirs)
    exact ⟨_, rfl, _, _, requests.slot, rfl⟩
  | direct front s rank facts =>
    exact ordinary (b.direct_rows ids env.layout env.setup packages s) mem
  | staged front row sealed rank facts =>
    exact ordinary (b.staged_rows ids env.layout env.setup packages row sealed) mem
  | nested front row recovers cert rank facts =>
    obtain ⟨_, slots⟩ := b.nested_reuse ids env.layout env.setup packages.parents row recovers
      packages.recursorNames packages.nested.members.spans
    obtain ⟨x, hx, eq⟩ := List.mem_map.mp mem
    obtain rfl := congrArg Prod.fst eq
    rcases List.mem_append.mp hx with orig | aux
    · obtain ⟨e, he, rfl⟩ := List.mem_map.mp orig
      exact recorded_of_stored (slots.entries e he)
    · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp aux
      exact recorded_of_stored (slots.auxiliary r hr)

/-- Every typed slot belongs to a declaration of the history, and the batch
that introduced this declaration has the slot record of the address. -/
theorem Archive.typed_implies_record (env : SelectionSetup key params log ids)
    (checks : Checks key) (full : Admitted ids log ds Γ)
    (archive : Archive key params log ids bound ds kept Δ) (typed : HasType Γ (ids.slot z)) :
    ∃ d ∈ ds, ∃ n, (ids.slot z, n) ∈ d.constants ∧
      ∃ b : Batch key params log, Introduced b ids ds kept d ∧
        Available b ids bound Δ (2^28) ∧ Recorded b z := by
  obtain ⟨n, entry⟩ := (typeInHistory full.reaches _).mp typed
  obtain ⟨d, mem, named⟩ := List.mem_flatMap.mp entry
  obtain ⟨b, intro_, past⟩ := archive d mem
  obtain ⟨_, _, _, _, _, _, origin⟩ := id intro_
  obtain ⟨y, same, record⟩ := recorded_of_origin env checks origin named
  obtain rfl := ids.distinct same
  exact ⟨d, mem, n, named, b, intro_, past, record⟩

/-- The same for a typed slot number that is not given by an address. -/
theorem Archive.typed_slot (env : SelectionSetup key params log ids)
    (checks : Checks key) (full : Admitted ids log ds Γ)
    (archive : Archive key params log ids bound ds kept Δ) (typed : HasType Γ i) :
    ∃ z, i = ids.slot z ∧ ∃ b : Batch key params log, Recorded b z := by
  obtain ⟨n, entry⟩ := (typeInHistory full.reaches _).mp typed
  obtain ⟨d, mem, named⟩ := List.mem_flatMap.mp entry
  obtain ⟨b, ⟨_, _, _, _, _, _, origin⟩, _⟩ := archive d mem
  obtain ⟨z, same, record⟩ := recorded_of_origin env checks origin named
  exact ⟨z, same, b, record⟩

/-- A typed address of the consumer with one of the 36 reserved names is a pin. -/
theorem Archive.protected (env : SelectionSetup key params log ids) (checks : Checks key)
    (full : Admitted ids log ds Γ) (archive : Archive key params log ids bound ds kept Δ)
    (context : ContextAddress log c z) (locked : addressName log z ∈ Reserved.protectedNames)
    (typed : HasType Γ (ids.slot z)) : ∃ i : Pins.Index, z = addressPin params i := by
  obtain ⟨_, _, _, _, b, _, _, _, _, sent, rfl⟩ :=
    archive.typed_implies_record env checks full typed
  exact context.protected_slot env.layout env.setup env.rules.packages sent locked

/-- **A typed address of the consumer with a fixed name is a pin.** -/
theorem Archive.fixed (env : SelectionSetup key params log ids) (checks : Checks key)
    (full : Admitted ids log ds Γ) (archive : Archive key params log ids bound ds kept Δ)
    (context : ContextAddress log c z) (fixed : addressName log z ∈ fixedNames)
    (typed : HasType Γ (ids.slot z)) : ∃ i : Pins.Index, z = addressPin params i :=
  archive.protected env checks full context (fixed_protected _ fixed) typed

/-- The internal name and the name of the consumer agree at a typed address if
one of them is reserved. -/
theorem Archive.protected_agrees (env : SelectionSetup key params log ids) (checks : Checks key)
    (full : Admitted ids log ds Γ) (archive : Archive key params log ids bound ds kept Δ)
    (context : ContextAddress log c z) (typed : HasType Γ (ids.slot z))
    (locked : ids.name (ids.slot z) ∈ Reserved.protectedNames ∨
      addressName log z ∈ Reserved.protectedNames) :
    ids.name (ids.slot z) = addressName log z :=
  env.rules.named.read env.setup (locked.elim id fun h =>
    env.rules.named.protected.mpr (archive.protected env checks full context h typed))

/-- `FixedAgreement` at one typed address of the consumer. -/
theorem Archive.fixed_agrees (env : SelectionSetup key params log ids) (checks : Checks key)
    (full : Admitted ids log ds Γ) (archive : Archive key params log ids bound ds kept Δ)
    (context : ContextAddress log c z) (typed : HasType Γ (ids.slot z)) :
    ids.name (ids.slot z) ∈ fixedNames ∨ addressName log z ∈ fixedNames →
      ids.name (ids.slot z) = addressName log z := fun fixed =>
  archive.protected_agrees env checks full context typed
    (fixed.imp (fixed_protected _) (fixed_protected _))

theorem Archive.fixed_iff (env : SelectionSetup key params log ids) (checks : Checks key)
    (full : Admitted ids log ds Γ) (archive : Archive key params log ids bound ds kept Δ)
    (context : ContextAddress log c z) (typed : HasType Γ (ids.slot z)) :
    ids.name (ids.slot z) ∈ fixedNames ↔ addressName log z ∈ fixedNames := by
  have agree := archive.fixed_agrees env checks full context typed
  exact ⟨fun h => agree (.inl h) ▸ h, fun h => (agree (.inr h)).symm ▸ h⟩

end VLean.EndToEnd.Selection

#print axioms VLean.EndToEnd.Selection.Archive.typed_implies_record
#print axioms VLean.EndToEnd.Selection.Archive.typed_slot
#print axioms VLean.EndToEnd.Selection.Archive.protected
#print axioms VLean.EndToEnd.Selection.Archive.fixed
#print axioms VLean.EndToEnd.Selection.Archive.fixed_agrees
#print axioms VLean.EndToEnd.Selection.Archive.fixed_iff
