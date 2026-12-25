import Proof.K.History.Evidence.OwnerParent.Local

/-! The owner of a constructor whose inductive type is typed in the history.

`Evidence/Owner.lean` starts from a typed constructor. Here only the parent of
the request is typed. The slot record of the constructor has a rank.

At rank zero the slot is imported. The entry that the import supplies gives the
constructor a type in the history, and `Batch.ctorOf_of_history` applies.

At any other rank the constructor has a row in the batch, and it is counted by
the block of this row (`Batch.counted_of_local`). The batch may declare again a
block that the history has. No two ranks are compared. -/
set_option autoImplicit false
namespace VLean.K.History.Batch
open Swirl J0 Expressions Core Core.Admission TermAdmission
open Core.Families (Context)
open private Batch.role_read from Proof.K.History.PackageKinds

variable {key : OracleCircuit} {params : Array F} {log : Log} {ids : Assignment}
  {ds : List Declaration} {Γ : Context} (b : Batch key params log)

/-- A slot record names its rank. -/
theorem slot_rank (layout : Layout key) {i kind : F} {tail : List F}
    (read : ((7, i :: kind :: tail), (1 : F)) ∈ b.events) :
    ∃ u ty v hv ax rank rest, tail = u :: ty :: v :: hv :: ax :: rank :: rest := by
  obtain ⟨_, balance, ext⟩ := b.evaluated.balance
  obtain ⟨s, t, j, bus, found⟩ := Stores.lookup_of_evaluate b.evaluated.decoded layout.stores
    b.evaluated.evaluation balance ext (by decide : 7 ∈ Stores.storeBuses) read
  have eq : s = .slot := by cases s <;> simp [Stores.Store.bus] at bus ⊢
  subst s
  exact ⟨_, _, _, _, _, _, _, (List.cons.inj found.fieldsEq).2⟩

/-- An imported slot is typed in every history that supplies the imports. -/
theorem import_typed (layout : Layout key) (setup : Setup params log)
    (arities : Slot.checkImportArities key = true) (ok : Admitted ids log ds Γ)
    (imports : Supplies ids log ds b.events) {i kind u ty v hv ax : F} {tail : List F}
    (read : ((7, i :: kind :: u :: ty :: v :: hv :: ax :: 0 :: tail), (1 : F)) ∈ b.events) :
    HasType Γ ((b.localReader ids).slot i) := by
  obtain ⟨_, replay⟩ := setup.replay
  have inv := layout.judgments.declarations
  obtain ⟨route, a, r, out, addr, _, origin⟩ := (Slot.owner_of_request b.evaluated inv.owner read).source
    b.evaluated inv.sources replay b.logged setup.good (imports (List.suffix_refl _) ok (agrees_self _))
  obtain ⟨_, src, semantic⟩ := origin.resolve_right fun local_ => local_.1 rfl
  have opened := src.import_opening b.evaluated layout.importKinds arities inv.interfaces
    inv.quotients replay b.logged (Slot.RecChain.recChain b.evaluated inv.chains b.logged) read
  change HasType Γ (ids.slot (Address.read b.w.traces i))
  rw [addr]
  exact ⟨_, _, _, semantic.type opened⟩

/-- **The owner of a constructor with a typed parent.** The type of the
constructor is not a premise. -/
theorem ctorOf_of_parent (layout : Layout key) (setup : Setup params log) (checks : OwnerChecks key)
    (ok : Admitted ids log ds Γ) (ev : Evidence ids log ds) (fields : Fields ids log ds)
    (imports : Supplies ids log ds b.events) {i parent index : F}
    (sent : ((86, [i, parent, index]), (1 : F)) ∈ b.events)
    (typed : HasType Γ ((b.localReader ids).slot parent)) :
    Γ.2.ctorOf ((b.localReader ids).slot i) ((b.localReader ids).slot parent) index.val := by
  have owners := checks.nested.positions
  have owner := b.ctor_owner layout owners sent
  obtain ⟨_, slot⟩ := owner.ctorSlot
  obtain ⟨u, ty, v, hv, ax, rank, rest, rfl⟩ := b.slot_rank layout slot
  by_cases zero : rank = 0
  · subst zero
    exact b.ctorOf_of_history layout setup owners ok ev fields sent
      (b.import_typed layout setup checks.fields.arities ok imports slot)
  have pair := b.pair_of_owner ids layout owners sent
  obtain ⟨_, former⟩ := owner.formerSlot
  have tagged : Slot.Kind.tag log (ids.address ((b.localReader ids).slot parent)) = 54 := by
    obtain ⟨_, _, own, _⟩ := pair
    rw [Slot.Kind.tag, blocks_of_absorb setup.good own]
    rfl
  have col := ok.column (Batch.role_read b layout setup ids former)
    (ok.groupedAt setup.good tagged typed)
  exact ctorOf_of_counted setup.good setup.functional ok ev fields
    (b.counted_of_local ids layout setup checks slot zero pair) pair index.isLt ⟨_, rfl⟩ (col.former rfl)

end VLean.K.History.Batch

#print axioms VLean.K.History.Batch.counted_of_local
#print axioms VLean.K.History.Batch.import_typed
#print axioms VLean.K.History.Batch.ctorOf_of_parent
