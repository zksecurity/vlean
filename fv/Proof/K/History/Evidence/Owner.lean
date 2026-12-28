import Proof.K.History.Evidence.Read

/-! A constructor in the admitted history has one parent and ordinal.
The committed constructor count rules out a wraparound of the ordinal. -/
set_option autoImplicit false
namespace VLean.K.History
open Swirl J0 Expressions Core Core.Admission TermAdmission
open Core.Families (Context)
open Family.Parent (PairAt)
open FamilySoundness.NestedSourceEnv (former_entry)
open Nested.Formation.Sources (ctor_published)
open private Batch.role_read from Proof.K.History.PackageKinds

variable {key : OracleCircuit} {params : Array F} {log : Log} {ids : Assignment}
  {ds : List Declaration} {Γ : Context}

theorem ordinal_of_pair {parent parent' ctor : Digest} {j : Nat} {index : F}
    (good : ¬Bad log) (left : PairAt log parent ctor j)
    (right : PairAt log parent' ctor index.val) (bound : j < 2013265921) : j = index.val := by
  obtain ⟨_, _, _, own⟩ := left
  obtain ⟨_, _, _, own'⟩ := right
  have eq := (blocks_of_absorb good own).symm.trans (blocks_of_absorb good own')
  simp only [List.cons.injEq, and_true, true_and] at eq
  have ord : ofNat j = ofNat index.val := eq.1.2
  rw [show ofNat index.val = index from Fin.ext (Nat.mod_eq_of_lt index.isLt)] at ord
  exact (Nat.mod_eq_of_lt bound).symm.trans (congrArg Fin.val ord)

theorem Batch.ctorOf_of_history (b : Batch key params log) (layout : Layout key)
    (setup : Setup params log) (owners : Slot.CtorPositions.checkInventory key = true)
    (ok : Admitted ids log ds Γ) (ev : Evidence ids log ds) (fields : Fields ids log ds)
    {i parent index : F}
    (sent : ((86, [i, parent, index]), (1 : F)) ∈ b.events)
    (typed : HasType Γ ((b.localReader ids).slot i)) :
    Γ.2.ctorOf ((b.localReader ids).slot i) ((b.localReader ids).slot parent) index.val := by
  obtain ⟨_, slot⟩ := (b.ctor_owner layout owners sent).ctorSlot
  have pair := b.pair_of_owner ids layout owners sent
  have tagged : Slot.Kind.tag log (ids.address ((b.localReader ids).slot i)) = 54 := by
    obtain ⟨_, _, _, own⟩ := pair
    rw [Slot.Kind.tag, blocks_of_absorb setup.good own]
    rfl
  have col := ok.column (Batch.role_read b layout setup ids slot)
    (ok.groupedAt setup.good tagged typed)
  obtain ⟨B, orig, m, hit, j, k, pos, eq⟩ := col.ctor rfl
  have known := (ev.origin orig).pairs m hit pos
  rw [eq] at known
  have same := known.former_unique setup.good setup.functional pair
  obtain ⟨l, loc⟩ := List.getElem?_of_mem hit
  obtain ⟨addr, address, _⟩ := ok.bound_origin orig _ (former_entry loc)
  change m.former.index = ids.slot addr at address
  have p : m.former.index = (b.localReader ids).slot parent := by
    change m.former.index = ids.slot (Address.read b.w.traces parent)
    rw [address]
    change ids.address m.former.index = ids.address (ids.slot (Address.read b.w.traces parent)) at same
    rw [address, ids.address_slot, ids.address_slot] at same
    exact congrArg ids.slot same
  obtain ⟨_, _, nc, _, _, _, _, size, _⟩ := (fields.memberFields orig).former m hit
  have lt : j < m.ctors.length := (List.getElem?_eq_some_iff.mp pos).choose
  have ord := ordinal_of_pair setup.good known pair
    (lt.trans (show m.ctors.length < 2013265921 by rw [← size]; exact nc.isLt))
  change k.index = (b.localReader ids).slot i at eq
  rw [← eq, ← p, ← ord]
  exact (ctor_published ok.reaches orig hit pos).1

end VLean.K.History
