import Proof.K.History.Evidence.RuleTable
import Proof.K.History.Evidence.Columns
import Proof.K.Family.Common

/-! A rule of a typed recursor. The interface bounds its ordinal and
the two contributions at that ordinal decode to the same rule, even when
the history and the current reader use different local identifiers. -/
set_option autoImplicit false
namespace VLean.K.History
open Swirl J0 Expressions ExportCore Core.Admission TermAdmission
open Core.Families (Context)
open Core.Families.Nested (RuleRecord)
open Family.Relative (Bound bound_of_request)
open Family.Common (Checks interface_rule_unique exposed_of_provided)
open Family.RuleFields (ExposedAt rule_in_interface)
open Slot.FamilyIds (recursor)
open private RoleRead from Proof.K.History.PackageKinds

variable {key : OracleCircuit} {params : Array F} {log : Log} {ids : Assignment}
  {ds : List Declaration} {Γ : Context} {q i j ctor nf rhs : F}
  {b b' : Batch key params log} {items : List RuleRecord}

/-- The owner of a rule contribution is a recursor at the same rank. -/
theorem Batch.rule_contribution (b : Batch key params log) (layout : Layout key)
    (setup : Setup params log) (checks : Checks key)
    (sent : ((134, [q, i, j, ctor, nf, rhs]), (-1 : F)) ∈ b.events) :
    ∃ m n root, Bound b.w.traces b.events log q i (2, m, n) root := by
  obtain ⟨_, replay⟩ := setup.replay
  obtain ⟨r, active, rank, slot, _⟩ :=
    rule_in_interface b.evaluated checks.relative.rules checks.relative.members layout.judgments.addresses
      b.logged sent
  have asked := active.request (bus := 132) (message := recursor.coordinates) (by decide)
  simp only [Slot.FamilyIds.Kind.coordinates, List.map_cons, List.map_nil, total, rank, slot] at asked
  exact ⟨_, _, bound_of_request (at_ := (2, cell r.cur 26, cell r.cur 27))
    b.evaluated checks.relative.rules checks.relative.members checks.relative.sealed layout.privacy replay b.logged asked⟩

theorem Admitted.recursor_of_bound (ok : Admitted ids log ds Γ) (good : ¬Bad log)
    {m n : F} {root : Digest} (h : Bound b.w.traces b.events log q i (2, m, n) root)
    (typed : HasType Γ ((b.localReader ids).slot i)) :
    RecursorAt ds ((b.localReader ids).slot i) := by
  have tagged : Slot.Kind.tag log (ids.address ((b.localReader ids).slot i)) = 54 := by
    change Slot.Kind.tag log (ids.address (ids.slot (Address.read b.w.traces i))) = 54
    rw [ids.address_slot, Slot.Kind.tag, blocks_of_absorb good h.address]
    rfl
  have read : RoleRead log ids ((b.localReader ids).slot i) 6 := by
    rintro tag role ⟨a, same, header, rest, opened⟩ _
    have eq : Address.read b.w.traces i = a := ids.distinct same
    have old := h.address
    rw [eq] at old
    have text := (blocks_of_absorb good old).symm.trans (blocks_of_absorb good opened)
    simp only [List.cons.injEq] at text
    rw [← text.1.1, ← text.1.2.2.2.2.2.1]
    rfl
  exact (ok.column read (ok.groupedAt good tagged typed)).recursor rfl

theorem RuleCount.lt {size : Nat}
    (h : RuleCount log (Address.read b.w.traces i) size) (good : ¬Bad log)
    (entry : ExposedAt b.w.traces b.events log i j q ctor nf rhs) : j.val < size := by
  obtain ⟨_, address, _, _, _, _, opened, length⟩ := h
  obtain ⟨_, address', _, _, _, _, opened', _, pos, _⟩ := entry
  cases address.eq good address'
  have text := (blocks_of_absorb good opened).symm.trans (blocks_of_absorb good opened')
  simp only [List.cons.injEq] at text
  rw [← length, text.2.2.2]
  exact (List.getElem?_eq_some_iff.mp pos).choose

theorem RuleTable.read (layout : Layout key) (setup : Setup params log) (checks : Checks key)
    (sent : ((134, [q, i, j, ctor, nf, rhs]), (-1 : F)) ∈ b.events)
    (table : RuleTable b' ids ((b.localReader ids).slot i) items) :
    items[j.val]? = some ⟨(b.localReader ids).slot ctor, nf.val,
      readExpr (b.localReader ids) b.w.traces rhs⟩ := by
  have here := exposed_of_provided b layout setup checks sent
  have size := table.size
  change RuleCount log (ids.address (ids.slot (Address.read b.w.traces i))) items.length at size
  rw [ids.address_slot] at size
  have lt := RuleCount.lt size setup.good here
  have pos : items[j.val]? = some items[j.val] := List.getElem?_eq_getElem lt
  obtain ⟨q', i', j', ctor', nf', rhs', given, owner, ord, c, n, e⟩ := table.rows pos
  have same : Address.read b.w.traces i = Address.read b'.w.traces i' := ids.distinct owner.symm
  have index : j' = j := Fin.ext ord
  subst j'
  obtain ⟨rfl, addr, body⟩ := interface_rule_unique b b' layout layout setup setup checks checks
    ids sent given same
  have ctorEq : (b.localReader ids).slot ctor = (b'.localReader ids).slot ctor' :=
    congrArg ids.slot addr
  rw [pos, ctorEq, body, c, n, e]

end VLean.K.History
