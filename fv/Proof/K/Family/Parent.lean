import Proof.K.Family.Parent.Local
import Proof.K.Family.Parent.Nested
import Proof.K.History.Window

/-! The parent of a constructor that a batch reads.

A slot record of a constructor with a nonzero rank has its source in the batch.
The source is a row of AIR 212, 214 or 242 that admits the constructor. The
batch then also has a slot record of the inductive type at the same rank, and
the addresses of the two slots open to one member index and one payload.

The history records the constructors of each inductive type by index. Suppose
that each recorded pair has addresses that open in the same way. In a log
without collisions the address of a constructor fixes the member index and the
payload, and the log is functional, so the constructor fixes the address of its
type. The type found in the batch is therefore the recorded type. If a record
of that type has a rank below the start of a certificate, then the record of
the constructor has the same rank, which is `EarlierConstructors`. No relation
between the ranks of the two records is assumed. -/

set_option autoImplicit false
namespace VLean.K.Family.Parent
open Swirl J0 Expressions ExportCore
open LevelNorm (Member)
open Judgment.Normal (Active)
open Nested.Header (contains)
open Nested.Publication (active_of_row)
open Slot.Kind (groupedRole)
open Slot.CtorPositions (absorb_functional)

variable {key : OracleCircuit} {params : Array F} {log : Log} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events out : List Event}
  {a : Air} {r : Frame} {route : Route}

/-- The checks of the rows that admit the constructors of a family. -/
structure ParentChecks (key : OracleCircuit) : Prop where
  rows : checkInventory key = true
  relative : BlockDigest.checkInventory key = true
  publication : Nested.Publication.checkInventory key = true

/-! ## The source rows of a constructor -/

/-- The declaration routes of the constructors, with the identifier column. -/
theorem ctor_routes (listed : route ∈ Slot.sources 26) (block : route.air ∈ [212, 213, 214, 242])
    (role : groupedRole route = 1) :
    (route.air, route.gateCol, route.occurrence) ∈
      [(212, 1, 166), (214, 0, 13), (214, 1, 13), (214, 2, 13), (242, 54, 74)] := by
  have inv : (Slot.sources 26).all (fun t => decide (t.air ∈ [212, 213, 214, 242] → groupedRole t = 1 →
      (t.air, t.gateCol, t.occurrence) ∈
        [(212, 1, 166), (214, 0, 13), (214, 1, 13), (214, 2, 13), (242, 54, 74)])) = true := by decide
  exact of_decide_eq_true (List.all_eq_true.mp inv route listed) block role

/-- A live row of an AIR of the inventory satisfies the listed rule. -/
theorem listed_active (batch : Batch key params pvs heights traces events)
    (checked : checkInventory key = true) {m : Member} (listed : m ∈ rows)
    (member : a ∈ key.circuit.airs) (airId : a.id = m.air) (accepted : row a params r = some out)
    (included : ∀ e ∈ out, e ∈ events) (live : cell r.cur m.selector = 1) : Active params events m r := by
  simp only [checkInventory, Bool.and_eq_true] at checked
  have content := List.all_eq_true.mp checked.2 m listed
  obtain ⟨index, at_⟩ := List.mem_iff_getElem?.mp member
  have layout := (Generated.decodeCheckedKernel_iff.mp batch.decoded).1
  have cover := (Generated.decodeCircuitChecked_iff.mp layout).2
  have same : index = m.air := (HeightLimit.covers_at cover at_).1.symm.trans airId
  subst same
  rw [at_] at content
  exact active_of_row batch content accepted included live

/-! ## The openings of a pair -/

/-- The address of an inductive type and the address of its constructor `j`
open to one member index and one payload. The roles are 0 and 1. -/
def PairAt (log : Log) (former ctor : Digest) (j : Nat) : Prop :=
  ∃ (member : F) (payload : Digest),
    Absorb log zero [[54, 0, member, 0, 0, 0, 0, 0], payload] former ∧
    Absorb log zero [[54, 1, member, ofNat j, 0, 0, 0, 0], payload] ctor

/-- A constructor belongs to one address of a type. -/
theorem PairAt.former_unique {former former' ctor : Digest} {j j' : Nat} (good : ¬Bad log)
    (functional : Functional log) (left : PairAt log former ctor j) (right : PairAt log former' ctor j') :
    former = former' := by
  obtain ⟨member, payload, type, own⟩ := left
  obtain ⟨member', payload', type', own'⟩ := right
  have eq := (blocks_of_absorb good own).symm.trans (blocks_of_absorb good own')
  simp only [List.cons.injEq, and_true, true_and] at eq
  obtain ⟨⟨rfl, _⟩, rfl⟩ := eq
  exact absorb_functional functional type type'

/-- The history invariant. Each constructor that the context records for an
inductive type has an address that forms a pair with the address of the type,
at the recorded position. -/
def PairedAddresses (ids : History.Assignment) (log : Log) (Γ : Core.Families.Context) : Prop :=
  ∀ {k i j : Nat}, Γ.2.ctorOf k i j → PairAt log (ids.address i) (ids.address k) j

end VLean.K.Family.Parent

namespace VLean.K.History.Batch
open Swirl J0 Expressions ExportCore
open Nested.Publication (header_checked privacy_checked publisher_active record_agree)
open Family.Parent
open private cases_of_listed from Proof.K.Slot.Kind.Address
open private not_fact from Proof.K.Slot.Kind.Point

variable {key : OracleCircuit} {params : Array F} {log : Log} {ids : Assignment}
  {Γ : Core.Families.Context} {first : F} (b : Batch key params log)

/-- A constructor with a nonzero rank has the record of its inductive type in the
same batch, at the same rank and with a paired address. -/
theorem ctor_parent (layout : Layout key) (setup : Setup params log) (checks : ParentChecks key)
    {i u ty v hv ax rank : F} {tail : List F}
    (read : ((7, i :: 5 :: u :: ty :: v :: hv :: ax :: rank :: tail), (1 : F)) ∈ b.events)
    (nonzero : rank ≠ 0) : ∃ p, Paired log b.w.traces b.events i p rank := by
  obtain ⟨_, replay⟩ := setup.replay
  have batch := b.evaluated
  have inv := layout.judgments.declarations
  have header := header_checked checks.publication
  have privacy := privacy_checked checks.publication
  -- The rank of the row is the rank of the record.
  have settle : ∀ {p q}, Paired log b.w.traces b.events i p q → ∃ p, Paired log b.w.traces b.events i p rank := by
    intro p q pair
    obtain ⟨_, _, _, _, _, _, own⟩ := pair.ctor
    have same := record_agree batch (by decide) read own
    simp only [List.cons.injEq] at same
    exact ⟨p, same.2.2.2.2.2.2.1 ▸ pair⟩
  obtain ⟨route, a, r, out, addr, _, origin⟩ := (Slot.owner_of_request batch inv.owner read).source
    batch inv.sources replay b.logged setup.good b.producers
  obtain ⟨_, src⟩ := origin.resolve_left fun zero => nonzero zero.1
  have code := b.code_of_slot layout setup read
  rcases cases_of_listed src.active.listed with fact | single | quot | block
  · exact (not_fact src.listed fact).elim
  · have tag := Slot.Kind.point_address_tag b.logged setup.good layout.addresses src.member src.active single
    have point : Slot.Kind.tag log (route.entry params r).address ∈ ([48, 49, 50, 51] : List F) := by
      rw [tag]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at single
      rcases single with eq | eq | eq | eq <;> rw [eq] <;> decide
    rw [addr, codeAt, ite_eq_left point, tag] at code
    simp only [List.mem_cons, List.not_mem_nil, or_false] at single
    rcases single with eq | eq | eq | eq <;> rw [eq] at code <;> exact absurd code (by decide)
  · obtain ⟨n, rfl⟩ := Point.Quotient.route_cases src.active.listed quot
    rw [addr, Point.Quotient.entry_address, ← Point.Quotient.member_address replay] at code
    unfold Point.Quotient.memberPin Point.Quotient.formerPin at code
    rw [codeAt, Slot.Kind.quotient_tag replay setup.good, ite_eq_right (by decide),
      Slot.Kind.quotient_kind replay setup.good] at code
    exact absurd code (by fin_cases n <;> decide)
  · have role : Slot.Kind.groupedRole route = 1 := by
      have kind := Slot.Kind.grouped_slot_kind batch layout.groupedSlots src.member src.active block
        (by rw [src.slot]; exact read)
      exact (add_left_cancel (a := (4 : F)) (kind.symm.trans (by decide : (5 : F) = 4 + 1)))
    have among := ctor_routes src.listed block role
    have slot := src.slot
    have live := src.live
    have airId := src.airId
    have active := fun {m} (listed : m ∈ rows) (air : a.id = m.air) (on : cell r.cur m.selector = 1) =>
      listed_active batch checks.rows listed src.member air src.accepted src.included on
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at among
    rcases among with ⟨air, gate, occ⟩ | ⟨air, gate, occ⟩ | ⟨air, gate, occ⟩ | ⟨air, gate, occ⟩ | ⟨air, gate, occ⟩ <;>
      rw [gate] at live <;> rw [occ] at slot <;> rw [air] at airId
    · obtain ⟨p, pair⟩ := staged_parent batch checks.rows header privacy replay b.logged setup.functional
        (active (m := stagedChild) (by simp [rows]) airId live)
      rw [slot] at pair
      exact settle pair
    · obtain ⟨p, pair⟩ := direct_parent batch checks.rows header privacy replay b.logged setup.functional
        (b := plainCtor) (by simp [directCtors]) (active (by simp [rows, directCtors]) airId live)
      rw [slot] at pair
      exact settle pair
    · obtain ⟨p, pair⟩ := direct_parent batch checks.rows header privacy replay b.logged setup.functional
        (b := recursiveCtor) (by simp [directCtors]) (active (by simp [rows, directCtors]) airId live)
      rw [slot] at pair
      exact settle pair
    · obtain ⟨p, pair⟩ := direct_parent batch checks.rows header privacy replay b.logged setup.functional
        (b := laterCtor) (by simp [directCtors]) (active (by simp [rows, directCtors]) airId live)
      rw [slot] at pair
      exact settle pair
    · have interface : checkInterface key = true := by
        have rows := checks.rows
        simp only [Family.Parent.checkInventory, Bool.and_eq_true] at rows
        exact rows.1.1.1
      obtain ⟨p, pair⟩ := nested_parent batch checks.relative layout.judgments replay setup.functional b.logged
        checks.publication interface (publisher_active batch checks.publication
          (by simp [Nested.Publication.publishers]) src.member airId src.accepted src.included live)
      rw [slot] at pair
      exact settle pair

/-- The code of the address of a recorded constructor. -/
theorem code_of_pair (good : ¬Bad log) {former ctor : Digest} {j : Nat} (pair : PairAt log former ctor j) :
    codeAt log ctor = 5 := by
  obtain ⟨_, _, _, own⟩ := pair
  have tag : Slot.Kind.tag log ctor = 54 := by rw [Slot.Kind.tag, blocks_of_absorb good own]; rfl
  rw [codeAt, tag, ite_eq_right (by decide), Slot.Kind.packageKind, tag, blocks_of_absorb good own]
  rfl

/-- A constructor-owner request of a batch names a pair at its ordinal, so the
constructors that a certificate records from these requests satisfy the invariant. -/
theorem pair_of_owner (ids : Assignment) (layout : Layout key)
    (owners : Slot.CtorPositions.checkInventory key = true) {kid parent j : F}
    (sent : ((86, [kid, parent, j]), (1 : F)) ∈ b.events) :
    PairAt log (ids.address ((b.localReader ids).slot parent)) (ids.address ((b.localReader ids).slot kid)) j.val := by
  obtain ⟨member, root, _, _, former, ctor⟩ := (b.ctor_owner layout owners sent).opened
  change PairAt log (ids.address (ids.slot _)) (ids.address (ids.slot _)) _
  rw [ids.address_slot, ids.address_slot]
  refine ⟨member, root, former, ?_⟩
  rw [show ofNat j.val = j from Fin.ext (Nat.mod_eq_of_lt j.isLt)]
  exact ctor

/-- Discharge the constructor condition of a certificate from the invariant. An
imported constructor has rank zero, and any other has the rank of its type. -/
theorem earlierConstructors (layout : Layout key) (setup : Setup params log) (checks : ParentChecks key)
    (injective : Function.Injective (b.localReader ids).slot) (paired : PairedAddresses ids log Γ) :
    b.EarlierConstructors ids Γ first := by
  intro i kind u ty v hv ax rank tail parent j read link visible
  have pair := paired link
  obtain rfl : kind = 5 := (b.code_at_index layout setup ids read).symm.trans (code_of_pair setup.good pair)
  by_cases zero : rank = 0
  · obtain ⟨_, _, _, _, _, _, _, _, last, _, _, bound⟩ := visible
    subst zero
    exact (Nat.zero_le _).trans_lt bound
  obtain ⟨p, own⟩ := b.ctor_parent layout setup checks read zero
  obtain ⟨_, _, _, _, _, _, former⟩ := own.former
  obtain ⟨member, ordinal, payload, type, ctor⟩ := own.opened
  have here : PairAt log (Address.read b.w.traces p) (Address.read b.w.traces i) ordinal.val := by
    refine ⟨member, payload, type, ?_⟩
    rw [show ofNat ordinal.val = ordinal from Fin.ext (Nat.mod_eq_of_lt ordinal.isLt)]
    exact ctor
  change PairAt log _ (ids.address (ids.slot _)) _ at pair
  rw [ids.address_slot] at pair
  have same := here.former_unique setup.good setup.functional pair
  have index : (b.localReader ids).slot p = parent := by
    obtain ⟨q, eq, _⟩ := visible
    change ids.slot (Address.read b.w.traces p) = parent
    rw [same, ← eq]
    change ids.slot (ids.address (ids.slot _)) = ids.slot _
    rw [ids.address_slot]
  exact b.rank_of_visible injective former (index.symm ▸ visible)

/-- The same result with the identity checks of the outer argument. -/
theorem earlierConstructors_of_ids (layout : Layout key) (setup : Setup params log) (checks : ParentChecks key)
    (identity : IdentityChecks key) (families : b.FamilyIds) (paired : PairedAddresses ids log Γ) :
    b.EarlierConstructors ids Γ first :=
  b.earlierConstructors layout setup checks (b.local_injective ids layout setup identity families) paired

end VLean.K.History.Batch

#print axioms VLean.K.Family.Parent.staged_parent
#print axioms VLean.K.Family.Parent.direct_parent
#print axioms VLean.K.Family.Parent.BlockDigest.block_unique
#print axioms VLean.K.Family.Parent.nested_parent
#print axioms VLean.K.History.Batch.ctor_parent
#print axioms VLean.K.History.Batch.pair_of_owner
#print axioms VLean.K.History.Batch.earlierConstructors
#print axioms VLean.K.History.Batch.earlierConstructors_of_ids
