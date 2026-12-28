import Proof.K.GroupedExport.Direct
import Proof.K.GroupedExport.Family
import Proof.K.GroupedExport.Heads

/-! The exports of block members: inductive types, constructors and
recursors of the grouped AIRs 212, 213, 214 and 242. This is the
analogue of `Point.entryMeaning_of_admits` for their sixteen providers.

The exported INFO digest opens to an interface whose header holds the
universe arity and whose second block is the digest of the type. Both
are fields of the Slot record that the provider row reads, and the
address of that record is the exported address. Eleven providers finish
the interface on their own row. Five recursors continue it with their
rules along a bus. For the two recursors of a nested block the bus does
not name the recursor, and the row that computed the head of the
interface is the provider's own only because one row computes it for
each member (`Settled`). This holds when the hash log has one output
for each input, as the log of a permutation has. -/

set_option autoImplicit false
namespace VLean.K.GroupedExport
open Swirl J0 Expressions ExportCore

/-- The columns of the universe arity and of the type index in the Slot
record of each grouped provider row. -/
def columns (air register : Nat) : Option (Nat × Nat) :=
  match plan air register with
  | some p => some (p.arity, p.typeIndex)
  | none => (Direct.ending air register).map fun e => (e.arity, e.typeIndex)

/-- The interface registers, the three rule chains, the table of member
names and the naming registers of the nested recursor heads. -/
def checkInventory (key : OracleCircuit) : Bool :=
  checkInterfaces key && Direct.checkInventory key && Family.checkInventory key &&
    Nested.checkInventory key && Names.checkInventory key && Heads.checkInventory key

/-- All sixteen grouped providers have their columns, and no other
provider has any. -/
private theorem covered : routes.all (fun route =>
    (columns route.air route.register).isSome == BlockExport.blockMemberAir route.air) = true := by
  decide

/-- The column of the universe arity in a grouped provider row. -/
def arityCol (route : Route) : Nat := ((columns route.air route.register).getD (0, 0)).1

/-- The column of the type's expression index in a grouped provider row. -/
def typeCol (route : Route) : Nat := ((columns route.air route.register).getD (0, 0)).2

/- The sixteen grouped providers by AIR and INFO register, with the two
columns of each. -/
example : (routes.filter fun route => BlockExport.blockMemberAir route.air).map
    (fun route => (route.air, route.register, arityCol route, typeCol route)) =
    [(212, 141, 31, 32), (212, 159, 235, 236), (212, 320, 168, 169),
      (213, 60, 10, 11), (213, 74, 37, 38), (213, 142, 10, 11), (213, 156, 50, 51),
      (213, 225, 10, 11), (213, 239, 50, 51),
      (214, 55, 73, 74), (214, 128, 73, 74), (214, 202, 74, 75),
      (242, 1905, 186, 187), (242, 1930, 157, 77), (242, 2039, 178, 179),
      (242, 2148, 173, 77)] := by
  decide

/-- The expected INFO tag is read from the interface head.
The two direct recursors use a separate head row. -/
def interfaceTag (route : Route) : F :=
  match plan route.air route.register with
  | some p => p.tag
  | none => 70

/-- A planned provider closes its interface on the row, or its plan is
the head of a chain with the same columns. -/
private theorem classes : routes.all (fun route =>
    match plan route.air route.register with
    | none => true
    | some p => p.closes route ||
        (Family.ending route.air route.register).any
          (fun e => e.arity == p.arity && e.typeIndex == p.typeIndex && p.tag == 70) ||
        (Nested.ending route.air route.register).any
          (fun e => e.arity == p.arity && e.typeIndex == p.typeIndex && p.tag == 70)) = true := by
  decide

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event} {log : Log}
  {a : Air} {r : Frame} {out : List Event} {route : Route} {bus : Nat} {occurrence : F}
  {core : Digest} {arity typeIndex : Nat}

/-- Every provider of the grouped AIRs has its two columns. -/
theorem columns_of_grouped (listed : route ∈ routes)
    (grouped : route.air ∈ [212, 213, 214, 242]) :
    columns route.air route.register = some (arityCol route, typeCol route) := by
  have present := List.all_eq_true.mp covered route listed
  rw [show BlockExport.blockMemberAir route.air = true from List.contains_iff_mem.mpr grouped,
    beq_iff_eq] at present
  obtain ⟨cols, eq⟩ := Option.isSome_iff_exists.mp present
  rw [arityCol, typeCol, eq]
  rfl

/-- A recursor of a nested block has one head row for its member. The
condition is empty for the other fourteen providers. -/
def Settled (key : OracleCircuit) (log : Log) (events : List Event) (params : Array F)
    (route : Route) (r : Frame) : Prop :=
  ∀ e, Nested.ending route.air route.register = some e →
    Nested.OneHead key log events params route e r

theorem settled_of_not_nested (other : Nested.ending route.air route.register = none) :
    Settled key log events params route r := by
  intro e ended
  rw [other] at ended
  contradiction

/- The condition concerns the two recursor providers of AIR 242 only. -/
example : (routes.filter fun route => (Nested.ending route.air route.register).isSome).map
    (fun route => (route.air, route.register)) = [(242, 1905), (242, 2039)] := by decide

/-- The name table and the head rows give the condition for a log with
one output for each input. -/
theorem settled_of_functional (batch : Batch key params pvs heights traces events)
    (inv : checkInventory key = true) (arrays : Arrays.checkInventory key = true)
    (gets : Arrays.checkGet key = true) (airMem : a ∈ key.circuit.airs)
    (provider : ProviderRow route a params r out events bus occurrence core)
    (compress : UnitCompressLogged log events) (functional : Functional log) :
    Settled key log events params route r := by
  simp only [checkInventory, Bool.and_eq_true] at inv
  intro e ended
  exact Heads.oneHead batch arrays gets inv.2 inv.1.2 airMem provider ended compress functional

/-- The INFO digest of a grouped export opens to a block member's
interface, given one head row for the member of a nested recursor. -/
theorem tagged_of_settled (batch : Batch key params pvs heights traces events)
    (inv : checkInventory key = true) (arrays : Arrays.checkInventory key = true)
    (airMem : a ∈ key.circuit.airs)
    (provider : ProviderRow route a params r out events bus occurrence core)
    (cols : columns route.air route.register = some (arity, typeIndex))
    (compress : UnitCompressLogged log events)
    (settled : Settled key log events params route r) :
    Tagged (interfaceTag route) log events (route.entry params r).info (cell r.cur arity) (cell r.cur typeIndex) := by
  simp only [checkInventory, Bool.and_eq_true] at inv
  obtain ⟨⟨⟨⟨⟨interfaces, direct⟩, family⟩, nested⟩, _⟩, _⟩ := inv
  unfold interfaceTag
  unfold columns at cols
  split at cols
  · rename_i p planned
    cases cols
    have kind := List.all_eq_true.mp classes route provider.listed
    simp only [planned, Bool.or_eq_true, Option.any_eq_true, Bool.and_eq_true,
      beq_iff_eq] at kind
    rcases kind with (closed | ⟨e, ended, ⟨sameArity, sameType⟩, tag⟩) |
        ⟨e, ended, ⟨sameArity, sameType⟩, tag⟩
    · exact member_of_closed interfaces airMem provider planned closed compress
    · rw [← sameArity, ← sameType, tag]
      exact Family.member batch family airMem provider ended compress
    · rw [← sameArity, ← sameType, tag]
      exact Nested.member batch nested airMem provider ended compress (settled e ended)
  · obtain ⟨e, ended, eq⟩ := Option.map_eq_some_iff.mp cols
    cases eq
    exact Direct.member batch direct arrays airMem provider ended compress

theorem member_of_settled (batch : Batch key params pvs heights traces events)
    (inv : checkInventory key = true) (arrays : Arrays.checkInventory key = true)
    (airMem : a ∈ key.circuit.airs)
    (provider : ProviderRow route a params r out events bus occurrence core)
    (cols : columns route.air route.register = some (arity, typeIndex))
    (compress : UnitCompressLogged log events)
    (settled : Settled key log events params route r) :
    Member log events (route.entry params r).info (cell r.cur arity) (cell r.cur typeIndex) :=
  ⟨_, tagged_of_settled batch inv arrays airMem provider cols compress settled⟩

/-- The INFO digest of every grouped export opens to a block member's
interface. Its arity and type index are in the provider row's columns. -/
theorem member_of_grouped (batch : Batch key params pvs heights traces events)
    (inv : checkInventory key = true) (arrays : Arrays.checkInventory key = true)
    (gets : Arrays.checkGet key = true) (airMem : a ∈ key.circuit.airs)
    (provider : ProviderRow route a params r out events bus occurrence core)
    (cols : columns route.air route.register = some (arity, typeIndex))
    (compress : UnitCompressLogged log events) (functional : Functional log) :
    Member log events (route.entry params r).info (cell r.cur arity) (cell r.cur typeIndex) :=
  member_of_settled batch inv arrays airMem provider cols compress
    (settled_of_functional batch inv arrays gets airMem provider compress functional)

/-- The provider row requests the member's Slot record at the route's
index column. The record holds the arity and the type index of the
interface, and the exported address. -/
theorem slot_of_grouped (inv : checkInventory key = true) (airMem : a ∈ key.circuit.airs)
    (provider : ProviderRow route a params r out events bus occurrence core)
    (cols : columns route.air route.register = some (arity, typeIndex)) :
    ∃ (kind : F) (rest : List F),
      ((7, cell r.cur route.occurrence :: kind :: cell r.cur arity :: cell r.cur typeIndex ::
        rest), (1 : F)) ∈ events ∧
      rest.drop 12 = (route.entry params r).address := by
  simp only [checkInventory, Bool.and_eq_true] at inv
  obtain ⟨⟨⟨⟨⟨interfaces, direct⟩, family⟩, nested⟩, _⟩, _⟩ := inv
  unfold columns at cols
  split at cols
  · rename_i p planned
    cases cols
    exact slot_of_provider interfaces airMem provider planned
  · obtain ⟨e, ended, eq⟩ := Option.map_eq_some_iff.mp cols
    cases eq
    exact Direct.slot_of_provider direct airMem provider ended

/-- The address stored at the provider row's Slot index is the exported address. -/
theorem address_of_grouped (batch : Batch key params pvs heights traces events)
    (inv : checkInventory key = true) (airMem : a ∈ key.circuit.airs)
    (provider : ProviderRow route a params r out events bus occurrence core)
    (cols : columns route.air route.register = some (arity, typeIndex)) :
    Address.read traces (cell r.cur route.occurrence) = (route.entry params r).address := by
  obtain ⟨kind, rest, sent, address⟩ := slot_of_grouped inv airMem provider cols
  rw [Address.read_slot batch sent, ← address]
  rfl

/-- Every read of the provider row's Slot index in this batch returns the
arity and the type index of the interface, and the exported address. -/
theorem record_of_grouped (batch : Batch key params pvs heights traces events)
    (inv : checkInventory key = true) (airMem : a ∈ key.circuit.airs)
    (provider : ProviderRow route a params r out events bus occurrence core)
    (cols : columns route.air route.register = some (arity, typeIndex))
    {kind slotArity slotType : F} {rest : List F}
    (read : ((7, cell r.cur route.occurrence :: kind :: slotArity :: slotType :: rest),
      (1 : F)) ∈ events) :
    slotArity = cell r.cur arity ∧ slotType = cell r.cur typeIndex ∧
      rest.drop 12 = (route.entry params r).address := by
  obtain ⟨kind', rest', sent, address⟩ := slot_of_grouped inv airMem provider cols
  obtain ⟨_, balance, onlyBus⟩ := batch.balance
  have same := Stores.lookup_agree batch.decoded batch.stores batch.evaluation balance onlyBus
    (by decide) read sent
  simp only [List.cons.injEq] at same
  obtain ⟨-, rfl, rfl, rfl⟩ := same
  exact ⟨rfl, rfl, address⟩

variable {d : Decoders} {refs : References} {Γ : Core.Families.Context}

/-- The meaning of a grouped export from the type of its Slot record. -/
theorem entryMeaning_of_grouped (batch : Batch key params pvs heights traces events)
    (inv : checkInventory key = true) (arrays : Arrays.checkInventory key = true)
    (gets : Arrays.checkGet key = true) (airMem : a ∈ key.circuit.airs)
    (provider : ProviderRow route a params r out events bus occurrence core)
    (grouped : route.air ∈ [212, 213, 214, 242])
    (compress : UnitCompressLogged log events) (good : ¬Bad log) (functional : Functional log)
    (external : OpenExpr.ExternalReads d refs log traces events)
    (ty : Γ.1.constType (refs.slot (route.entry params r).address)
      (cell r.cur (arityCol route)).val (readExpr d traces (cell r.cur (typeCol route))) 0) :
    Judgment.EntryMeaning Γ refs log (route.entry params r) :=
  (member_of_grouped batch inv arrays gets airMem provider
    (columns_of_grouped provider.listed grouped) compress functional).entryMeaning
    good external ty

open Core.Admission

/-- The grouped analogue of `Point.entryMeaning_of_admits`. The premise
is the membership in the admitted history of the member that the
provider row's Slot record describes: the slot of the exported address
with the record's universe arity and type. -/
theorem entryMeaning_of_admits {prior : List Declaration}
    (batch : Batch key params pvs heights traces events)
    (inv : checkInventory key = true) (arrays : Arrays.checkInventory key = true)
    (gets : Arrays.checkGet key = true) (airMem : a ∈ key.circuit.airs)
    (provider : ProviderRow route a params r out events bus occurrence core)
    (grouped : route.air ∈ [212, 213, 214, 242])
    (compress : UnitCompressLogged log events) (good : ¬Bad log) (functional : Functional log)
    (external : OpenExpr.ExternalReads d refs log traces events)
    (history : Admits prior Γ)
    (declared : Declared prior (refs.slot (route.entry params r).address)
      (cell r.cur (arityCol route)).val (readExpr d traces (cell r.cur (typeCol route)))) :
    Judgment.EntryMeaning Γ refs log (route.entry params r) :=
  (member_of_grouped batch inv arrays gets airMem provider
    (columns_of_grouped provider.listed grouped) compress functional).entryMeaning_of_admits
    good external history declared

end VLean.K.GroupedExport
