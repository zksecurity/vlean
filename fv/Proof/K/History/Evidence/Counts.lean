import Proof.K.History.Evidence
import Proof.K.History.RankReads
import Proof.K.Family.DataRank.Request
import Proof.K.Family.RecData.Request

/-! A grouped slot whose type is already available has the universe count
of its declaration. The two counts may have been read in different batches. -/
set_option autoImplicit false
namespace VLean.K.History
open Swirl J0 Expressions Core Core.Admission TermAdmission
open Core.Families (Context)
open FamilySoundness.NestedPublicContextFold

variable {key : OracleCircuit} {params : Array F} {log : Log} {ids : Assignment}
  {ds : List Declaration} {Γ : Context} {c n m : Nat}

theorem CountAt.unique (good : ¬Bad log) (a : CountAt ids log c n) (b : CountAt ids log c m) :
    n = m := by
  obtain ⟨u, h, rfl⟩ := a
  obtain ⟨v, h', rfl⟩ := b
  exact congrArg Fin.val (h.eq good h')

theorem CountAt.tag (good : ¬Bad log) (a : CountAt ids log c n) :
    Slot.Kind.tag log (ids.address c) = 54 := by
  obtain ⟨_, ⟨_, _, ⟨_, _, _, _, _, _, _, opened, _⟩, _⟩, _⟩ := a
  rw [Slot.Kind.tag, blocks_of_absorb good opened]
  rfl

open FamilySoundness.NestedSourceEnv (Origin)

inductive GroupedAt (ds : List Declaration) (c : Nat) : Prop
  | entry {B e} (origin : Origin ds B) (hit : e ∈ B.entries) (idx : e.constant.index = c)
  | aux {p a} (mem : Declaration.nested p ∈ ds) (hit : a ∈ p.auxiliary) (idx : a.constant.index = c)

theorem Admitted.groupedAt (ok : Admitted ids log ds Γ)
    (good : ¬Bad log) (tagged : Slot.Kind.tag log (ids.address c) = 54) (typed : HasType Γ c) :
    GroupedAt ds c := by
  obtain ⟨name, entry⟩ := (typeInHistory ok.reaches c).mp typed
  obtain ⟨d, mem, item⟩ := List.mem_flatMap.mp entry
  have bound := ok.recorded.bound mem
  cases d with
  | point p =>
    obtain ⟨addr, binding⟩ := bound
    simp only [Declaration.constants, List.mem_singleton, Prod.mk.injEq] at item
    have eq : c = ids.slot addr := item.1.trans binding.index
    have tag := tagged
    obtain ⟨_, _, _, _, opened, _⟩ := binding.fields
    rw [eq, ids.address_slot, Slot.Kind.tag, blocks_of_absorb good opened] at tag
    change Point.tag p.value = 54 at tag
    cases hp : p.value <;> rw [hp, Point.tag] at tag <;> exact absurd tag (by decide)
  | quotient d =>
    obtain ⟨addr, index, _, _, opened⟩ := bound
    simp only [Declaration.constants, List.mem_singleton, Prod.mk.injEq] at item
    have eq : c = ids.slot addr := item.1.trans index
    have tag := tagged
    rw [eq, ids.address_slot, Slot.Kind.tag, blocks_of_absorb good opened] at tag
    exact absurd tag (by decide : (56 : F) ≠ 54)
  | family B =>
    obtain ⟨e, hit, eq⟩ := List.mem_map.mp item
    have idx : e.constant.index = c := congrArg Prod.fst eq
    exact .entry (.inl mem) hit idx
  | nested p =>
    simp only [Declaration.constants, Core.Families.Nested.PublicBlock.constants, List.map_append,
      List.mem_append, List.map_map] at item
    rcases item with former | aux
    · obtain ⟨e, hit, eq⟩ := List.mem_map.mp former
      have idx : e.constant.index = c := congrArg Prod.fst eq
      exact .entry (.inr ⟨p, mem, rfl⟩) hit idx
    · obtain ⟨a, hit, eq⟩ := List.mem_map.mp aux
      have idx : a.constant.index = c := congrArg Prod.fst eq
      exact .aux mem hit idx

theorem Evidence.declared (h : Evidence ids log ds) (good : ¬Bad log)
    (ok : Admitted ids log ds Γ) (read : CountAt ids log c n) (typed : HasType Γ c) :
    ∃ ty, GroupedExport.Declared ds c n ty := by
  cases ok.groupedAt good (read.tag good) typed with
  | @entry B e orig hit idx =>
    have eq := ((h.origin orig).counts e hit).unique good (idx.symm ▸ read)
    rcases orig with mem | ⟨p, mem, rfl⟩
    · exact ⟨_, .family B e mem hit idx eq rfl⟩
    · exact ⟨_, .nested p e mem hit idx eq rfl⟩
  | @aux p a mem hit idx =>
    exact ⟨_, .auxiliary p a mem hit idx ((h.nested mem).auxiliary a hit |>.unique good
      (idx.symm ▸ read)) rfl⟩

namespace Batch
variable (b : Batch key params log) (ids : Assignment)
  {i kind u : F} {tail fields : List F}

theorem member_kind (recursors : Family.RecData.checkInventory key = true)
    (formers : Family.DataRank.checkInventory key = true)
    (read : ((7, i :: kind :: u :: tail), (1 : F)) ∈ b.events)
    (data : ((81, i :: fields), (1 : F)) ∈ b.events ∨ ((84, i :: fields), (1 : F)) ∈ b.events) :
    kind ∈ ([4, 5, 6] : List F) := by
  obtain ⟨_, balance, ext⟩ := b.evaluated.balance
  have same : ∀ {k rest}, ((7, i :: k :: rest), (1 : F)) ∈ b.events → kind = k := by
    intro k rest other
    exact (List.cons.inj (Stores.lookup_agree b.evaluated.decoded b.evaluated.stores
      b.evaluated.evaluation balance ext (by decide) read other)).1
  rcases data with recursor | former
  · obtain ⟨_, slot⟩ := Family.RecData.slot_of_message b.evaluated recursors recursor
    rw [same slot]
    decide
  · obtain ⟨_, _, _, _, _, _, _, _, slot⟩ :=
      Family.DataRank.slot_of_message b.evaluated formers (.inl rfl) former
    rw [same slot]
    decide

theorem member_count (layout : Layout key) (setup : Setup params log)
    (interfaces : Slot.FamilyIds.Checks key) (arities : Slot.checkImportArities key = true)
    (ok : Admitted ids log ds Γ) (evidence : Evidence ids log ds)
    (read : ((7, i :: kind :: u :: tail), (1 : F)) ∈ b.events)
    (grouped : kind ∈ ([4, 5, 6] : List F)) (typed : HasType Γ ((b.localReader ids).slot i)) :
    Γ.2.universeCount ((b.localReader ids).slot i) = u.val := by
  apply b.member_universes ids ok
  left
  apply evidence.declared setup.good ok _ typed
  refine ⟨u, ?_, rfl⟩
  change Slot.FamilyIds.Arity log (ids.address (ids.slot (Address.read b.w.traces i))) u
  rw [ids.address_slot]
  exact Slot.FamilyIds.arity_of_slot b layout setup interfaces arities read grouped

theorem observed_of_evidence (layout : Layout key) (setup : Setup params log)
    (interfaces : Slot.FamilyIds.Checks key) (arities : Slot.checkImportArities key = true)
    (recursors : Family.RecData.checkInventory key = true)
    (formers : Family.DataRank.checkInventory key = true)
    (ok : Admitted ids log ds Γ) (evidence : Evidence ids log ds)
    (metadata : b.Metadata ids Γ (temporary Γ ids params log (b.counts ids))) :
    b.Observed ids Γ :=
  ⟨metadata, fun read data => b.member_count ids layout setup interfaces arities ok evidence read
    (b.member_kind recursors formers read data)⟩

end Batch
end VLean.K.History
