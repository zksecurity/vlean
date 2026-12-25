import Proof.K.History.Evidence.Counts
import Proof.K.History.Evidence.Fields
import Proof.K.Family.RecData.Installed

/-! Recover the earlier declaration from a typed slot of kind 4, 5 or 6.
Both the address tag and the role are needed. -/
set_option autoImplicit false
namespace VLean.K.History
open Swirl J0 Expressions Core Core.Admission TermAdmission
open Core.Families (Context Member Constructor)
open FamilySoundness.NestedSourceEnv (Origin entry_cases)
open Family.RecData (Records RecordsK)
open private RoleRead Batch.role_read from Proof.K.History.PackageKinds

variable {key : OracleCircuit} {params : Array F} {log : Log} {ids : Assignment}
  {ds : List Declaration} {Γ : Context} {c : Nat} {kind : F}

def FormerAt (ds : List Declaration) (c : Nat) : Prop :=
  ∃ B, Origin ds B ∧ ∃ m ∈ B.members, m.former.index = c

def ConstructorAt (ds : List Declaration) (c : Nat) : Prop :=
  ∃ B, Origin ds B ∧ ∃ m ∈ B.members, ∃ (j : Nat) (k : Constructor), m.ctors[j]? = some k ∧ k.index = c

def RecursorAt (ds : List Declaration) (c : Nat) : Prop :=
  (∃ B, Declaration.family B ∈ ds ∧ ∃ m ∈ B.members, m.recursor.index = c) ∨
    ∃ p, Declaration.nested p ∈ ds ∧ ∃ r ∈ p.recursors, r.constant.index = c

structure Column (ds : List Declaration) (c : Nat) (kind : F) : Prop where
  former : kind = 4 → FormerAt ds c
  ctor : kind = 5 → ConstructorAt ds c
  recursor : kind = 6 → RecursorAt ds c

theorem Admitted.column (ok : Admitted ids log ds Γ)
    (read : RoleRead log ids c kind) (found : GroupedAt ds c) : Column ds c kind := by
  cases found with
  | @entry B e orig hit idx =>
    have bound := ok.bound_origin orig e hit
    rw [idx] at bound
    have eq := read bound (by decide)
    rcases entry_cases hit with ⟨i, m, at_, rfl⟩ | ⟨i, j, m, k, at_, pos, rfl⟩ | ⟨i, m, at_, rfl⟩
    · have h : kind = 4 := eq
      clear eq
      subst kind
      exact ⟨fun _ => ⟨B, orig, m, List.mem_of_getElem? at_, idx⟩,
        fun bad => absurd bad (by decide), fun bad => absurd bad (by decide)⟩
    · have h : kind = 5 := eq
      clear eq
      subst kind
      exact ⟨fun bad => absurd bad (by decide),
        fun _ => ⟨B, orig, m, List.mem_of_getElem? at_, j, k, pos, idx⟩,
        fun bad => absurd bad (by decide)⟩
    · have h : kind = 6 := eq
      clear eq
      subst kind
      refine ⟨fun bad => absurd bad (by decide), fun bad => absurd bad (by decide), fun _ => ?_⟩
      rcases orig with mem | ⟨p, mem, rfl⟩
      · exact .inl ⟨B, mem, m, List.mem_of_getElem? at_, idx⟩
      · exact .inr ⟨p, mem, _, List.mem_append_left _
          (List.mem_map.mpr ⟨m, List.mem_of_getElem? at_, rfl⟩), idx⟩
  | @aux p a mem hit idx =>
    have bound := (ok.recorded.bound mem).2 a hit
    rw [idx] at bound
    have eq : kind = 6 := read bound (by decide)
    subst kind
    exact ⟨fun bad => absurd bad (by decide), fun bad => absurd bad (by decide),
      fun _ => .inr ⟨p, mem, a, List.mem_append_right _ hit, idx⟩⟩

theorem Batch.column (b : Batch key params log) (layout : Layout key) (setup : Setup params log)
    (interfaces : Slot.FamilyIds.Checks key) (arities : Slot.checkImportArities key = true)
    (ok : Admitted ids log ds Γ) {i u : F} {tail : List F}
    (read : ((7, i :: kind :: u :: tail), (1 : F)) ∈ b.events)
    (grouped : kind ∈ ([4, 5, 6] : List F)) (typed : HasType Γ ((b.localReader ids).slot i)) :
    Column ds ((b.localReader ids).slot i) kind := by
  have count : CountAt ids log ((b.localReader ids).slot i) u.val := by
    refine ⟨u, ?_, rfl⟩
    change Slot.FamilyIds.Arity log (ids.address (ids.slot (Address.read b.w.traces i))) u
    rw [ids.address_slot]
    exact Slot.FamilyIds.arity_of_slot b layout setup interfaces arities read grouped
  exact ok.column (Batch.role_read b layout setup ids read)
    (ok.groupedAt setup.good (count.tag setup.good) typed)

theorem Fields.memberFields (fields : Fields ids log ds) {B} (orig : Origin ds B) :
    MemberFields ids log B := by
  rcases orig with mem | ⟨p, mem, rfl⟩
  · exact (fields.ordinary mem).toMemberFields
  · exact (fields.nested mem).toMemberFields

theorem RecursorAt.header (h : RecursorAt ds c) (fields : Fields ids log ds) :
    ∃ p pre ni k, RecAt ids log c p pre ni k ∧
      (∃ d ∈ ds, Records c pre ni d) ∧ (k = true → ∃ d ∈ ds, RecordsK c p d) := by
  rcases h with ⟨B, mem, m, hit, rfl⟩ | ⟨p, mem, r, hit, rfl⟩
  · exact ⟨_, _, _, _, (fields.ordinary mem).recursor m hit,
      ⟨_, mem, m, hit, rfl, rfl, rfl⟩, fun hk => ⟨_, mem, m, hit, rfl, hk, rfl⟩⟩
  · exact ⟨_, _, _, _, (fields.nested mem).recursor r hit,
      ⟨_, mem, r, hit, rfl, rfl, rfl⟩, fun hk => nomatch hk⟩

end VLean.K.History
