import Proof.Families.MutualCarrierAgreements
import Proof.Families.MutualRecursorRecords

set_option autoImplicit false
namespace VLean.Core.Families
open CoreSoundness VLean.TermAdmission ConLeche.Model ConLeche.Sem

def MutualFamily.carrierEnv {roles ann Γ b L} (family : MutualFamily roles ann Γ b L)
    (n : Names) (E : ConLeche.Env) : ConLeche.Env :=
  let p := family.shape n
  let EF := ConLeche.consBlockInds p b.recursive (mutualDeclared b n) 0 E
  ⟨((mutualSlots p).map (mutualCtor p)).reverse ++ EF.consts,EF.tables⟩

/-- Outside the newly installed former and constructor entries, the
carrier stage preserves the earlier lookup exactly. -/
theorem MutualFamily.carrierLookupOff {roles ann Γ b L} (family : MutualFamily roles ann Γ b L)
    (n : Names) (E : ConLeche.Env) (k : ConLeche.Name)
    (apart : ∀ e ∈ b.formers ++ b.constructors, n.constant e.constant.index ≠ k) :
    (family.carrierEnv n E).find? k = E.find? k := by
  let p := family.shape n
  let EF := ConLeche.consBlockInds p b.recursive (mutualDeclared b n) 0 E
  have none : ((mutualSlots p).map (mutualCtor p)).reverse.find? (fun ci => ci.name == k) = none := by
    apply List.find?_eq_none.mpr
    intro ci mem eq
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp (List.mem_reverse.mp mem)
    have hc : x.1.val < b.members.length := (family.shape_k n) ▸ x.1.isLt
    have hj : x.2.val < b.members[x.1.val].ctors.length := family.shape_ctorCount n hc ▸ x.2.isLt
    have entry := b.constructorEntryAt ⟨x.1.val,hc⟩ ⟨x.2.val,hj⟩
    have entry : (⟨b.members[x.1.val].ctors[x.2.val].toConstant,.ctor x.1.val x.2.val,b.numUniverses⟩ : Entry) ∈
        b.formers ++ b.constructors := (List.mem_append.mp entry).resolve_right (by
          intro h
          obtain ⟨y,_,bad⟩ := List.mem_map.mp h
          have := congrArg Entry.position bad
          cases this)
    have name : (mutualCtor p x).name = n.constant b.members[x.1.val].ctors[x.2.val].index := by
      change (blkCtor p x.1 x.2).1.name = _
      rw [family.shape_ctor n hc hj]
      rfl
    exact apart _ entry (name.symm.trans (beq_iff_eq.mp eq))
  change (((mutualSlots p).map (mutualCtor p)).reverse ++ EF.consts).find? (fun ci => ci.name == k) = _
  rw [List.find?_append,none]
  change EF.find? k = E.find? k
  apply ConLeche.Semantics.consBlockInds_find?_of_ne
  intro cv mem eq
  obtain ⟨member,hm,rfl⟩ := List.mem_map.mp mem
  obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem hm
  have entry := b.formerEntryAt ⟨i,hi⟩
  have entry : (⟨b.members[i].former,.former i,b.numUniverses⟩ : Entry) ∈ b.formers ++ b.constructors :=
    (List.mem_append.mp entry).resolve_right (by
      intro h
      obtain ⟨y,_,bad⟩ := List.mem_map.mp h
      have := congrArg Entry.position bad
      cases this)
  exact apart _ entry eq

theorem MutualFamily.carrierKeeps {roles ann Γ b L} (family : MutualFamily roles ann Γ b L)
    (n : Names) (E : ConLeche.Env)
    (fresh : ∀ e ∈ b.entries, E.find? (n.constant e.constant.index) = none) :
    (∀ k ci, E.find? k = some ci → (family.carrierEnv n E).find? k = some ci) ∧
      ∀ k, (E.find? k).isSome = true → (family.carrierEnv n E).findTable? k = E.findTable? k := by
  have lookup (k) (hit : (E.find? k).isSome = true) : (family.carrierEnv n E).find? k = E.find? k := by
    apply family.carrierLookupOff n E k
    intro e mem eq
    have absent := fresh e (List.mem_append_left _ mem)
    rw [← eq,absent] at hit
    contradiction
  refine ⟨fun k ci hit => (lookup k (by rw [hit]; rfl)).trans hit,?_⟩
  intro k hit
  simp only [ConLeche.Env.findTable?,lookup k hit]
  rw [MutualFamily.carrierEnv]
  rw [consBlockInds_tables]

theorem MutualFamily.carrierRecursorVacant {roles ann Γ b L} (family : MutualFamily roles ann Γ b L)
    (n : Names) (injective : Function.Injective n.constant) (E : ConLeche.Env)
    (indexNames : (b.entries.map (·.constant.index)).Nodup)
    (fresh : ∀ e ∈ b.entries, E.find? (n.constant e.constant.index) = none)
    (i : Fin b.members.length) :
    (family.carrierEnv n E).find? (n.constant b.members[i].recursor.index) = none := by
  rw [family.carrierLookupOff n E _ ?_]
  · exact fresh _ (b.recursorEntryAt i)
  intro e mem eq
  have same := nodupMapInj indexNames (List.mem_append_left _ mem) (b.recursorEntryAt i) (injective eq)
  rcases List.mem_append.mp mem with hf | hc
  · obtain ⟨x,_,rfl⟩ := List.mem_map.mp hf
    have := congrArg Entry.position same
    cases this
  · obtain ⟨x,_,hx⟩ := List.mem_flatMap.mp hc
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp hx
    have := congrArg Entry.position same
    cases this

theorem MutualFamily.carrierLiterals {roles ann Γ b L} (family : MutualFamily roles ann Γ b L)
    (n : Names) (E : ConLeche.Env)
    (ordinary : ∀ e ∈ b.entries, ConLeche.litGuardNames.contains (n.constant e.constant.index) = false)
    {V : Type _} [ConLeche.SetTheory V] {M N : ConLeche.Name → List Nat → V}
    (base : OffBase E M) (off : OffBase (family.carrierEnv n E) N) (agree : AgreeOn E M N) :
    ∀ k ∈ ConLeche.litGuardNames, M k = N k := by
  intro k guard
  have lookup : (family.carrierEnv n E).find? k = E.find? k := by
    apply family.carrierLookupOff n E k
    intro e mem same
    have yes := List.contains_iff_mem.mpr guard
    rw [← same,ordinary e (List.mem_append_left _ mem)] at yes
    contradiction
  cases hit : E.find? k with
  | none => exact (base k hit).trans (off k (lookup.trans hit)).symm
  | some ci => exact agree k (by rw [hit]; rfl)

end VLean.Core.Families
