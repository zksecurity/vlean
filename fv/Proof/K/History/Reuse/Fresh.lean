import Proof.K.History.Reuse.Declared
import Proof.K.History.Reuse.Overlap
import Proof.K.History.Evidence.Counts
import Proof.K.Family.MemberType

/-! A family at a cut is either wholly fresh or supplies types already present.
For the second case the two installations need not use the same local slots,
nor even the same form of the admission rule. -/
set_option autoImplicit false
namespace VLean.K.History.Reuse
open Swirl J0 Core.Admission Core.Families TermAdmission
open Core.Families.Nested (PublicBlock)
variable {key : OracleCircuit} {params : Array F} {log : Log} {ids : Assignment}
  {ds : List Declaration} {b b' : Batch key params log} {p p' : PublicBlock}
  {d d' : Declaration} {Γ : Context} {i u v : Nat} {t t' : VLean.Expr}

structure Checks (key : OracleCircuit) : Prop where
  common : Family.Common.Checks key
  interfaces : Slot.FamilyIds.Checks key
  arities : Slot.checkImportArities key = true
  types : Family.MemberType.checkInventory key = true

theorem Stored.unique (layout : Layout key) (setup : Setup params log) (checks : Checks key)
    (left : Stored b ids i u t) (right : Stored b' ids i v t') : u = v ∧ t = t' := by
  obtain ⟨_, _, _, _, _, _, _, _, _, kind, local₁, sent, index, rfl, rfl⟩ := left
  obtain ⟨_, _, _, _, _, _, _, _, _, kind', local₂, sent', index', rfl, rfl⟩ := right
  obtain ⟨eq, ty⟩ := b.member_type b' layout setup checks.common checks.interfaces checks.arities
    checks.types ids sent sent' kind kind' local₁ local₂ (ids.distinct (index.trans index'.symm))
  exact ⟨congrArg Fin.val eq, ty⟩

theorem Stored.count (layout : Layout key) (setup : Setup params log) (checks : Checks key)
    (h : Stored b ids i u t) : CountAt ids log i u := by
  obtain ⟨id, _, arity, _, _, _, _, _, _, kind, _, sent, rfl, rfl, _⟩ := h
  change CountAt ids log (ids.slot (Address.read b.w.traces id)) arity.val
  unfold CountAt
  rw [ids.address_slot]
  exact ⟨arity, Slot.FamilyIds.arity_of_slot b layout setup checks.interfaces checks.arities
    sent kind, rfl⟩

theorem Placements.at_index (prior : Placements key params log ids ds) (at_ : GroupedAt ds i) :
    ∃ (q : PublicBlock) (e : Declaration) (before : Batch key params log),
      Presents q e ∧ e ∈ ds ∧ Placed before ids q ∧ ∃ c ∈ q.constants, c.index = i := by
  cases at_ with
  | @entry B e orig hit idx =>
    rcases orig with mem | ⟨q, mem, rfl⟩
    · obtain ⟨old, shape⟩ := prior _ mem
      exact ⟨⟨B, []⟩, _, old, .ordinary rfl, mem, shape, _,
        List.mem_append_left _ (List.mem_map.mpr ⟨e, hit, rfl⟩), idx⟩
    · obtain ⟨old, shape⟩ := prior _ mem
      exact ⟨q, _, old, .nested, mem, shape, _,
        List.mem_append_left _ (List.mem_map.mpr ⟨e, hit, rfl⟩), idx⟩
  | @aux q a mem hit idx =>
    obtain ⟨old, shape⟩ := prior _ mem
    exact ⟨q, _, old, .nested, mem, shape, _,
      List.mem_append_right _ (List.mem_map.mpr ⟨a, hit, rfl⟩), idx⟩

theorem Placed.covered (layout : Layout key) (setup : Setup params log) (checks : Checks key)
    (left : Placed b ids p) (right : Placed b' ids p') (here : Presents p d)
    (there : Presents p' d') (mem : d' ∈ ds)
    (shared : ∃ c ∈ p.constants, ∃ y ∈ p'.constants, c.index = y.index) : Covered ds d := by
  intro i u t h
  obtain ⟨c, hc, rfl, source⟩ := left.slots.from_declaration here h
  obtain ⟨y, hy, eq⟩ := left.shape.overlap_of_addressed right.shape setup.good setup.functional
    left.slots.addressed right.slots.addressed shared c hc
  obtain ⟨v, decl, record⟩ := right.slots.declares there mem hy
  rw [eq] at source ⊢
  obtain ⟨rfl, e⟩ := Stored.unique layout setup checks source record
  rw [e]
  exact decl

theorem Placed.fresh_or_covered (layout : Layout key) (setup : Setup params log)
    (checks : Checks key) (ok : Admitted ids log ds Γ) (prior : Placements key params log ids ds)
    (h : Placed b ids p) (here : Presents p d) :
    Covered ds d ∨ ∀ c ∈ p.constants, Fresh Γ c.index := by
  by_cases fresh : ∀ c ∈ p.constants, Fresh Γ c.index
  · exact .inr fresh
  left
  unfold Fresh at fresh
  push Not at fresh
  obtain ⟨c, hc, u, t, q, ht⟩ := fresh
  obtain ⟨_, _, record⟩ := h.slots.declares here (List.mem_singleton_self _) hc
  have tag := (record.count layout setup checks).tag setup.good
  obtain ⟨_, _, _, there, mem, placed, y, hy, eq⟩ :=
    prior.at_index (ok.groupedAt setup.good tag ⟨u, t, q, ht⟩)
  intro i arity type decl
  exact covered layout setup checks h placed here there mem ⟨c, hc, y, hy, eq.symm⟩ decl

end VLean.K.History.Reuse
