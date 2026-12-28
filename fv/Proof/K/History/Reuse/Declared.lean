import Proof.K.History.Reuse.Shapes
import Proof.K.GroupedExport.Meaning

/-! A reused family need only supply the exported type at the same slot.
The later batch may give different local numbers to any of its entries. -/
set_option autoImplicit false
namespace VLean.K.History.Reuse
open Swirl J0 Core.Admission Core.Families
open Core.Families.Nested (PublicBlock)
open GroupedExport (Declared)
open FamilySoundness.NestedPublicContextFold
open FamilySoundness.NestedPublicSourceCertificate (Fact)

def Covered (ds : List Declaration) (d : Declaration) : Prop :=
  ∀ {i u t}, Declared [d] i u t → Declared ds i u t

inductive Presents (p : PublicBlock) : Declaration → Prop
  | ordinary (empty : p.auxiliary = []) : Presents p (.family p.original)
  | nested : Presents p (.nested p)

variable {key : OracleCircuit} {params : Array F} {log : Log} {ids : Assignment}
  {ds : List Declaration} {b : Batch key params log} {p : PublicBlock} {d : Declaration}
  {i u : Nat} {t : VLean.Expr}

private theorem from_member {roles : Roles} {B : Core.Families.Block}
    (h : Fact.type i u t 0 ∈ familyFacts roles B) :
    ∃ e ∈ B.entries, i = e.constant.index ∧ u = e.universes ∧ t = e.constant.type := by
  rcases List.mem_append.mp h with h | h
  · obtain ⟨e, he, fact⟩ := List.mem_flatMap.mp h
    refine ⟨e, he, ?_⟩
    cases value : roles B e.position <;> simp [entryFacts, *] at fact
    all_goals split at fact <;> simp_all
  · simp [blockFacts] at h

theorem Slots.from_declaration (slots : Slots b ids p) (decl : Presents p d)
    (fact : Declared [d] i u t) :
    ∃ c ∈ p.constants, c.index = i ∧ Stored b ids i u t := by
  have h := fact.fact
  have member : ∀ {roles}, Fact.type i u t 0 ∈ familyFacts roles p.original →
      ∃ c ∈ p.constants, c.index = i ∧ Stored b ids i u t := by
    intro roles h
    obtain ⟨e, he, rfl, rfl, rfl⟩ := from_member h
    exact ⟨_, List.mem_append_left _ (List.mem_map.mpr ⟨e, he, rfl⟩), rfl, slots.entries e he⟩
  cases decl with
  | ordinary =>
    simp only [foldFacts, declFacts, List.append_nil] at h
    exact member h
  | nested =>
    simp only [foldFacts, declFacts, List.append_nil, nestedFacts, List.mem_append] at h
    rcases h with aux | h
    · obtain ⟨a, ha, hit⟩ := List.mem_flatMap.mp aux
      simp only [List.mem_cons, Fact.type.injEq, List.not_mem_nil, or_false,
        reduceCtorEq, and_true] at hit
      obtain ⟨rfl, rfl, rfl⟩ := hit
      exact ⟨_, List.mem_append_right _ (List.mem_map.mpr ⟨a, ha, rfl⟩), rfl, slots.auxiliary a ha⟩
    · exact member h

theorem Slots.declares (slots : Slots b ids p) (decl : Presents p d) (mem : d ∈ ds)
    {c : Constant} (hit : c ∈ p.constants) :
    ∃ u, Declared ds c.index u c.type ∧ Stored b ids c.index u c.type := by
  rcases List.mem_append.mp hit with orig | aux
  · obtain ⟨e, he, rfl⟩ := List.mem_map.mp orig
    refine ⟨_, ?_, slots.entries e he⟩
    cases decl with
    | ordinary => exact .family _ _ mem he rfl rfl rfl
    | nested => exact .nested _ _ mem he rfl rfl rfl
  · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp aux
    cases decl with
    | ordinary empty => simp [empty] at ha
    | nested => exact ⟨_, .auxiliary _ _ mem ha rfl rfl rfl, slots.auxiliary a ha⟩

end VLean.K.History.Reuse
