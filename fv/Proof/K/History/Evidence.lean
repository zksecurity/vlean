import Proof.K.Family.Parent
import Proof.K.Nested.Formation.SourceGroup.Groups
import Proof.K.Slot.FamilyIds.Arity
import Proof.K.History.Origins

/-! Address facts retained with the declarations of an admitted history.
All indices refer to the common assignment across batches. -/
set_option autoImplicit false
namespace VLean.K.History
open Swirl J0 Core Core.Admission Core.Families Core.Families.Nested
open Family.Parent (PairAt PairedAddresses)
open Nested.Formation.SourceGroup (Rooted)

/-- The address determines the same universe count on every use. -/
def CountAt (ids : Assignment) (log : Log) (i count : Nat) : Prop :=
  ∃ u : F, Slot.FamilyIds.Arity log (ids.address i) u ∧ u.val = count

structure BlockEvidence (ids : Assignment) (log : Log) (B : Core.Families.Block) : Prop where
  rooted : ∃ root interfaces, Rooted log ids.slot (SourceGroup.ofBlock B) root interfaces
  pairs : ∀ m ∈ B.members, ∀ {j k}, m.ctors[j]? = some k →
    PairAt log (ids.address m.former.index) (ids.address k.index) j
  counts : ∀ e ∈ B.entries, CountAt ids log e.constant.index e.universes

structure NestedEvidence (ids : Assignment) (log : Log) (p : PublicBlock) : Prop where
  original : BlockEvidence ids log p.original
  auxiliary : ∀ a ∈ p.auxiliary, CountAt ids log a.constant.index
    (p.original.numUniverses + p.original.large.toNat)

structure Evidence (ids : Assignment) (log : Log) (ds : List Declaration) : Prop where
  ordinary : ∀ {B}, Declaration.family B ∈ ds → BlockEvidence ids log B
  nested : ∀ {p}, Declaration.nested p ∈ ds → NestedEvidence ids log p

open FamilySoundness.NestedSourceEnv (Origin)

namespace Evidence
variable {ids : Assignment} {log : Log} {ds : List Declaration} {Γ : Context}

theorem empty : Evidence ids log [] := by
  constructor <;> simp

theorem point (h : Evidence ids log ds) (p) : Evidence ids log (.point p :: ds) := by
  constructor
  · intro B mem
    exact h.ordinary ((List.mem_cons.mp mem).resolve_left (by simp))
  · intro q mem
    exact h.nested ((List.mem_cons.mp mem).resolve_left (by simp))

theorem quotient (h : Evidence ids log ds) (p) : Evidence ids log (.quotient p :: ds) := by
  constructor
  · intro B mem
    exact h.ordinary ((List.mem_cons.mp mem).resolve_left (by simp))
  · intro q mem
    exact h.nested ((List.mem_cons.mp mem).resolve_left (by simp))

theorem add_family (h : Evidence ids log ds) {B} (row : BlockEvidence ids log B) :
    Evidence ids log (.family B :: ds) := by
  constructor
  · intro b mem
    rcases List.mem_cons.mp mem with eq|past
    · cases eq; exact row
    · exact h.ordinary past
  · intro q mem
    exact h.nested ((List.mem_cons.mp mem).resolve_left (by simp))

theorem add_nested (h : Evidence ids log ds) {p} (row : NestedEvidence ids log p) :
    Evidence ids log (.nested p :: ds) := by
  constructor
  · intro B mem
    exact h.ordinary ((List.mem_cons.mp mem).resolve_left (by simp))
  · intro q mem
    rcases List.mem_cons.mp mem with eq|past
    · cases eq; exact row
    · exact h.nested past

theorem origin (h : Evidence ids log ds) {B} (found : Origin ds B) : BlockEvidence ids log B := by
  rcases found with mem|⟨p, mem, rfl⟩
  · exact h.ordinary mem
  · exact (h.nested mem).original

theorem paired (h : Evidence ids log ds) (ok : Admits ds Γ) : PairedAddresses ids log Γ := by
  intro k i j ctor
  obtain ⟨B, found, m, inside, c, at_, rfl, rfl⟩ := (origins_of_admits ok).ctor ctor
  exact (h.origin found).pairs m inside at_

theorem rooted (h : Evidence ids log ds) {g} (mem : g ∈ sourceGroups ds) :
    ∃ root interfaces, Rooted log ids.slot g root interfaces := by
  obtain ⟨d, inside, group⟩ := List.mem_filterMap.mp mem
  cases d with
  | point | quotient => cases group
  | family B => cases group; exact (h.ordinary inside).rooted
  | nested p => cases group; exact (h.nested inside).original.rooted

end Evidence
end VLean.K.History
