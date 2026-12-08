import Proof.Families.MutualTreeForestExample
import Spec.TermAdmission.Admitted

/-! Every admission input of the Tree/Forest block after the empty history:
the roles and annotations the empty history hands to a family step, fresh
indices, new names, the absence of protected names, and the block's
syntactic premises. Given a family step at those roles, the block is
admitted. -/

set_option autoImplicit false
namespace VLean.Core.Families.Example.TreeForest
open CoreSoundness Core.Admission

/-- The roles and annotations the empty history supplies. -/
abbrev historyRoles : Roles := Reserved.roles (canonical [])
abbrev historyAnnotations : Nat → Option Nat := Reserved.annotations (canonical [])

/-- The empty history is the challenge's `fun _ => none` history. -/
theorem canonicalEmpty : canonical [] = fun _ => none := rfl

/-- The Tree/Forest block is no reserved block. -/
theorem blockUnmatched : Reserved.blockMatches (canonical []) block = false := by decide

theorem annotationsNone : historyAnnotations = fun _ => none := by
  funext i
  simp [historyAnnotations,Reserved.annotations,canonicalEmpty]

theorem rolesNone (pos : Position) : historyRoles block pos = none := by
  cases pos <;> simp [historyRoles,Reserved.roles,blockUnmatched] <;> split <;> rfl

/-- Neither former is a one-argument wrapper at the history's annotations. -/
theorem treeKept : historyAnnotations 0 ≠ some 1 := by rw [annotationsNone]; simp
theorem forestKept : historyAnnotations 1 ≠ some 1 := by rw [annotationsNone]; simp

/-- The certificate at the history's roles and annotations. -/
theorem historyCertificate :
    MutualFamily historyRoles historyAnnotations (withColumns empty block historyRoles) block layout :=
  certificate treeKept forestKept

theorem freshEntries : ∀ e ∈ block.entries, Fresh empty e.constant.index :=
  fun _ _ _ _ _ h => h.elim

theorem newNames : NewNames [] (.family block) := by simp [NewNames]

/-- No entry carries a protected name. -/
theorem authentic : ∀ e ∈ block.entries, e.constant.name ∈ Reserved.protectedNames →
    Reserved.blockMatches (canonical []) block = true := by
  intro e he
  rw [entriesEq] at he
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact fun pin => (of_decide_eq_false (by decide) pin).elim

theorem recNames : ∀ m ∈ block.members, m.recursor.name = .str m.former.name "rec" := by
  intro m hm
  change m ∈ [treeMember,forestMember] at hm
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hm
  rcases hm with rfl | rfl <;> rfl

/-- A family step of the block at the empty history's roles and
annotations admits it after the empty history. -/
theorem historyOfStep {after : Context}
    (step : FamilyStep historyRoles historyAnnotations empty block after) :
    Admits [.family block] after :=
  Admits.family .empty freshEntries newNames authentic step

/-- Every premise of the block's admission after the empty history, by name. -/
theorem admissionInputs :
    MutualFamily historyRoles historyAnnotations (withColumns empty block historyRoles) block layout ∧
    (∀ e ∈ block.entries, Fresh empty e.constant.index) ∧
    NewNames [] (.family block) ∧
    (∀ e ∈ block.entries, e.constant.name ∈ Reserved.protectedNames →
      Reserved.blockMatches (canonical []) block = true) ∧
    (block.entries.map (·.constant.index)).Nodup ∧ (block.entries.map (·.constant.name)).Nodup ∧
    (∀ m ∈ block.members, m.recursor.name = .str m.former.name "rec") ∧
    (∀ e ∈ block.entries, Closed e.universes e.constant.type) ∧
    (∀ m ∈ block.members, ∀ c ∈ m.ctors, Closed (block.numUniverses+block.large.toNat) c.rhs) :=
  ⟨historyCertificate,freshEntries,newNames,authentic,indexNames,declNames,recNames,typeBounds,ruleBounds⟩

end VLean.Core.Families.Example.TreeForest
