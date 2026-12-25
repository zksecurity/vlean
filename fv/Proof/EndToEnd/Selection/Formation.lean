import Proof.EndToEnd.Selection.Archive

/-! Authenticate the block in the selected history. The membership of the
original family makes its addition a projection. The new family step uses
the annotations of the selected prefix, obtained from the pinned addresses
only after transferring the rule. -/

set_option autoImplicit false
namespace VLean.EndToEnd.Selection
open Swirl Core Core.Families Core.Admission TermAdmission
open K.History ReservedNames
open K.Family.DirectBatch (pinned)
open ConLeche (natZeroName natSuccName)

variable {key : OracleCircuit} {params : Array F} {log : J0.Log} {ids : Assignment}
  {ds prior kept : List Declaration} {Γ Δ : Context} {b : Batch key params log}
  {B : Core.Families.Block} {d : Declaration}

theorem extend_package {Θ : Context} (selected : Selection ds kept Δ) (mem : d ∈ ds)
    (package : ∀ q, d ≠ .point q) (added : Admits (d :: kept) Θ) :
    Selection ds (d :: kept) Θ := by
  refine ⟨?_, added, ?_⟩
  · intro x member
    rcases List.mem_cons.mp member with rfl | earlier
    · exact ⟨_,mem,.same _⟩
    exact selected.projection x earlier
  · intro later q before eq ax
    cases later with
    | nil => exact absurd (List.cons.inj eq).1 (package q)
    | cons x later => exact selected.standard later q before (List.cons.inj eq).2 ax

def Formed (ids : Assignment) (params : Array F) (Δ : Context) (B : Core.Families.Block) : Prop :=
  ∀ h : Reserved.History, (∀ e ∈ B.entries, e.constant.name ∈ Reserved.protectedNames →
    Reserved.blockMatches h B = true) →
    FamilyStep (Reserved.roles h) (pinned params ids.slot) Δ B (published (Reserved.roles h) Δ B)

theorem add_family (env : SelectionSetup key params log ids) (full : Admitted ids log ds Γ)
    (selected : Selection ds kept Δ) (mem : Declaration.family B ∈ ds)
    (rows : b.OrdinaryRows ids B)
    (bound : K.Point.BoundFamily log (K.Judgment.references log ids.slot) B)
    (labels : ∀ e ∈ B.entries, ids.name e.constant.index = e.constant.name)
    (fresh : ∀ e ∈ B.entries, Fresh Δ e.constant.index)
    (formed : Formed ids params Δ B) :
    Selection ds (.family B :: kept) (published (Reserved.roles (canonical kept)) Δ B) := by
  have small := selected.projection.admitted full env.rules.retain selected.admitted
  obtain ⟨arena, replay, extended⟩ := env.names
  have canonicalStep (h : Reserved.History) (auth : ∀ e ∈ B.entries,
      e.constant.name ∈ Reserved.protectedNames → Reserved.blockMatches h B = true) :=
    K.Family.Annotations.step_of_pinned env.rules.named env.setup small bound (formed h auth)
  have matched := authentic_of_rows replay env.layout env.setup env.rules.packages extended
    env.rules.named env.rules.retain small rows labels (canonicalStep (AllNamed ids))
  exact extend_package selected mem (fun _ => by simp)
    (.family selected.admitted fresh (small.family_newNames labels fresh) matched
      (canonicalStep (canonical kept) matched))

noncomputable def familyMask (Δ : Context) (B : Core.Families.Block) (i : Nat) : Bool := by
  classical
  exact decide (Stage.Scope Δ B i)

@[simp] theorem familyMask_eq {i : Nat} : familyMask Δ B i = true ↔ Stage.Scope Δ B i := by
  simp [familyMask]

theorem familyMask_own (Δ : Context) (B : Core.Families.Block) :
    ∀ e ∈ B.entries, familyMask Δ B e.constant.index = true :=
  fun e mem => familyMask_eq.mpr (.inr ⟨e,mem,rfl⟩)

end VLean.EndToEnd.Selection
