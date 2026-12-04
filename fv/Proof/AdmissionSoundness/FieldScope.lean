import Proof.AdmissionSoundness.RecursorFrame
import Proof.CoreSoundness.Frame

set_option autoImplicit false
namespace VLean.AdmissionSoundness
open VLean.Core VLean.CoreSoundness VLean.AdmissionRules

-- Each stored variable key is below its expression's ranged free-variable
-- bound. The identity map suffices even when a telescope skips keys.
def storeReindexing : Reindexing :=
  ⟨fun i => i < 2^28,id,2^28,fun _ h => h,fun _ _ _ _ h => h⟩

private theorem storedScoped {s : Store} {j : Inputs s} {reserved buses} (v : s.Valid j reserved buses)
    (e : Cell) (stored : s.stored .expr e) : StoreScoped storeReindexing.available (s.term e) := by
  induction n : e.val using Nat.strongRecOn generalizing e with
  | ind n ih =>
    have child (i : Cell) (h : s.child e i) :=
      ih i.val (n ▸ earlierRank (v.ids _ i h.1) (v.ids _ e stored) h.2) i h.1 rfl
    have facts := v.expressions e stored
    have view := facts.1
    simp only [Store.exprView] at view
    split at view
    · rw [view]; trivial
    · rw [view.2.1]
      have h := annotationBound v stored view.2.1
      refine ⟨?_,h.1,h.2,child _ view.1⟩
      have count := facts.2.2.1
      have range := facts.2.2.2.2.2.1
      rw [view.2.1] at count
      change (s.expr e).fvb.val = (s.expr e).x.val+1 at count
      change (s.expr e).fvb.val < 2^28 at range
      exact Nat.lt_trans (count ▸ Nat.lt_succ_self _) range
    · rw [view.2]; trivial
    · rw [view.2.2]; trivial
    · rw [view.2.2]; exact ⟨child _ view.1,child _ view.2.1⟩
    · rw [view.2.2]; exact ⟨child _ view.1,child _ view.2.1⟩
    · rw [view.2.2]; exact ⟨child _ view.1,child _ view.2.1⟩
    · rw [view.2.2.2]; exact ⟨child _ view.1,child _ view.2.1,child _ view.2.2.1⟩
    · rw [view.2.2.2.2]; exact child _ view.2.2.2.1
    · obtain ⟨_,eq⟩ := view; rw [eq]; trivial
    · obtain ⟨_,eq⟩ := view; rw [eq]; trivial
    · contradiction

private theorem scopedOfStore {e : Expr} {P : Nat → Prop} (h : StoreScoped P e) : Scoped P e := by
  induction e <;> simp_all [StoreScoped,Scoped]

theorem storedFieldFrame {s : Store} {j : Inputs s} {reserved buses} (v : s.Valid j reserved buses)
    {xs : Cell} (stored : s.stored .exprArray xs) {d a} (var : .fvar d a ∈ s.terms xs) (n : Names) :
    Scoped storeReindexing.available a ∧ ConLeche.Sem.Frame storeReindexing.depth (term n id a) := by
  obtain ⟨i,hi,atId⟩ := storedEntry v xs stored var
  have scope := storedScoped v i hi
  rw [atId] at scope
  exact ⟨scopedOfStore scope.2.2.2,frameOfValidStore n storeReindexing a scope.2.2.2 scope.2.1⟩

end VLean.AdmissionSoundness
