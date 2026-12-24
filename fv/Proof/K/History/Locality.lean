import Proof.CoreSoundness.LocalPins
import Proof.K.History.Locality.Base

/-
Replay of a derivation in a target that agrees with the source on retained slots only.
A proof about an earlier point uses it to drop every observation of a later slot.
-/
set_option autoImplicit false
namespace VLean.K.History.Locality
open VLean.Core
open VLean.Core.Recursive (Fact Derivation)
open VLean.CoreSoundness.Locality

variable {s t : Environment} {ds dt : RecursorRows.Declarations} {K : Nat → Prop} {P : Fact → Prop}

theorem Agreement.row (ag : Agreement s ds t dt K) (cl : Closed s ds K) (kept : Retained K P)
    {f : Fact} (k : Subjects K f) (row : Recursive.FullRow (source s K) (tables ds K) P f) :
    Recursive.FullRow t dt P f := by
  cases row with
  | core h =>
    refine .core ?_
    cases h with
    | base h => exact .base (ag.base kept k h)
    | structureEq h => exact .structureEq (ag.structureEq k.1 k.2 h)
    | reduce h => exact .reduce (ag.projection h)
    | check_proj c i x t h closed => exact .check_proj c i x t (ag.typeRow h) closed
    | infer_proj c i x t h closed => exact .infer_proj c i x t (ag.typeRow h) closed
  | iota h => exact .iota (ag.iota cl h)
  | lift h => exact .lift (ag.lift h)
  | ind h => exact .ind (ag.induction h)
  | guard h => exact .guard (ag.guard kept k h)

-- Any full derivation whose subjects are retained replays in an agreeing target.
theorem replayChecked (cl : Closed s ds K) (ag : Agreement s ds t dt K)
    {f : Fact} (tree : Recursive.Full s ds f) :
    Subjects K f → Output K f ∧ Recursive.Full t dt f := by
  induction tree with
  | step inputs row _ ih =>
    intro k
    obtain ⟨out,sliced⟩ := fullStep true cl (A := K) (fun _ h => h)
      (fun i h ki => (ih i h ki).1) k (Recursive.schemaFullRow row)
    exact ⟨out,.step (Filter K inputs)
      (ag.row cl (fun i h => ⟨h.2,(ih i h.1 h.2).1⟩) k (Recursive.concreteFullRow sliced))
      (fun i h => (ih i h.1 h.2).2)⟩

-- A slice names retained slots only, so its implicit pins need no separate premise.
theorem closedSlice {allow : Nat → Bool} (cl : Closed (pinSource s allow) ds K) :
    Closed (source s K) (tables ds K) K where
  type _ _ _ _ k h := cl.type _ _ _ _ k h.2
  value _ _ _ k h := cl.value _ _ _ k h.2
  pinned _ _ _ _ _ h := h.1
  family _ _ _ h := ⟨fun _ => h.2.1,fun _ => h.1⟩
  rhs _ _ _ _ _ k h := cl.rhs _ _ _ _ _ k h.2.2

theorem Agreement.ofSlice (ag : Agreement s ds t dt K) : Agreement (source s K) (tables ds K) t dt K :=
  { ag with
    constType := fun _ _ _ _ k h => ag.constType _ _ _ _ k h.2
    constValue := fun _ _ _ k h => ag.constValue _ _ _ k h.2
    recData := fun _ _ _ _ k h => ag.recData _ _ _ _ k h.2
    ctorOf := fun _ _ _ k c h => ag.ctorOf _ _ _ k c h.2.2
    indData := fun _ _ _ _ _ k h => ag.indData _ _ _ _ _ k h.2
    ctorData := fun _ _ _ _ k h => ag.ctorData _ _ _ _ k h.2
    recK := fun _ _ _ k h => ag.recK _ _ _ k h.2
    recItem := fun _ _ _ _ _ r k h => ag.recItem _ _ _ _ _ r k h.2.2 }

-- The same replay when closure covers only the eligible implicit pins.
theorem replayPins {allow : Nat → Bool} (cl : Closed (pinSource s allow) ds K)
    (ag : Agreement s ds t dt K) {f : Fact} (tree : PinTree s ds allow f) (k : Subjects K f) :
    Output K f ∧ Recursive.Full t dt f :=
  replayChecked (closedSlice cl) ag.ofSlice
    (CoreSoundness.Locality.replayPins cl (A := K) (fun _ h => h) tree k).2.2 k

-- The earlier slice targets satisfy the agreement.
theorem Agreement.slice (s : Environment) (ds : RecursorRows.Declarations) {K A : Nat → Prop}
    (sub : ∀ c, K c → A c) : Agreement s ds (source s A) (tables ds A) K := by
  constructor <;> intros <;> first
    | rfl
    | exact ⟨sub _ (by assumption),by assumption⟩
    | exact ⟨sub _ (by assumption),sub _ (by assumption),by assumption⟩

end VLean.K.History.Locality
