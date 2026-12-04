import Spec.Rules.RecursorRows
import Proof.CoreSoundness.TypingKit

set_option autoImplicit false
namespace VLean.CoreSoundness.RecursorProof
open VLean.Core

theorem exposes {s : Environment} {ds : RecursorRows.Declarations} {b : RecursorRows.Buses}
    {e : Expr} {flag : Bool} (g : RecursorRows.Guard s ds b e flag) :
    ∃ m x r, RecursorRows.Major s b e m x r ∧
      (b.stuck m true ∨ ∃ k vs args, Spine m (.const k vs) args ∧ s.kind k = .theoremSlot) := by
  cases g with
  | stuck_rec | stuck_rec_one =>
    exact ⟨_,_,_,by assumption,.inl (by assumption)⟩
  | stuck_rec_opaque _ _ _ _ _ _ _ k thm pre stuck _ _ sp th =>
    refine ⟨_,_,_,pre,?_⟩
    cases thm with
    | false => exact .inl (stuck rfl)
    | true => obtain ⟨_,_,rfl,kind⟩ := th rfl; exact .inr ⟨_,_,_,sp,kind⟩

end VLean.CoreSoundness.RecursorProof
