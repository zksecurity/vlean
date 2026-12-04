import Spec.Rules.RecursorRows
import Proof.CoreSoundness.TypingKit

set_option autoImplicit false
namespace VLean.CoreSoundness.RecursorProof
open VLean.Core

theorem exposes {s : Environment} {ds : RecursorRows.Declarations} {b : RecursorRows.Buses}
    {e : Expr} {flag : Bool} (g : RecursorRows.Guard s ds b e flag) :
    ∃ m x r, RecursorRows.Major s b e m x r := by
  obtain ⟨_,g⟩ := g
  cases g <;> exact ⟨_,_,_,by assumption⟩

end VLean.CoreSoundness.RecursorProof
