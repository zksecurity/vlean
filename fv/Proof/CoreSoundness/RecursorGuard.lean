import Spec.CoreSoundness.RecursorGuard
import Proof.CoreSoundness.TypingKit

set_option autoImplicit false
namespace VLean.CoreSoundness.RecursorProof
open VLean.Core

private theorem exposes {s : Environment} {ds : RecursorRows.Declarations} {b : RecursorRows.Buses}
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

theorem guards (s : Environment) (n : Names) (env : ConLeche.Env) (r : Reindexing) :
    RecursorGuardClaims s n env r := by
  constructor
  · intro ds b e f g
    obtain ⟨m,x,c,⟨cl,us,_,_,_,_,_,sp,_⟩,_⟩ := exposes g
    exact neutral n r.index (spineAgreement n r.index _ _ _ sp).1 rfl cl
  · intro ds ag b e f g
    obtain ⟨m,x,c,⟨_,us,args,p,is,tail,q,sp,kind,_,data,rfl,step⟩,stop⟩ := exposes g
    obtain ⟨cv,k,rules,rec⟩ := ag.recLookup _ _ _ _ kind data
    obtain ⟨head,as⟩ := spineAgreement n r.index _ _ _ sp
    refine ⟨c,us,cv,_,_,k,rules,x,m,head,rec,?_,step,stop⟩
    rw [as,← List.length_append]
    simp

end VLean.CoreSoundness.RecursorProof
