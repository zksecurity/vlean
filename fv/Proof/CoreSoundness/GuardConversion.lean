import Proof.CoreSoundness.AndModel
import Proof.CoreSoundness.KWitness

set_option autoImplicit false
namespace VLean.Core.Recursive.GuardConversion
open VLean.CoreSoundness
open VLean.Core AndWitness

def stuckCall := (params ++ [subj]).foldl Expr.app (.const 2 [u])
def wrapped := Expr.app (.lam a stuckCall) l

theorem stuck : Full source ds (.stuck stuckCall true) := deriveFull (.guard ⟨_,stuckOne⟩)
theorem converts : Full source ds (.defeq wrapped stuckCall true) := by
  let J := Full source ds
  have step : J (.red wrapped stuckCall) :=
    baseFull (.red_beta _ _ _ _ (.inst_skip _ _ _ rfl (by decide)) ⟨rfl,rfl⟩)
  apply baseFull
  exact .defeq_red_ev _ _ _ stuckCall stuckCall prop prop prop .zero true true false false
    step (fun h => nomatch h) (fun _ => rfl) (fun h => nomatch h) (fun _ => rfl) (.inl rfl)
    (.inr ⟨rfl,fun h => h.2.2.1 rfl⟩) (fun _ => baseFull (.normal_stuck _ _ true (.inr rfl) stuck))
    (fun h => nomatch h) (fun h => nomatch h) (fun h => nomatch h) (fun _ => rfl) (.inl rfl)
    (fun h => nomatch h) (fun h => nomatch h) ⟨rfl,rfl,.inr rfl⟩

theorem checks : Full source ds (.check (.app (.fvar 6 (.pi stuckCall prop)) (.fvar 5 wrapped)) prop) :=
  baseFull (.check_app _ _ _ stuckCall prop wrapped _ (baseFull (.check_fvar _ _ ⟨rfl,rfl⟩))
    (.inl rfl) (baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)) (fun _ => converts) (.inst_skip _ _ _ rfl (by decide))
    ⟨rfl,rfl⟩)

end VLean.Core.Recursive.GuardConversion
