import Proof.CoreSoundness.BaseEquivalence
import Proof.CoreSoundness.RecursorConversion
import Proof.CoreSoundness.ConversionWitness

set_option autoImplicit false
namespace VLean.CoreSoundness.Recursive
open VLean.Core
open VLean.Core.Recursive (Fact BaseRow)
variable {s : Environment} {ds : RecursorRows.Declarations}

private theorem fullLegacy {f : Fact} (h : legacy true s f) : Full s ds f :=
  embedLegacy (fun row => baseFull row) h

theorem kFires {e t : Expr} (h : IotaKReduction s ds e t) : Full s ds (.red e t) := by
  refine .step (legacy true s) (.iota ?_) (fun _ x => fullLegacy x)
  cases h
  apply IotaStep.red_iota_k <;> assumption

theorem etaFires {e t : Expr} (h : IotaEtaReduction s ds e t) : Full s ds (.red e t) := by
  refine .step (legacy true s) (.iota ?_) (fun _ x => fullLegacy x)
  cases h with
  | red_iota_eta eta row pre step fabric stuck pub head fire data cl =>
    refine .red_iota_eta _ _ eta row pre step ?_ stuck pub head fire (.inl data) cl
    cases fabric
    apply EtaStep.eta_major <;> assumption

theorem quotientIndFires {e t : Expr} (h : QuotientRows.Reduction s (Red s) (DefEq s) .ind e t) :
    Full s ds (.red e t) :=
  .step (legacy true s) (.ind h) (fun _ x => fullLegacy x)

-- Only the reduction, inference and stuck buses occur in the three guard rows.
theorem guardFact {b : RecursorRows.Buses} {e : Expr} {flag : Bool}
    (st : b.stuck = Stuck s) (it : b.infer = Infer s) (rd : b.red = Red s)
    (h : RecursorRows.Guard s ds b e flag) : Full s ds (.stuck e flag) := by
  refine .step (legacy true s) (.guard ?_) (fun _ x => fullLegacy x)
  obtain ⟨red,infer,eq,stuck,safe,eta,str⟩ := b
  dsimp only at st it rd
  subst stuck infer red
  cases h
  case stuck_rec => apply RecursorRows.Guard.stuck_rec <;> assumption
  case stuck_rec_one => apply RecursorRows.Guard.stuck_rec_one <;> assumption
  case stuck_rec_opaque => apply RecursorRows.Guard.stuck_rec_opaque <;> assumption

end VLean.CoreSoundness.Recursive
