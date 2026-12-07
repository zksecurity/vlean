/- A cached certificate check is equivalent to a successful pure result
in the direction required by the arithmetic installer. The trusted checker
proves this simulation for every well-formed environment. -/
import ConLeche.Verify.Cached.BridgeCS1
import ConLeche.Verify.Cached.PinsC
import ConLeche.Verify.CheckerF

set_option autoImplicit false
namespace VLean.TermAdmission
open ConLeche ConLeche.Cached ConLeche.Verify

def cachedNatCertificate (E : Env) (pin : NatOpPinSet) (c : Name) (body : Expr) : CheckM Bool :=
  (checkDivModCertsC .verified (mkFEnv E) c body (divModCertStmts c)
    ((divModCertProofs pin c).map (Expr.substConstAllC c body))).run' {}

private theorem emptyCSOK (E : Env) : CSOK .verified false E ({} : CState) :=
  flushC_csok (CSOKF.fresh ({} : CState).maxNatSize)

theorem cachedNatCertificate_sound {E : Env} (wf : EnvWF E) {pin : NatOpPinSet} {c : Name}
    (member : c ∈ natDivModNames) {body : Expr} (closed : body.hasFvar = false)
    (accepted : cachedNatCertificate E pin c body = .ok true) :
    checkDivModCerts (pureOps .verified) E c body (divModCertStmts c) (divModCertProofs pin c)
      = .ok true := by
  let action := checkDivModCerts (sharedOpsC .verified (mkFEnv E)) E c body
    (divModCertStmts c) (divModCertProofs pin c)
  have read : cachedNatCertificate E pin c body = action.run' {} := by
    unfold cachedNatCertificate action
    rw [checkDivModCertsC_eq,checkDivModCertsF_eq]
  rw [read] at accepted
  obtain ⟨s',hr⟩ : ∃ s', action ({} : CState) = .ok (true,s') := by
    change Prod.fst <$> action ({} : CState) = .ok true at accepted
    cases run : action ({} : CState) with
    | error err =>
      rw [run] at accepted
      change (Except.error err : CheckM Bool) = .ok true at accepted
      contradiction
    | ok r =>
      obtain ⟨b,s'⟩ := r
      rw [run] at accepted
      change (Except.ok b : CheckM Bool) = .ok true at accepted
      have eq := Except.ok.inj accepted
      subst b
      exact ⟨s',rfl⟩
  exact (triple_iff_run.mp (checkDivModCertsS_spec wf closed (divModCertStmts_wscopedB member)
    (emptyCSOK E)) true s' hr).2

end VLean.TermAdmission
