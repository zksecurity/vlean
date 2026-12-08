/- An accepted declaration stream has an accepted prefix. The arithmetic
   and string certificates use the same verified checker, pins and bound. -/
import Spec.StringCertificate.Accepted
import Proof.ArithmeticCertificate.Accepted

set_option autoImplicit false
namespace VLean.TermAdmission

open ConLeche ConLeche.Cached

private theorem runPrefix {mode : CheckMode} {pins : List NatOpPinSet} {bound : Nat}
    {solution : Option Solution} (pre suffix : List Declaration)
    {start finish : Nat × FEnv}
    (run : DeclsRun mode pins bound solution (pre ++ suffix) start finish) :
    ∃ middle, DeclsRun mode pins bound solution pre start middle := by
  induction pre generalizing start with
  | nil => exact ⟨start, .nil start⟩
  | cons _ rest ih =>
    cases run with
    | cons step tail =>
      obtain ⟨middle, run⟩ := ih tail
      exact ⟨middle, .cons step run⟩

private theorem checkDeclsPrefix {mode : CheckMode} {pins : List NatOpPinSet} {bound : Nat}
    {pre suffix : Array Declaration} {env : Env}
    (accepted : checkDecls mode pins bound (pre ++ suffix) = .ok env) :
    ∃ env', checkDecls mode pins bound pre = .ok env' := by
  obtain ⟨n, fe, run, _⟩ := checkDecls_run (justify := none) mode accepted
  change DeclsRun mode pins bound none (pre ++ suffix).toList
    (0, mkFEnv Env.empty) (n, fe) at run
  rw [Array.toList_append] at run
  obtain ⟨⟨n', fe'⟩, part⟩ := runPrefix pre.toList suffix.toList run
  exact ⟨fe'.env, checkDecls_of_run (justify := none) mode part⟩

private theorem acceptedResult {ε α : Type} (r : Except ε α) (h : r.isOk = true) :
    ∃ value, r = .ok value := by
  cases r with
  | error _ => exact nomatch h
  | ok value => exact ⟨value, rfl⟩

theorem StringCertificate.acceptedArithmetic (h : StringCertificate.Accepted) :
    ArithmeticCertificate.Accepted := by
  obtain ⟨_, runEq⟩ := acceptedResult StringCertificate.run h
  unfold StringCertificate.run at runEq
  obtain ⟨_, accepted⟩ := checkDeclsPrefix runEq
  change ArithmeticCertificate.run.isOk = true
  unfold ArithmeticCertificate.run
  rw [accepted]
  rfl

end VLean.TermAdmission
