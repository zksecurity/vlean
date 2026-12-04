import Proof.AdmissionSoundness.Telescope

set_option autoImplicit false

namespace VLean.AdmissionSoundness
open VLean.Core VLean.CoreSoundness VLean.AdmissionRules

private def lambdaCount : Expr → Nat
  | .lam _ b => lambdaCount b + 1
  | _ => 0

private theorem absCount {e out : Expr} {xs : List Expr} {d k : Nat} (h : Abs e xs d k out) :
    lambdaCount e = lambdaCount out := by induction h <;> simp_all [lambdaCount]

private theorem closeCount {abs} {e out : Expr} {xs : List Expr}
    (decode : ∀ a s d k b, abs a s d k b → Abs a s d k b) (h : CloseLam abs e xs out) :
    lambdaCount out = xs.length + lambdaCount e := by
  induction h with
  | close_lam_nil => simp
  | close_lam_snoc _ _ _ _ _ _ _ hab _ _ _ ih =>
    have := absCount (decode _ _ _ _ _ hab)
    simp only [List.length_append,List.length_singleton,lambdaCount] at *
    omega

private theorem canStrip (n : Names) (k : Nat) (e : Expr) (bound : k ≤ lambdaCount e) :
    ((term n id e).stripLams k).isSome = true := by
  induction k generalizing e with
  | zero => rfl
  | succ k ih =>
    cases e <;> simp only [lambdaCount] at bound <;> try omega
    case lam a b => simpa [term, ConLeche.Expr.stripLams] using ih b (by omega)

private theorem cat {a b out : List Expr} (h : Concat a b out) : out = a ++ b := by
  induction h <;> simp_all

-- A public interface rule's actual stored RHS binds the full shared recursor
-- prefix plus this constructor's fields. This is the ruleBinds guard.
set_option maxHeartbeats 1500000 in
theorem familyRuleBinds {s : Store} {j : Inputs s} {reserved buses} (v : s.Valid j reserved buses)
    (decode : ∀ a xs d k b, j.abs a xs d k b → Abs a xs d k b)
    {pubs : List Publication} (row : InductiveFamily s j pubs) {r idx k nf rhs rank : Cell}
    (hit : (⟨1,.fixed,.interfaceRule rank r idx k nf rhs⟩ : Publication) ∈ pubs)
    (names : Names) :
    ∃ family, j.available (.familyContext family) ∧ family.recursor = r ∧ family.rank = rank ∧
      ((term names id (s.term rhs)).stripLams ((s.terms family.pre).length + nf.val)).isSome = true := by
  cases row <;> simp [MemberPublication.outputs] at hit
  case family_ctor =>
    expose_names
    obtain ⟨_,rfl,rfl,rfl,rfl,rfl,rfl⟩ := hit
    have length := closeCount decode ‹j.read (.closeLam rhsTail rhsBinders rhs)›.2
    have concat := cat ‹j.read (.concat pre fields rhsBinders)›.2
    have fieldsLen := (v.exprArrays fields (‹s.allStored .exprArray _› _ (by simp))).2.1
    rw [concat,List.length_append] at length
    refine ⟨family,‹j.read (.familyContext family)›.1,by rw [‹family = _›],by rw [‹family = _›],?_⟩
    rw [‹family = _›]
    apply canStrip
    dsimp
    omega

end VLean.AdmissionSoundness
