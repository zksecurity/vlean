import Proof.AdmissionSoundness.References

set_option autoImplicit false
namespace VLean.AdmissionSoundness
open VLean.Core VLean.CoreSoundness VLean.AdmissionRules

-- Decoding replaces constant identifiers by the full declarations they
-- denote. Public-name uniqueness recovers a typed identifier at a pinned
-- occurrence. Closed terms have no opaque free-variable annotations.
theorem recoverSlots {all expected : List Cell} {ref : Nat → Value}
    (unique : ∀ i ∈ all, ∀ k ∈ expected, ref i.val = ref k.val → i = k) {a b : Expr}
    (refA : References all a) (refB : References expected b) (closed : b.fvb = 0)
    (same : Value.ofTerm ref a = Value.ofTerm ref b) : a = b := by
  induction a generalizing b <;> cases b <;>
    simp_all only [Value.ofTerm,References,Expr.fvb,Value.leaf.injEq,Value.constant.injEq,
      Value.app.injEq,Value.pi.injEq,Value.lam.injEq,Value.letE.injEq,
      Expr.app.injEq,Expr.lam.injEq,Expr.pi.injEq,Expr.letE.injEq,Expr.sort.injEq,
      Expr.bvar.injEq,Expr.const.injEq,Nat.max_eq_zero_iff,Nat.succ_ne_zero]
  all_goals try contradiction
  all_goals try rfl
  case const.const c us d vs =>
    obtain ⟨i,hi,rfl⟩ := refA
    obtain ⟨k,hk,rfl⟩ := refB
    exact ⟨congrArg Fin.val (unique i hi k hk same.1),trivial⟩
  all_goals grind

theorem resolvesAt {slots : List Cell} (n : Names) {E : ConLeche.Env}
    (found : ∀ i ∈ slots, (E.find? (n.constant i.val)).isSome) (e : Expr)
    (ref : References slots e) (closed : e.fvb = 0) : (term n id e).constsResolve E = true := by
  induction e <;> simp_all [term,References,Expr.fvb,ConLeche.Expr.constsResolve]
  case const c us =>
    obtain ⟨i,hi,rfl⟩ := ref
    exact found _ hi

end VLean.AdmissionSoundness
