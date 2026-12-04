import Spec.AdmissionSoundness.ExpressionHash
import Proof.AdmissionSoundness.References

set_option autoImplicit false
namespace VLean.AdmissionSoundness
open VLean.AdmissionRules VLean.CoreSoundness

private theorem digitsInject (xs ys : List Cell) (len : xs.length = ys.length)
    (eq : xs.foldr (fun x n => x.val + 2013265921 * n) 0 =
      ys.foldr (fun x n => x.val + 2013265921 * n) 0) : xs = ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all
  | cons x xs ih =>
    cases ys with
    | nil => simp at len
    | cons y ys =>
      simp only [List.foldr_cons] at eq
      have ex : x.val = y.val := by
        have hx := x.isLt
        have hy := y.isLt
        omega
      rw [Fin.ext ex, ih _ (by simpa using len) (by omega)]

theorem addressNumber_injective : Function.Injective addressNumber := by
  intro a b eq
  have same := digitsInject a.toList b.toList (by simp) eq
  exact Vector.toList_inj.mp same

theorem hashMatches {s : Store} {j : Inputs s} {fs hash} (h : ExprHashInterpretation s j fs hash)
    {i d t} (read : j.available (.exprHash i d)) (expected : (t,d) ∈ fs) : addressed s (s.term i) = t :=
  h.separates _ _ (Or.inr ⟨i,d,read,rfl⟩) (Or.inl (List.mem_map_of_mem expected))
    ((h.reads _ _ read).trans (h.fixture _ expected).symm)

theorem mapSlotsFvb (f : Nat → Nat) (e : Expr) : (mapSlots f e).fvb = e.fvb := by
  induction e <;> simp_all [mapSlots,Expr.fvb]

-- A collision-free address comparison recovers slot-level syntax when every
-- constant on the left has a typed provider and the right-hand references
-- have unique owners among those providers.
theorem recoverSlots {all expected : List Cell} {tag : Nat → Nat}
    (unique : ∀ i ∈ all, ∀ k ∈ expected, tag i.val = tag k.val → i = k) {a b : Expr}
    (refA : References all a) (refB : References expected b) (closed : a.fvb = 0)
    (same : mapSlots tag a = mapSlots tag b) : a = b := by
  induction a generalizing b <;> cases b <;> simp_all only [mapSlots,References,Expr.fvb,
    Expr.app.injEq,Expr.lam.injEq,Expr.pi.injEq,Expr.letE.injEq,Expr.sort.injEq,Expr.bvar.injEq,
    Expr.const.injEq,Nat.max_eq_zero_iff,Nat.succ_ne_zero]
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
