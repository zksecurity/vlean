import Proof.Families.PrefixClosing
import ConLeche.Verify.Cached.BlockPushes

set_option autoImplicit false
namespace VLean.TermAdmission
open ConLeche (Name)
open ConLeche.Expr

private theorem abs_lift (e : ConLeche.Expr) (d k a c : Nat) (cut : c ≤ k) :
    (e.abstract1 d k).liftLooseBVars a c = (e.liftLooseBVars a c).abstract1 d (k+a) := by
  induction e generalizing k c with
  | bvar i => by_cases h : i ≥ c <;> simp [abstract1,liftLooseBVars,h]
  | fvar i t => by_cases h : i = d <;> simp [abstract1,liftLooseBVars,h,cut]
  | _ => simp_all [abstract1,liftLooseBVars,show ∀ k a : Nat, k + 1 + a = k + a + 1 by intros; omega]

private theorem abs_notMentioned {e : ConLeche.Expr} {d : Nat} (k : Nat)
    (absent : ∀ l ∈ e.fvarLeaves, l.1 ≠ d) :
    e.abstract1 d k = e := by
  induction e generalizing k with
  | fvar i t =>
    have off := absent (i,t) (by simp [fvarLeaves])
    simp [abstract1,off]
  | _ => simp_all [abstract1,fvarLeaves]

theorem bindLocalsAt_lift (s pad cutoff : Nat) (ds : List Nat) (e : ConLeche.Expr) (le : cutoff ≤ s) :
    (bindLocalsAt s ds e).liftLooseBVars pad cutoff =
      bindLocalsAt (s+pad) ds (e.liftLooseBVars pad cutoff) := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    simp only [bindLocalsAt]
    rw [abs_lift _ _ _ _ _ (by omega),ih]
    congr 1
    omega

theorem bindLocalsAt_append (s : Nat) (xs ys : List Nat) (e : ConLeche.Expr) :
    bindLocalsAt s (xs ++ ys) e = bindLocalsAt (s+ys.length) xs (bindLocalsAt s ys e) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.cons_append,bindLocalsAt,ih,List.length_append]
    congr 1
    omega

private theorem bindLocalsAt_notMentioned (s : Nat) (ys : List Nat) (e : ConLeche.Expr)
    (absent : ∀ l ∈ e.fvarLeaves, l.1 ∉ ys) :
    bindLocalsAt s ys e = e := by
  induction ys with
  | nil => rfl
  | cons k ks ih =>
    simp only [bindLocalsAt]
    rw [ih (fun l hl off => absent l hl (.tail _ off))]
    exact abs_notMentioned _ (fun l hl eq => absent l hl (eq ▸ List.mem_cons_self))

/-- The result indices ignore the induction hypotheses. Dropping their
slots after closure therefore leaves the expression closed over the
prefix and fields alone. -/
theorem dropHypotheses (fs hs keys : List Nat) (e : ConLeche.Expr)
    (closed : e.looseBVarsBounded 0 = true)
    (absent : ∀ l ∈ e.fvarLeaves, l.1 ∉ hs) :
    ((bindLocalsAt (fs.length+hs.length) keys (bindLocals (fs ++ hs) e)).dropVars hs.length) =
      bindLocalsAt fs.length keys (bindLocals fs e) := by
  rw [← bindLocalsAt_zero,bindLocalsAt_append,bindLocalsAt_notMentioned 0 hs e absent,Nat.zero_add]
  have fields : bindLocalsAt hs.length fs e = (bindLocals fs e).liftLooseBVars hs.length 0 := by
    rw [← bindLocalsAt_zero,bindLocalsAt_lift 0 hs.length 0 fs e (by omega),Nat.zero_add,
      liftLooseBVars_eq_self closed]
  rw [fields,← bindLocalsAt_lift fs.length hs.length 0 keys _ (by omega),dropVars_lift]

end VLean.TermAdmission
