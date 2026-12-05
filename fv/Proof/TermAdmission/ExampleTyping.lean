import Proof.TermAdmission.ExampleBinders
import Proof.CoreSoundness.RecursorConversion

set_option autoImplicit false
namespace VLean.TermAdmission.Example
open VLean.Core VLean.Core.Admission
open VLean.CoreSoundness
open VLean.Core.Recursive (baseFull)

theorem atIndex {xs : List Expr} {i : Nat} {e : Expr} (hit : xs[i]? = some e) : Get xs i e := by
  suffices go : ∀ ys : List Expr, ys.reverse[i]? = some e → Get ys.reverse i e by
    simpa using go xs.reverse (by simpa using hit)
  intro ys
  clear hit
  induction ys with
  | nil => simp
  | cons t ys ih =>
    rw [List.reverse_cons]
    intro hit
    let xs := ys.reverse
    change (xs ++ [t])[i]? = some e at hit
    change Get (xs ++ [t]) i e
    by_cases h : i < xs.length
    · exact .get_prev xs _ _ _ (by simp; omega) (ih (by rwa [List.getElem?_append_left h] at hit))
    · have lt := (List.getElem?_eq_some_iff.mp hit).1
      simp only [List.length_append,List.length_singleton] at lt
      obtain rfl : i = xs.length := by omega
      simp at hit
      subst e
      exact .get_last _ _ _ (by simp)

def plug (xs : List Expr) (k : Nat) : Expr → Expr
  | .bvar i => if i < k then .bvar i else xs.getD (i-k) (.bvar i)
  | .app a b => .app (plug xs k a) (plug xs k b)
  | .lam a b => .lam (plug xs k a) (plug xs (k+1) b)
  | .pi a b => .pi (plug xs k a) (plug xs (k+1) b)
  | .letE t a b => .letE (plug xs k t) (plug xs k a) (plug xs (k+1) b)
  | .proj c i a => .proj c i (plug xs k a)
  | e => e

theorem plugCorrect (xs : List Expr) (sc : arrayLbr xs = 0) (e : Expr) (k : Nat)
    (bound : e.lbr ≤ k + xs.length) : Inst e xs k (plug xs k e) := by
  induction e generalizing k <;> try exact .inst_skip _ _ _ sc (Nat.zero_le _)
  case bvar i =>
    change i+1 ≤ k+xs.length at bound
    by_cases h : i < k
    · simpa [plug,h] using Inst.inst_skip (.bvar i) xs k sc (by change i+1 ≤ k; omega)
    · have lt : i-k < xs.length := by omega
      simpa [plug,h,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem lt] using
        Inst.inst_var i xs[i-k] xs k sc (by omega) lt (atIndex (List.getElem?_eq_getElem lt))
  all_goals simp only [Expr.lbr,Nat.max_le] at bound
  case app => exact .inst_app _ _ _ _ _ _ sc (by apply_assumption; omega) (by apply_assumption; omega)
  case pi => exact .inst_pi _ _ _ _ _ _ sc (by apply_assumption; omega) (by apply_assumption; omega)
  case lam => exact .inst_lam _ _ _ _ _ _ sc (by apply_assumption; omega) (by apply_assumption; omega)
  case letE =>
    exact .inst_let _ _ _ _ _ _ _ _ sc (by apply_assumption; omega) (by apply_assumption; omega)
      (by apply_assumption; omega)
  case proj => exact .inst_proj _ _ _ _ _ _ sc (by apply_assumption; omega)

variable {Γ : Context}
theorem piCheck {A B : Expr} {u v w : Level}
    (dom : Core.Check Γ.1 Γ.2 A (.sort u))
    (body : Core.Check Γ.1 Γ.2 (plug [.fvar (Expr.pi A B).fvb A] 0 B) (.sort v))
    (imax : LIMaxS u v w) (cl : (Expr.pi A B).lbr = 0) : Core.Check Γ.1 Γ.2 (.pi A B) (.sort w) :=
  baseFull (.check_pi _ _ _ _ _ _ _ _ _ (Nat.le_refl _) (plugCorrect _ rfl _ _
    (by change max A.lbr (B.lbr-1) = 0 at cl; simp; omega)) dom (.inl rfl) body (.inl rfl) imax ⟨cl,rfl⟩)

theorem appCheck {f x A B : Expr}
    (fn : Core.Check Γ.1 Γ.2 f (.pi A B)) (arg : Core.Check Γ.1 Γ.2 x A)
    (bx : x.lbr = 0) (bb : B.lbr ≤ 1) (cl : closedPair (.app f x) (plug [x] 0 B)) :
    Core.Check Γ.1 Γ.2 (.app f x) (plug [x] 0 B) :=
  baseFull (.check_app _ _ _ _ _ _ _ fn (.inl rfl) arg (fun h => (h rfl).elim)
    (plugCorrect _ (by simp [arrayLbr,bx]) _ _ bb) cl)

theorem appInfer {f x A B : Expr} (fn : Recursive.Full Γ.1 Γ.2 (.infer f (.pi A B)))
    (bx : x.lbr = 0) (bb : B.lbr ≤ 1) (cl : closedPair (.app f x) (plug [x] 0 B)) :
    Recursive.Full Γ.1 Γ.2 (.infer (.app f x) (plug [x] 0 B)) :=
  baseFull (.infer_app _ _ _ _ _ _ fn (.inl rfl) (plugCorrect _ (by simp [arrayLbr,bx]) _ _ bb) cl)

end VLean.TermAdmission.Example
