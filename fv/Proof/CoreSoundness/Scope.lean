import Proof.CoreSoundness.BaseInduction
import Proof.CoreSoundness.Substitution

set_option autoImplicit false

namespace VLean.CoreSoundness
open VLean.Core

variable {env : Environment} {P Q : Nat → Prop} {e t : Expr}

theorem scopedMono (s : Scoped P e) (incl : ∀ i, P i → Q i) : Scoped Q e := by
  induction e <;> simp_all [Scoped]

theorem closedScope (e : Expr) (h : e.fvb = 0) : Scoped P e := by
  induction e <;> simp_all [Expr.fvb, Scoped]

theorem universeClosed {us : List Level} (h : LInstS e us t) : t.fvb = 0 := by
  induction h <;> simp_all [Expr.fvb]

theorem redScope (h : Red env e t) (s : Scoped P e) : Scoped P t := by
  induction h using VLean.Core.Induction.Red.rec (motive_2 := fun _ _ _ => True) with
  | stuck_fvar | stuck_const | stuck_proj | stuck_quot | stuck_succ => trivial
  | red_nat_add => trivial
  | red_nat_sub => trivial
  | red_nat_sub_trunc => trivial
  | red_nat_beq_true => trivial
  | red_nat_beq_less => trivial
  | red_nat_beq_greater => trivial
  | red_nat_ble_true => trivial
  | red_nat_ble_false => trivial
  | red_nat_mul => trivial
  | red_nat_div_zero => trivial
  | red_nat_mod_zero => trivial
  | red_nat_div => trivial
  | red_nat_mod => trivial
  | red_nat_gcd_left => trivial
  | red_nat_gcd_right => trivial
  | red_nat_land => trivial
  | red_nat_lor => trivial
  | red_nat_xor => trivial
  | red_nat_pow => trivial
  | red_nat_pow_base => trivial
  | red_nat_shift_left_zero => trivial
  | red_nat_shift_right_zero => trivial
  | red_nat_shift_left => trivial
  | red_nat_shift_right => trivial
  | red_delta_nat_left | red_delta_nat_right =>
    exact ⟨⟨closedScope _ (universeClosed (by assumption)),s.1.2⟩,s.2⟩
  | red_nat_zero => trivial
  | red_nat_succ => exact ⟨trivial,trivial⟩
  | red_nat_succ_lit => trivial
  | red_beta _ _ _ _ op _ => exact substScope op _ s.1.2 (by simpa using s.2)
  | red_zeta _ _ _ _ op _ => exact substScope op _ s.2.2 (by simpa using s.2.1)
  | red_delta _ _ _ _ _ _ _ _ _ _ _ _ op _ => exact closedScope _ (universeClosed op)
  | red_app _ _ _ _ _ ih => exact ⟨ih s.1,s.2⟩
  | red_trans _ _ _ _ _ _ ih jh => exact jh (ih s)

theorem reduceScope (h : e = t ∨ Red env e t) (s : Scoped P e) : Scoped P t := by
  rcases h with rfl | step
  · exact s
  · exact redScope step s

theorem replaceHeadScope {x y : Expr} (xs : List Expr) (source : Scoped P (xs.foldl Expr.app x))
    (head : Scoped P y) : Scoped P (xs.foldl Expr.app y) := by
  induction xs generalizing x y with
  | nil => exact head
  | cons a xs ih =>
    have arg : Scoped P a := by
      have proj (ys : List Expr) (f : Expr) (h : Scoped P (ys.foldl Expr.app f)) : Scoped P f := by
        induction ys generalizing f with
        | nil => exact h
        | cons _ ys inner => exact (inner _ h).1
      exact (proj xs (.app x a) source).2
    exact ih source ⟨head,arg⟩

theorem absScope {xs : List Expr} {d k : Nat} (h : Abs e xs d k t) (s : Scoped P e) :
    Scoped P t := by
  induction h <;> simp_all [Scoped]

private theorem dropFresh {d : Nat} (s : Scoped (fun i => P i ∨ i = d) e) (b : e.fvb ≤ d) :
    Scoped P e := by
  have within := scopedBound e s b
  clear b
  induction e <;> simp_all [Scoped] <;> grind

private def ScopeResult (e t : Expr) := ∀ P : Nat → Prop, Scoped P e → Scoped P t

private theorem appScope {f x ft a b out : Expr} (ih : ScopeResult f ft)
    (toPi : ft = .pi a b ∨ Red env ft (.pi a b)) (op : Inst b [x] 0 out) :
    ScopeResult (.app f x) out := by
  intro P s
  exact substScope op _ (reduceScope toPi (ih _ s.1)).2 (by simpa using s.2)

theorem letScope {a v b o t : Expr} (op : Inst b [v] 0 o) (ih : ScopeResult o t) :
    ScopeResult (.letE a v b) t := by
  intro P s
  exact ih P (substScope op P s.2.2 (by simpa using s.2.1))

theorem lamScope {a b o t out : Expr} {d : Nat} (fresh : (Expr.lam a b).fvb ≤ d)
    (op : Inst b [.fvar d a] 0 o) (ih : ScopeResult o t) (ab : Abs t [.fvar d a] d 0 out)
    (bound : out.fvb ≤ d) : ScopeResult (.lam a b) (.pi a out) := by
  intro P s
  let Q := fun i => P i ∨ i = d
  have incl (i : Nat) (h : P i) : Q i := Or.inl h
  have varScope : Scoped Q (.fvar d a) :=
    ⟨Or.inr rfl, (Nat.max_le.mp fresh).1, scopedMono s.1 incl⟩
  have os := substScope op Q (scopedMono s.2 incl) (by simpa using varScope)
  exact ⟨s.1, dropFresh (absScope ab (ih Q os)) bound⟩

local macro "scopeCases" : tactic => `(tactic|
  intros <;> first | apply appScope <;> assumption | apply letScope <;> assumption |
    apply lamScope <;> assumption | assumption | exact fun _ s => s.2.2 |
    exact fun _ _ => trivial | (intro _ _; apply closedScope; apply universeClosed; assumption) | trivial)

theorem checkScope (h : Check env e t) : ∀ P, Scoped P e → Scoped P t := by
  apply Check.rec (motive_1 := fun a t _ => ScopeResult a t)
    (motive_2 := fun a t _ => ScopeResult a t) (motive_3 := fun _ _ _ _ => True)
    (motive_4 := fun _ _ _ => True) (t := h)
  all_goals scopeCases

theorem inferScope (h : Infer env e t) : ∀ P, Scoped P e → Scoped P t := by
  apply Infer.rec (motive_1 := fun a t _ => ScopeResult a t)
    (motive_2 := fun a t _ => ScopeResult a t) (motive_3 := fun _ _ _ _ => True)
    (motive_4 := fun _ _ _ => True) (t := h)
  all_goals scopeCases

private theorem termOn (n : Names) {r r' : Nat → Nat} (s : Scoped P e)
    (agree : ∀ i, P i → r i = r' i) : term n r e = term n r' e := by
  induction e <;> simp_all [Scoped, term]

theorem abstractAt (w : World) (n : Names) {d : Nat} {e a out : Expr}
    (h : Abs e [.fvar d a] d 0 out) (s : Scoped (w.bind d).available e) (b : out.fvb ≤ d) :
    term n w.index out = (term n (w.bind d).index e).abstract1 w.depth := by
  let f := fun i => if i = d then w.depth else if w.index i = w.depth then w.depth+1 else w.index i
  have onSet : ∀ i, (w.bind d).available i → f i = (w.bind d).index i := by
    rintro i (⟨hi, lt⟩ | rfl)
    · simp [f, World.bind, extend, Nat.ne_of_lt lt, Nat.ne_of_lt (w.below i hi)]
    · simp [f, World.bind, extend]
  have noHit : ∀ i < d, f i ≠ f d := by
    intro i lt
    simp [f, Nat.ne_of_lt lt]
    split <;> omega
  have eq := abstractMapped n h f b noHit
  rw [termOn n s onSet, termOn n (absScope h s) onSet] at eq
  simpa [f, World.bind, termExtend out (absScope h s) b] using eq

end VLean.CoreSoundness
