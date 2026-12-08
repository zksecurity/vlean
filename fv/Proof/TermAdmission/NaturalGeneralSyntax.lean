import Proof.TermAdmission.ReservedTelescope
import Proof.CoreSoundness.Substitution
import Spec.Rules.Families.Recursive

set_option autoImplicit false
namespace VLean.TermAdmission.NaturalGeneral
open Core Core.Families CoreSoundness

/-- A constant without a stored value is stuck: delta needs a value, and
every other reduction row needs a spine with arguments or another head. -/
theorem noConstRed {Γ : Context} {c : Nat} {us : List Level} {out : Expr}
    (noValue : ∀ v p, ¬ Γ.1.constValue c v p) (step : Core.Red Γ.1 Γ.2 (.const c us) out) : False := by
  have h : Recursive.Full Γ.1 Γ.2 (.red (.const c us) out) := step
  clear step
  have noArgs {d vs xs} (sp : Spine (.const c us) (.const d vs) xs) : xs = [] := by
    cases sp with
    | spine_head => rfl
  have noIota {w} (p : RecursorRows.Prefix Γ.1 Γ.2 (.const c us) w) : False := by
    have := noArgs p.2.2.1
    simp at this
  generalize he : Core.Recursive.Fact.red (.const c us) out = fact at h
  induction h generalizing out with
  | step _ row _ ih =>
    cases he
    cases row with
    | core row =>
      cases row with
      | reduce r => cases r
      | base row =>
        cases row with
        | red_trans _ _ _ read _ _ => exact ih _ read rfl
        | red_delta _ _ _ _ _ _ _ _ _ _ value _ _ _ => exact noValue _ _ value
    | iota row => cases row <;> (apply noIota; assumption)
    | lift row =>
      cases row with
      | red_quot_lift _ _ _ _ _ _ _ _ _ _ fire _ _ =>
        obtain ⟨sp,_,args,_⟩ := fire
        rw [noArgs sp] at args
        simp at args
    | ind row =>
      cases row with
      | red_quot_ind _ _ _ _ _ _ _ _ fire _ =>
        obtain ⟨sp,_,args,_⟩ := fire
        rw [noArgs sp] at args
        simp at args

/-- Closing a list of opened locals into Pi binders, last local first. -/
def closePiRaw (xs : List Expr) (body : Expr) : Expr :=
  xs.foldr (fun x rest => match x with
    | .fvar d a => .pi a (abstractLocal d 0 rest)
    | _ => rest) body

/-- Closing a list of opened locals into lambda binders, last local first. -/
def closeLamRaw (xs : List Expr) (body : Expr) : Expr :=
  xs.foldr (fun x rest => match x with
    | .fvar d a => .lam a (abstractLocal d 0 rest)
    | _ => rest) body

theorem abstractLocalBelow {d : Nat} (k : Nat) {e : Expr} (h : e.fvb ≤ d) : abstractLocal d k e = e := by
  induction e generalizing k with
  | fvar i A _ =>
    have : d ≠ i := by simp [Expr.fvb] at h; omega
    simp [abstractLocal,this]
  | app a b iha ihb =>
    simp only [Expr.fvb,Nat.max_le] at h
    simp [abstractLocal,iha _ h.1,ihb _ h.2]
  | lam a b iha ihb =>
    simp only [Expr.fvb,Nat.max_le] at h
    simp [abstractLocal,iha _ h.1,ihb _ h.2]
  | pi a b iha ihb =>
    simp only [Expr.fvb,Nat.max_le] at h
    simp [abstractLocal,iha _ h.1,ihb _ h.2]
  | letE a v b iha ihv ihb =>
    simp only [Expr.fvb,Nat.max_le] at h
    simp [abstractLocal,iha _ h.1,ihv _ h.2.1,ihb _ h.2.2]
  | proj c i a ih =>
    simp only [Expr.fvb] at h
    simp [abstractLocal,ih _ h]
  | _ => rfl

/-- A single-local abstraction whose result no longer mentions the local
is the syntactic abstraction of that local. -/
theorem absLocal {e out ty : Expr} {d k : Nat} (h : Abs e [.fvar d ty] d k out) (bound : out.fvb ≤ d) :
    out = abstractLocal d k e := by
  generalize hs : [Expr.fvar d ty] = s at h
  induction h with
  | abs_skip e _ _ k _ b => exact (abstractLocalBelow k b).symm
  | abs_hit i j t xs d k _ lookup =>
    rw [← hs] at lookup
    have eq := lookupExpr lookup
    cases j with
    | zero => simp at eq; obtain ⟨rfl,rfl⟩ := eq; simp [abstractLocal]
    | succ j => simp at eq
  | abs_keep i t xs d k _ =>
    have : d ≠ i := by simp [Expr.fvb] at bound; omega
    simp [abstractLocal,this]
  | abs_proj c i x out xs d k _ _ ih =>
    simp only [Expr.fvb] at bound
    simp [abstractLocal,ih bound hs]
  | abs_app a b a' b' xs d k _ _ _ iha ihb =>
    simp only [Expr.fvb,Nat.max_le] at bound
    simp [abstractLocal,iha bound.1 hs,ihb bound.2 hs]
  | abs_lam a b a' b' xs d k _ _ _ iha ihb =>
    simp only [Expr.fvb,Nat.max_le] at bound
    simp [abstractLocal,iha bound.1 hs,ihb bound.2 hs]
  | abs_pi a b a' b' xs d k _ _ _ iha ihb =>
    simp only [Expr.fvb,Nat.max_le] at bound
    simp [abstractLocal,iha bound.1 hs,ihb bound.2 hs]
  | abs_let a v b a' v' b' xs d k _ _ _ _ iha ihv ihb =>
    simp only [Expr.fvb,Nat.max_le] at bound
    simp [abstractLocal,iha bound.1 hs,ihv bound.2.1 hs,ihb bound.2.2 hs]

theorem ClosePi.raw {e out : Expr} {xs : List Expr} (h : ClosePi Abs e xs out) : out = closePiRaw xs e := by
  induction h with
  | close_pi_nil => rfl
  | close_pi_snoc e ty body out d p bound ab _ _ _ ih =>
    rw [ih,absLocal ab bound]
    simp [closePiRaw,List.foldr_append]

theorem CloseLam.raw {e out : Expr} {xs : List Expr} (h : CloseLam Abs e xs out) : out = closeLamRaw xs e := by
  induction h with
  | close_lam_nil => rfl
  | close_lam_snoc e ty body out d p bound ab _ _ _ ih =>
    rw [ih,absLocal ab bound]
    simp [closeLamRaw,List.foldr_append]

theorem linstaNil {us ws : List Level} (h : LInstA [] us ws) : ws = [] := by
  generalize e : ([] : List Level) = vs at h
  cases h with
  | linsta_nil => rfl
  | linsta_snoc p q _ u v _ _ => simp at e

theorem linstConst {c : Nat} {us : List Level} {out : Expr} (h : LInst (.const c []) us out) :
    out = .const c [] := by
  cases h with
  | linst_skip => rfl
  | linst_const _ _ ws _ _ subst => rw [linstaNil subst]

theorem linstSuccZero {us : List Level} {out : Expr} (h : LInst (.sort (.succ .zero)) us out) :
    out = .sort (.succ .zero) := by
  cases h with
  | linst_skip => rfl
  | linst_sort _ v _ _ subst =>
    cases subst with
    | linstl_skip => rfl
    | linstl_succ _ a _ child => cases child <;> rfl

theorem linstConstPi {c : Nat} {us : List Level} {out : Expr}
    (h : LInst (.pi (.const c []) (.const c [])) us out) : out = .pi (.const c []) (.const c []) := by
  cases h with
  | linst_skip => rfl
  | linst_pi _ _ _ _ _ _ a b => rw [linstConst a,linstConst b]

theorem stripsConst {ann : Nat → Option Nat} {c : Nat} {us : List Level} {out : Expr}
    (h : Strips ann (.const c us) out) : out = .const c us := by
  cases h with
  | keep => rfl
  | wrapper sp _ _ => cases sp

theorem instConst {c : Nat} {us : List Level} {s : List Expr} {k : Nat} {out : Expr}
    (h : Inst (.const c us) s k out) : out = .const c us := by
  cases h with
  | inst_skip => rfl

theorem appsConst {f : Expr} {xs : List Expr} {c : Nat} {us : List Level}
    (h : apps f xs = .const c us) : xs = [] ∧ f = .const c us := by
  induction xs generalizing f with
  | nil => exact ⟨rfl,h⟩
  | cons x xs ih => cases (ih (f := .app f x) h).2

/-- A constant cursor either opens nothing or, outside raw mode, would have
to reduce to a Pi. -/
theorem opensConst {ann : Nat → Option Nat} {Γ : Context} {raw : Bool} {p c : Nat} {us : List Level}
    {xs ds : List Expr} {z : Expr} (h : Opens ann Γ raw p (.const c us) xs ds z)
    (stuck : ∀ out, ¬ Core.Red Γ.1 Γ.2 (.const c us) out) :
    xs = [] ∧ ds = [] ∧ z = .const c us := by
  cases h with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | pi head =>
    rcases head with h | ⟨_,red⟩
    · cases h
    · exact (stuck _ red).elim

theorem opensSort {ann : Nat → Option Nat} {Γ : Context} {raw : Bool} {p : Nat} {l : Level}
    {xs ds : List Expr} {z : Expr} (h : Opens ann Γ raw p (.sort l) xs ds z) :
    xs = [] ∧ ds = [] ∧ z = .sort l := by
  cases h with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | pi head =>
    rcases head with h | ⟨_,red⟩
    · cases h
    · exact (Core.Examples.Inversion.noSort red).elim

/-- The raw constructor telescope of `C → C`. -/
theorem opensConstRaw {ann : Nat → Option Nat} {Γ : Context} {p c : Nat} {us : List Level}
    {xs ds : List Expr} {z : Expr} (h : Opens ann Γ true p (.const c us) xs ds z) :
    xs = [] ∧ ds = [] ∧ z = .const c us := by
  cases h with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | pi head =>
    rcases head with h | ⟨bad,_⟩
    · cases h
    · cases bad

theorem opensArrow {ann : Nat → Option Nat} {Γ : Context} {c : Nat} {xs ds : List Expr} {z : Expr}
    (h : Opens ann Γ true 0 (.pi (.const c []) (.const c [])) xs ds z) (ends : z.isPi = false) :
    ∃ d, xs = [.fvar d (.const c [])] ∧ ds = [.const c []] ∧ z = .const c [] := by
  cases h with
  | nil => cases ends
  | pi head stripped _ _ _ _ _ inst tail =>
    rcases head with h | ⟨bad,_⟩
    · cases h
      rw [stripsConst (stripped rfl)] at inst ⊢
      rw [instConst inst] at tail
      obtain ⟨rfl,rfl,rfl⟩ := opensConstRaw tail
      exact ⟨_,rfl,rfl,rfl⟩
    · cases bad

/-- A constant occurs in a block list containing itself. -/
theorem occursSelf {c : Nat} {us vs : List Level} (h : Occurs (.const c us) [.const c vs] false) : False := by
  cases h with
  | occurs_leaf _ _ leaf => cases leaf
  | occurs_const _ _ _ _ member =>
    generalize e : [Expr.const c vs] = block at member
    generalize f : false = flag at member
    cases member with
    | ind_member_nil => simp at e
    | ind_member_snoc entry us p b _ =>
      cases p with
      | nil =>
        simp at e
        obtain ⟨rfl,_⟩ := e
        simp at f
      | cons q p => simp at e

theorem LocalsAfter.snoc {p : List Expr} {x : Expr} {d : Nat} (h : LocalsAfter (p ++ [x]) d) :
    ∃ depth a, x = .fvar depth a ∧ arrayFvb p ≤ depth ∧ d ≤ depth ∧ LocalsAfter p d := by
  generalize e : p ++ [x] = xs at h
  cases h with
  | locals_after_nil => simp at e
  | locals_after_snoc q a _ depth ordered lower prev =>
    obtain ⟨rfl,last⟩ := List.append_inj' e (by rfl)
    simp only [List.cons.injEq,and_true] at last
    subst last
    exact ⟨depth,a,rfl,ordered,lower,prev⟩

theorem RecursiveFields.noFields {ann : Nat → Option Nat} {ΓF : Context} {b : Block} {m : Member}
    {params : List Expr} {minDepth : Nat} {motive recApplied : Expr} {ds hs cs ws rs : List Expr} {flag : Bool}
    (h : RecursiveFields ann ΓF b m params minDepth motive recApplied [] ds hs cs ws rs flag) :
    hs = [] ∧ cs = [] := by
  generalize e : ([] : List Expr) = fs at h
  cases h <;> first | exact ⟨rfl,rfl⟩ | simp at e

/-- The single field of `C → C` is a recursive field with the plain
hypothesis and call. -/
theorem RecursiveFields.arrow {ann : Nat → Option Nat} {ΓF : Context} {b : Block} {m : Member}
    {minDepth : Nat} {motive recApplied x : Expr} {c : Nat} {hs cs ws rs : List Expr} {flag : Bool}
    (family : recursiveFamily b m = .const c [])
    (stuck : ∀ out, ¬ Core.Red ΓF.1 ΓF.2 (.const c []) out)
    (h : RecursiveFields ann ΓF b m [] minDepth motive recApplied [x] [.const c []] hs cs ws rs flag) :
    ∃ hd, hs = [.fvar hd (.app motive x)] ∧ cs = [.app recApplied x] := by
  generalize ef : [x] = fs at h
  generalize ed : [Expr.const c []] = ds at h
  have reduces {t : Expr} (r : Reduces ΓF (.const c []) t) : t = .const c [] := by
    rcases r with r | r
    · exact r.symm
    · exact (stuck _ r).elim
  cases h with
  | nil => simp at ef
  | plain fields domains hyps calls walked recursiveFields x' domain _ _ absent =>
    rcases List.append_eq_singleton_iff.mp ed.symm with ⟨_,h⟩ | ⟨_,h⟩
    · simp only [List.cons.injEq,and_true] at h
      subst h
      rw [family] at absent
      exact (occursSelf absent).elim
    · simp at h
  | erased fields domains hyps calls walked recursiveFields args argumentDomains x' domain terminal cursor _ _ view absent =>
    rcases List.append_eq_singleton_iff.mp ed.symm with ⟨_,h⟩ | ⟨_,h⟩
    · simp only [List.cons.injEq,and_true] at h
      subst h
      obtain ⟨_,_,rfl⟩ := opensConst view.opens stuck
      rw [reduces view.reduces,family] at absent
      exact (occursSelf absent).elim
    · simp at h
  | recursive fields domains hyps calls walked recursiveFields args argumentDomains indices
      x' domain terminal cursor hypType call hypDepth _ step view target _ hyp recur =>
    rcases List.append_eq_singleton_iff.mp ed.symm with ⟨rfl,h⟩ | ⟨_,h⟩
    · simp only [List.cons.injEq,and_true] at h
      subst h
      rcases List.append_eq_singleton_iff.mp ef.symm with ⟨rfl,h⟩ | ⟨_,h⟩
      · simp only [List.cons.injEq,and_true] at h
        subst h
        obtain ⟨rfl,rfl⟩ := RecursiveFields.noFields step
        obtain ⟨rfl,_,rfl⟩ := opensConst view.opens stuck
        rw [reduces view.reduces,family,List.nil_append] at target
        obtain ⟨rfl,_⟩ := appsConst target.symm
        rw [ClosePi.raw hyp,CloseLam.raw recur]
        exact ⟨hypDepth,rfl,rfl⟩
      · simp at h
    · simp at h

end VLean.TermAdmission.NaturalGeneral
