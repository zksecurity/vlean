import Proof.Families.RecursorArguments

set_option autoImplicit false
namespace VLean.AdmissionSoundness
open VLean.Core VLean.CoreSoundness ConLeche.Sem ConLeche.SetModel ConLeche.SetTheory ConLeche.SetTheory.Tower

inductive OpensLambdas : List ConLeche.Expr → ConLeche.Expr → ConLeche.Expr → Prop
  | nil (e) : OpensLambdas [] e e
  | cons {xs B z A d} (tail : OpensLambdas xs (B.instantiate1 (.fvar d A)) z) :
      OpensLambdas (.fvar d A :: xs) (.lam A B) z

private theorem OpensLambdas.append {xs ys a b t} (h : OpensLambdas xs a b) (g : OpensLambdas ys b t) :
    OpensLambdas (xs ++ ys) a t := by
  induction h with
  | nil => exact g
  | cons _ ih => exact .cons (ih g)

theorem openRuleBinders {e xs out} (h : CloseLam Abs e xs out) (n : Names) :
    OpensLambdas (xs.map (term n id)) (term n id out) (term n id e) := by
  induction h with
  | close_lam_nil => exact .nil _
  | close_lam_snoc e A b out d p _ read _ closed _ ih =>
    rw [List.map_append]; apply ih.append; apply OpensLambdas.cons
    change OpensLambdas [] ((term n id b).instantiate1 (.fvar d (term n id A))) (term n id e)
    rw [show (term n id b).instantiate1 (.fvar d (term n id A)) =
      term n id e from reopenAbs n id read _ rfl (Nat.le_of_eq closed)]
    exact .nil _

theorem OpensLambdas.splitAt {xs ys : List ConLeche.Expr} {t u} (h : OpensLambdas (xs ++ ys) t u) :
    ∃ middle, OpensLambdas xs t middle ∧ OpensLambdas ys middle u := by
  induction xs generalizing t with
  | nil => exact ⟨t,.nil _,h⟩
  | cons x xs ih =>
    cases h with
    | cons h => obtain ⟨_,first,last⟩ := ih h; exact ⟨_,.cons first,last⟩

def binderKey : ConLeche.Expr → Nat
  | .fvar d _ => d
  | _ => 0

def OrderedFrom (lo : Nat) (xs : List ConLeche.Expr) :=
  (xs.map binderKey).Pairwise (· < ·) ∧ ∀ x ∈ xs, lo ≤ binderKey x

theorem orderedFrom {lo xs} (ord : OrderedBinders xs) (bound : ∀ x ∈ xs, lo ≤ localDepth x) (n : Names) :
    OrderedFrom lo (xs.map (term n id)) := by
  have one (x) (hx : x ∈ xs) : binderKey (term n id x) = localDepth x := by
    conv => lhs; arg 1; arg 3; rw [ord.locals x hx]
    rfl
  refine ⟨?_,?_⟩
  · rw [List.map_map,show xs.map (binderKey ∘ term n id) = xs.map localDepth from List.map_congr_left one]
    exact ord.increasing
  · intro x hx; obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx; exact (one y hy).symm ▸ bound y hy

variable {V : Type _} [ConLeche.SetTheory V] {M : ConLeche.Name → List Nat → V} {φ : ConLeche.Name → Nat}

def BinderMembers (σ ρ : Nat → V) (xs : List ConLeche.Expr) :=
  ∀ d A, ConLeche.Expr.fvar d A ∈ xs → σ d ∈ˢ eval M φ σ ρ A

theorem OpensLambdas.scoped {xs t u hi} (h : OpensLambdas xs t u)
    (base : t.fvarsBelow hi) (bound : ∀ x ∈ xs, binderKey x < hi) : u.fvarsBelow hi := by
  induction h with
  | nil => exact base
  | @cons xs B u A d _ ih =>
    exact ih (ConLeche.Expr.fvarsBelow_instantiate1_gen (a := .fvar d A) (bound _ List.mem_cons_self) 0 base.2)
      (fun x hx => bound x (List.mem_cons_of_mem _ hx))

theorem OpensAs.domainsBelow {xs t u hi} (h : OpensAs xs t u)
    (base : t.fvarsBelow hi) (bound : ∀ x ∈ xs, binderKey x < hi) :
    ∀ d A, .fvar d A ∈ xs → ConLeche.Expr.fvarsBelow hi A := by
  induction h with
  | nil => simp
  | @cons xs B u A d _ ih =>
    intro i X hit
    rcases List.mem_cons.mp hit with eq | later
    · cases eq; exact base.1
    · exact ih (ConLeche.Expr.fvarsBelow_instantiate1_gen (a := .fvar d A) (bound _ List.mem_cons_self) 0 base.2)
        (fun x hx => bound x (List.mem_cons_of_mem _ hx)) i X later

/-- A matching Pi telescope supplies each lambda domain's formation as
soon as its preceding arguments fit. This includes empty domains. -/
theorem OpensLambdas.wellDenoted {xs t u a b} (hlam : OpensLambdas xs t u) (hpi : OpensAs xs a b)
    {lo : Nat} (ord : OrderedFrom lo xs) (bl : t.fvarsBelow lo) (bp : a.fvarsBelow lo)
    (σ ρ : Nat → V) (typed : WellDenoted M φ σ ρ a)
    (last : ∀ τ, (∀ k, k < lo → τ k = σ k) → BinderMembers (M := M) (φ := φ) τ ρ xs → WellDenoted M φ τ ρ u) :
    WellDenoted M φ σ ρ t := by
  induction hlam generalizing a lo σ with
  | nil => exact last σ (fun _ _ => rfl) (by intro _ _ impossible; contradiction)
  | @cons xs B u A d _ ih =>
    cases hpi with
    | @cons _ C _ _ _ piTail =>
      obtain ⟨wa,ta,wb,_⟩ := (WD_forallE M φ σ ρ _ _).mp typed
      have low : lo ≤ d := ord.2 _ List.mem_cons_self
      have tail : OrderedFrom (d+1) xs := ⟨(List.pairwise_cons.mp ord.1).2,
        fun x hx => (List.pairwise_cons.mp ord.1).1 _ (List.mem_map_of_mem hx)⟩
      have bl' := ConLeche.Expr.fvarsBelow_mono low bl
      have bp' := ConLeche.Expr.fvarsBelow_mono low bp
      apply (WD_lam M φ σ ρ A B).mpr
      refine ⟨wa,ta,fun v hv => (WD_open (ty := A) bl'.2 v ρ).mp ?_⟩
      apply ih piTail tail (ConLeche.Expr.fvarsBelow_instantiate1 0 bl'.2)
        (ConLeche.Expr.fvarsBelow_instantiate1 0 bp'.2) (setF σ d v) ((WD_open bp'.2 v ρ).mpr (wb v hv))
      intro τ earlier later
      have prior (i) (hi : i < d) : τ i = σ i := (earlier i (by omega)).trans (by simp [setF,Nat.ne_of_lt hi])
      apply last τ (fun i hi => prior i (by omega))
      intro i X mem
      rcases List.mem_cons.mp mem with eq | rest
      · cases eq
        rw [earlier d (Nat.lt_succ_self _),show setF σ d v d = v by simp [setF],
          eval_congr_σ prior ρ bp'.1]; exact hv
      · exact later i X rest

/-- Applying the stored lambdas at the values of their annotated variables
returns the opened RHS. At a well-denoted RHS its entire application is legal. -/
theorem OpensLambdas.beta {xs t u} (hlam : OpensLambdas xs t u) (σ ρ : Nat → V)
    (values : BinderMembers (M := M) (φ := φ) σ ρ xs) (typed : WellDenoted M φ σ ρ t) :
    appList (eval M φ σ ρ t) (xs.map (eval M φ σ ρ)) = eval M φ σ ρ u ∧
      SpineOk (eval M φ σ ρ t) (xs.map (eval M φ σ ρ)) := by
  induction hlam with
  | nil => exact ⟨rfl,trivial⟩
  | @cons xs B u A d h ih =>
    obtain ⟨_,isTy,body⟩ := (WD_lam M φ σ ρ A B).mp typed
    have inDom := values d A List.mem_cons_self
    have wd := (WD_inst0 (M := M) (φ := φ) (σ := σ) (v := .fvar d A) rfl B trivial).mpr (body _ inDom)
    obtain ⟨val,sp⟩ := ih (fun i X mem => values i X (List.mem_cons_of_mem _ mem)) wd
    rw [eval_inst0 (v := .fvar d A) rfl] at val sp
    change appList (app (lamV _ _) (σ d)) _ = _ ∧ AppliesTo (lamV _ _) (σ d) ∧ SpineOk (app (lamV _ _) (σ d)) _
    rw [app_lamV inDom]
    exact ⟨val,appliesTo_lamV isTy inDom,sp⟩

end VLean.AdmissionSoundness
