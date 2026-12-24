import Proof.EndToEnd.Prelude.Knot

/-! Answer tables for the fuelled knot. The checker's caches are not part of
its specification, so evaluating the specification repeats work. A table of
already proved answers takes the caches' place: the knot consults it before
running a body, and each entry is an equation about the real knot. -/

set_option autoImplicit false
namespace VLean.EndToEnd.Prelude
open ConLeche Lean.Order

/-- A search tree keyed by binder depth. -/
inductive Tree (α : Type) where
  | leaf
  | node (l : Tree α) (k : Nat) (v : α) (r : Tree α)

namespace Tree
variable {α : Type}

def find (d : Nat) : Tree (List α) → List α
  | leaf => []
  | node l k v r => bif Nat.beq d k then v else bif Nat.blt d k then find d l else find d r

def All (P : Nat → α → Prop) : Tree (List α) → Prop
  | leaf => True
  | node l k v r => All P l ∧ (∀ x ∈ v, P k x) ∧ All P r

theorem All.find {P : Nat → α → Prop} {d : Nat} : ∀ {t : Tree (List α)}, t.All P → ∀ x ∈ t.find d, P d x
  | leaf, _, _, mem => by cases mem
  | node l k v r, ⟨hl, hv, hr⟩, x, mem => by
    unfold Tree.find at mem
    cases here : Nat.beq d k with
    | true =>
      rw [here, Bool.cond_true] at mem
      exact Nat.eq_of_beq_eq_true here ▸ hv x mem
    | false =>
      rw [here, Bool.cond_false] at mem
      cases left : Nat.blt d k <;> simp only [left, Bool.cond_true, Bool.cond_false] at mem
      · exact hr.find x mem
      · exact hl.find x mem

end Tree

/-- The first entry for a key. -/
def lookup (e : Expr) : List (Expr × Expr) → Option Expr
  | [] => .none
  | (k, r) :: t => bif decide (e = k) then some r else lookup e t

theorem lookup_mem {e r : Expr} : ∀ {t : List (Expr × Expr)}, lookup e t = some r → (e, r) ∈ t
  | [], h => by cases h
  | (k, x) :: t, h => by
    unfold lookup at h
    cases same : decide (e = k) with
    | true =>
      rw [same, Bool.cond_true] at h
      cases h
      cases of_decide_eq_true same
      exact .head _
    | false =>
      rw [same, Bool.cond_false] at h
      exact .tail _ (lookup_mem h)

/-- As `lookup`, for the two sides of a conversion. -/
def lookup₂ (a b : Expr) : List (Expr × Expr × Bool) → Option Bool
  | [] => .none
  | (k, l, r) :: t => bif decide (a = k) && decide (b = l) then some r else lookup₂ a b t

theorem lookup₂_mem {a b : Expr} {r : Bool} :
    ∀ {t : List (Expr × Expr × Bool)}, lookup₂ a b t = some r → (a, b, r) ∈ t
  | [], h => by cases h
  | (k, l, x) :: t, h => by
    unfold lookup₂ at h
    cases same : decide (a = k) && decide (b = l) with
    | true =>
      rw [same, Bool.cond_true] at h
      cases h
      obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp same
      cases of_decide_eq_true ha
      cases of_decide_eq_true hb
      exact .head _
    | false =>
      rw [same, Bool.cond_false] at h
      exact .tail _ (lookup₂_mem h)

/-- Answers of each entry point outside the eager mode. The head normal
forms are split by the cheap-projection flag. -/
structure Table where
  core : Bool → Tree (List (Expr × Expr))
  whnf : Tree (List (Expr × Expr))
  infer : Tree (List (Expr × Expr))
  inferIO : Tree (List (Expr × Expr))
  defeq : Tree (List (Expr × Expr × Bool))

/-- No answers. -/
def Table.empty : Table := ⟨fun _ => .leaf, .leaf, .leaf, .leaf, .leaf⟩

/-- Every answer is the knot's. -/
structure Table.Holds (env : Env) (t : Table) : Prop where
  core : ∀ c, (t.core c).All fun d x => (pureFns .verified false env).whnfCore c d x.1 = .ok x.2
  whnf : t.whnf.All fun d x => (pureFns .verified false env).whnf d x.1 = .ok x.2
  infer : t.infer.All fun d x => (pureFns .verified false env).infer d x.1 = .ok x.2
  inferIO : t.inferIO.All fun d x => (pureFns .verified false env).inferIO d x.1 = .ok x.2
  defeq : t.defeq.All fun d x => (pureFns .verified false env).defeq d x.1 x.2.1 = .ok x.2.2

theorem Table.empty_holds (env : Env) : Table.empty.Holds env :=
  ⟨fun _ => trivial, trivial, trivial, trivial, trivial⟩

/-- The table's answer, or `run`'s. -/
def orRun {α : Type} (x : Option α) (run : CheckM α) : CheckM α :=
  match x with
  | some a => .ok a
  | .none => run

/-- `r` behind the table. Eager calls bypass it. -/
def answer (t : Table) (r : Bool → CoreFns) (eager : Bool) : CoreFns :=
  bif eager then r true else {
    whnfCore := fun c d e => orRun (lookup e ((t.core c).find d)) ((r false).whnfCore c d e)
    whnf := fun d e => orRun (lookup e (t.whnf.find d)) ((r false).whnf d e)
    infer := fun d e => orRun (lookup e (t.infer.find d)) ((r false).infer d e)
    defeq := fun d a b => orRun (lookup₂ a b (t.defeq.find d)) ((r false).defeq d a b)
    defeqE := (r false).defeqE
    inferIO := fun d e => orRun (lookup e (t.inferIO.find d)) ((r false).inferIO d e) }

private theorem orRun_below {α : Type} {x : Option α} {run y : CheckM α}
    (hit : ∀ a, x = some a → y = .ok a) (miss : run ⊑ y) : orRun x run ⊑ y := by
  cases x with
  | none => exact miss
  | some a => rw [hit a rfl]; exact FlatOrder.rel.refl

theorem answer_below {env : Env} {t : Table} {r : Bool → CoreFns} (ht : t.Holds env)
    (h : Below env r) : Below env (answer t r) := by
  intro eager
  cases eager with
  | true => exact h true
  | false =>
    obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := h false
    exact ⟨fun c d e => orRun_below (fun _ hit => (ht.core c).find _ (lookup_mem hit)) (h₁ c d e),
      fun d e => orRun_below (fun _ hit => ht.whnf.find _ (lookup_mem hit)) (h₂ d e),
      fun d e => orRun_below (fun _ hit => ht.infer.find _ (lookup_mem hit)) (h₃ d e),
      fun d a b => orRun_below (fun _ hit => ht.defeq.find _ (lookup₂_mem hit)) (h₄ d a b), h₅,
      fun d e => orRun_below (fun _ hit => ht.inferIO.find _ (lookup_mem hit)) (h₆ d e)⟩

/-- The knot on fuel, each round behind the table. -/
noncomputable def tabled (env : Env) (t : Table) : Nat → Bool → CoreFns
  | 0 => fun _ => none
  | n + 1 => answer t (step env (tabled env t n))

theorem tabled_below {env : Env} {t : Table} (ht : t.Holds env) : ∀ n, Below env (tabled env t n)
  | 0 => fun _ => none_below _
  | n + 1 => answer_below ht (step_below (tabled_below ht n))

/-- More rounds than any check here needs. The kernel only unfolds the
rounds a check reaches. -/
def rounds : Nat := 1000000

/-- One answered call. -/
inductive Fact where
  | core (c : Bool) (d : Nat) (e r : Expr)
  | whnf (d : Nat) (e r : Expr)
  | infer (d : Nat) (e r : Expr)
  | inferIO (d : Nat) (e r : Expr)
  | defeq (d : Nat) (a b : Expr) (r : Bool)

def Fact.Holds (env : Env) : Fact → Prop
  | .core c d e r => (pureFns .verified false env).whnfCore c d e = .ok r
  | .whnf d e r => (pureFns .verified false env).whnf d e = .ok r
  | .infer d e r => (pureFns .verified false env).infer d e = .ok r
  | .inferIO d e r => (pureFns .verified false env).inferIO d e = .ok r
  | .defeq d a b r => (pureFns .verified false env).defeq d a b = .ok r

/-- Whether a run ends in the given answer. -/
def answers {α : Type} [DecidableEq α] (x : CheckM α) (r : α) : Bool :=
  match x with
  | .ok a => decide (a = r)
  | .error _ => false

theorem eq_of_answers {α : Type} [DecidableEq α] {x : CheckM α} {r : α} (h : answers x r = true) :
    x = .ok r := by
  cases x with
  | ok a => exact congrArg _ (of_decide_eq_true h)
  | error _ => cases h

/-- Runs the knot behind the table on the fact's call. -/
noncomputable def Fact.check (env : Env) (t : Table) : Fact → Bool
  | .core c d e r => answers ((tabled env t rounds false).whnfCore c d e) r
  | .whnf d e r => answers ((tabled env t rounds false).whnf d e) r
  | .infer d e r => answers ((tabled env t rounds false).infer d e) r
  | .inferIO d e r => answers ((tabled env t rounds false).inferIO d e) r
  | .defeq d a b r => answers ((tabled env t rounds false).defeq d a b) r

theorem Fact.holds {env : Env} {t : Table} (ht : t.Holds env) {f : Fact}
    (h : f.check env t = true) : f.Holds env := by
  have below := tabled_below ht rounds false
  cases f with
  | core c d e r => exact ok_of_below (below.1 c d e) (eq_of_answers h)
  | whnf d e r => exact ok_of_below (below.2.1 d e) (eq_of_answers h)
  | infer d e r => exact ok_of_below (below.2.2.1 d e) (eq_of_answers h)
  | inferIO d e r => exact ok_of_below (below.2.2.2.2.2 d e) (eq_of_answers h)
  | defeq d a b r => exact ok_of_below (below.2.2.2.1 d a b) (eq_of_answers h)

end VLean.EndToEnd.Prelude
