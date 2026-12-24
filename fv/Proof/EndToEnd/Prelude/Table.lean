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

noncomputable def find (d : Nat) (t : Tree (List α)) : List α :=
  Tree.rec (motive := fun _ => List α) []
    (fun _ k v _ l r => pick Nat.beq d k then v else pick Nat.blt d k then l else r) t

def All (P : Nat → α → Prop) : Tree (List α) → Prop
  | leaf => True
  | node l k v r => All P l ∧ (∀ x ∈ v, P k x) ∧ All P r

theorem All.find {P : Nat → α → Prop} {d : Nat} : ∀ {t : Tree (List α)}, t.All P → ∀ x ∈ t.find d, P d x
  | leaf, _, _, mem => by cases mem
  | node l k v r, ⟨hl, hv, hr⟩, x, mem => by
    change x ∈ (pick Nat.beq d k then v else pick Nat.blt d k then l.find d else r.find d) at mem
    simp only [pick_eq] at mem
    split at mem
    · next here => exact Nat.eq_of_beq_eq_true here ▸ hv x mem
    · split at mem
      · exact hl.find x mem
      · exact hr.find x mem

end Tree

/-- The first entry for a key. -/
noncomputable def lookup (e : Expr) (t : List (Expr × Expr)) : Option Expr :=
  List.rec (motive := fun _ => Option Expr) .none (fun x _ rest => pick same e x.1 then some x.2 else rest) t

theorem lookup_mem {e r : Expr} : ∀ {t : List (Expr × Expr)}, lookup e t = some r → (e, r) ∈ t
  | [], h => nomatch h
  | (k, x) :: t, h => by
    change (pick same e k then some x else lookup e t) = some r at h
    rw [pick_eq] at h
    split at h
    · next hit =>
      cases h
      cases same_iff.mp hit
      exact .head _
    · exact .tail _ (lookup_mem h)

/-- As `lookup`, for the two sides of a conversion. -/
noncomputable def lookup₂ (a b : Expr) (t : List (Expr × Expr × Bool)) : Option Bool :=
  List.rec (motive := fun _ => Option Bool) .none
    (fun x _ rest => pick same a x.1 then pick same b x.2.1 then some x.2.2 else rest else rest) t

theorem lookup₂_mem {a b : Expr} {r : Bool} :
    ∀ {t : List (Expr × Expr × Bool)}, lookup₂ a b t = some r → (a, b, r) ∈ t
  | [], h => nomatch h
  | (k, l, x) :: t, h => by
    change (pick same a k then pick same b l then some x else lookup₂ a b t else lookup₂ a b t) = some r at h
    simp only [pick_eq] at h
    split at h
    · next ha =>
      split at h
      · next hb =>
        cases h
        cases same_iff.mp ha
        cases same_iff.mp hb
        exact .head _
      · exact .tail _ (lookup₂_mem h)
    · exact .tail _ (lookup₂_mem h)

/-- One answered call. A head normal form records its cheap-projection flag. -/
inductive Fact where
  | core (c : Bool) (d : Nat) (e r : Expr)
  | whnf (d : Nat) (e r : Expr)
  | infer (d : Nat) (e r : Expr)
  | inferIO (d : Nat) (e r : Expr)
  | defeq (d : Nat) (a b : Expr) (r : Bool)

/-- The answer is the knot's, outside the eager mode. -/
def Fact.Holds (env : Env) : Fact → Prop
  | .core c d e r => (pureFns .verified false env).whnfCore c d e = .ok r
  | .whnf d e r => (pureFns .verified false env).whnf d e = .ok r
  | .infer d e r => (pureFns .verified false env).infer d e = .ok r
  | .inferIO d e r => (pureFns .verified false env).inferIO d e = .ok r
  | .defeq d a b r => (pureFns .verified false env).defeq d a b = .ok r

/-- Facts by entry point and depth. The head normal forms are split by
their flag. -/
structure Table where
  cheap : Tree (List (Expr × Expr))
  core : Tree (List (Expr × Expr))
  whnf : Tree (List (Expr × Expr))
  infer : Tree (List (Expr × Expr))
  inferIO : Tree (List (Expr × Expr))
  defeq : Tree (List (Expr × Expr × Bool))

/-- No facts. -/
def Table.empty : Table := ⟨.leaf, .leaf, .leaf, .leaf, .leaf, .leaf⟩

structure Table.Holds (env : Env) (t : Table) : Prop where
  cheap : t.cheap.All fun d x => (Fact.core true d x.1 x.2).Holds env
  core : t.core.All fun d x => (Fact.core false d x.1 x.2).Holds env
  whnf : t.whnf.All fun d x => (Fact.whnf d x.1 x.2).Holds env
  infer : t.infer.All fun d x => (Fact.infer d x.1 x.2).Holds env
  inferIO : t.inferIO.All fun d x => (Fact.inferIO d x.1 x.2).Holds env
  defeq : t.defeq.All fun d x => (Fact.defeq d x.1 x.2.1 x.2.2).Holds env

theorem Tree.all_leaf {α : Type} {P : Nat → α → Prop} : (Tree.leaf : Tree (List α)).All P := trivial

theorem Tree.all_node {α : Type} {P : Nat → α → Prop} {l r : Tree (List α)} {k : Nat} {v : List α}
    (hl : l.All P) (hv : ∀ x ∈ v, P k x) (hr : r.All P) : (Tree.node l k v r).All P := ⟨hl, hv, hr⟩

theorem all_nil {α : Type} {P : α → Prop} : ∀ x ∈ ([] : List α), P x := fun _ mem => nomatch mem

theorem all_cons {α : Type} {P : α → Prop} {a : α} {t : List α} (h : P a) (ht : ∀ x ∈ t, P x) :
    ∀ x ∈ a :: t, P x
  | _, .head _ => h
  | _, .tail _ mem => ht _ mem

theorem Table.empty_holds (env : Env) : Table.empty.Holds env :=
  ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

/-- The table's answer, or `run`'s. -/
def orRun {α : Type} (x : Option α) (run : CheckM α) : CheckM α :=
  match x with
  | some a => .ok a
  | .none => run

/-- `r` behind the table. Eager calls bypass it. -/
noncomputable def answer (t : Table) (r : Bool → CoreFns) (eager : Bool) : CoreFns :=
  bif eager then r true else {
    whnfCore := fun c d e => orRun (lookup e ((pick c then t.cheap else t.core).find d)) ((r false).whnfCore c d e)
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
    exact ⟨fun c d e => orRun_below (fun _ hit => match c with
        | true => ht.cheap.find _ (lookup_mem hit)
        | false => ht.core.find _ (lookup_mem hit)) (h₁ c d e),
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

/-- Whether a run ends in an answer that passes the test. -/
def answers {α : Type} (x : CheckM α) (test : α → Bool) : Bool :=
  match x with
  | .ok a => test a
  | .error _ => false

theorem eq_of_answers {α : Type} {x : CheckM α} {test : α → Bool} {r : α}
    (sound : ∀ {a}, test a = true → a = r) (h : answers x test = true) : x = .ok r := by
  cases x with
  | ok a => exact congrArg _ (sound h)
  | error _ => cases h

/-- Runs the knot behind the table on the fact's call. -/
noncomputable def Fact.check (env : Env) (t : Table) : Fact → Bool
  | .core c d e r => answers ((tabled env t rounds false).whnfCore c d e) (same · r)
  | .whnf d e r => answers ((tabled env t rounds false).whnf d e) (same · r)
  | .infer d e r => answers ((tabled env t rounds false).infer d e) (same · r)
  | .inferIO d e r => answers ((tabled env t rounds false).inferIO d e) (same · r)
  | .defeq d a b r => answers ((tabled env t rounds false).defeq d a b) (Bool.beq · r)

theorem Fact.holds {env : Env} {t : Table} (ht : t.Holds env) {f : Fact}
    (h : f.check env t = true) : f.Holds env := by
  have below := tabled_below ht rounds false
  cases f with
  | core c d e r => exact ok_of_below (below.1 c d e) (eq_of_answers same_iff.mp h)
  | whnf d e r => exact ok_of_below (below.2.1 d e) (eq_of_answers same_iff.mp h)
  | infer d e r => exact ok_of_below (below.2.2.1 d e) (eq_of_answers same_iff.mp h)
  | inferIO d e r => exact ok_of_below (below.2.2.2.2.2 d e) (eq_of_answers same_iff.mp h)
  | defeq d a b r => exact ok_of_below (below.2.2.2.1 d a b) (eq_of_answers eq_of_beq h)

end VLean.EndToEnd.Prelude
