import Proof.Families.Close

set_option autoImplicit false
namespace VLean.Core.Families
open CoreSoundness VLean.TermAdmission

private def closeNamedLambdas (binders : List ConLeche.Expr) (body : ConLeche.Expr) : ConLeche.Expr :=
  binders.foldr (fun x rest => match x with
    | .fvar d a => .lam a (rest.abstract1 d 0)
    | _ => rest) body

private theorem closeLamEq {e out : Expr} {xs : List Expr}
    (close : CloseLam Abs e xs out) (n : Names) (index : Nat → Nat) (injective : Function.Injective index) :
    term n index out = closeNamedLambdas (xs.map (term n index)) (term n index e) := by
  induction close with
  | close_lam_nil => rfl
  | close_lam_snoc e A body out d pre bound ab _ _ _ ih =>
    rw [ih]
    simp only [closeNamedLambdas,List.map_append,List.map_singleton,List.foldr_append,List.foldr_cons,List.foldr_nil,term]
    rw [abstractMapped n ab index bound (fun _ lt eq => (Nat.ne_of_lt lt) (injective eq))]

private theorem closedLocals (n : Names) (r : Nat → Nat) (e : Expr) (closed : e.fvb = 0) :
    term n r e = term n id e := by
  induction e <;> simp_all [term,Expr.fvb]

/-- Changing the fresh depths chosen by an opening preserves the closed
equation when the binder positions and translated body coincide. -/
theorem closeLamUnique {e f out out' : Expr} {xs ys : List Expr} {n n' : Names} {r r' : Nat → Nat}
    (injective : Function.Injective r) (injective' : Function.Injective r')
    (left : CloseLam Abs e xs out) (right : CloseLam Abs f ys out')
    (body : term n r e = term n' r' f)
    (binders : xs.map (term n r) = ys.map (term n' r'))
    (closed : out.fvb = 0) (closed' : out'.fvb = 0) :
    term n id out = term n' id out' := by
  rw [← closedLocals n r out closed,← closedLocals n' r' out' closed',closeLamEq left n r injective,
    closeLamEq right n' r' injective',binders,body]

private def closeNamedPis (binders : List ConLeche.Expr) (body : ConLeche.Expr) : ConLeche.Expr :=
  binders.foldr (fun x rest => match x with
    | .fvar d a => .forallE a (rest.abstract1 d 0)
    | _ => rest) body

private theorem closePiNamed (n : Names) (r : Nat → Nat) (xs : List Expr) (body : ConLeche.Expr) :
    closePiAt n r xs body = closeNamedPis (xs.map (term n r)) body := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases x <;> simp [closePiAt,closeNamedPis,term] at ih ⊢ <;> rw [ih]

theorem closePiMappedUnique {e f out out' : Expr} {xs ys : List Expr}
    {n n' : Names} {r r' : Nat → Nat}
    (injective : Function.Injective r) (injective' : Function.Injective r')
    (left : ClosePi Abs e xs out) (right : ClosePi Abs f ys out')
    (body : term n r e = term n' r' f)
    (binders : xs.map (term n r) = ys.map (term n' r')) :
    term n r out = term n' r' out' := by
  rw [closePiEq (fun _ _ _ _ _ => id) left n r injective,
    closePiEq (fun _ _ _ _ _ => id) right n' r' injective',closePiNamed,closePiNamed,binders,body]

theorem closePiUnique {e f out out' : Expr} {xs ys : List Expr} {n n' : Names} {r r' : Nat → Nat}
    (injective : Function.Injective r) (injective' : Function.Injective r')
    (left : ClosePi Abs e xs out) (right : ClosePi Abs f ys out')
    (body : term n r e = term n' r' f)
    (binders : xs.map (term n r) = ys.map (term n' r'))
    (closed : out.fvb = 0) (closed' : out'.fvb = 0) :
    term n id out = term n' id out' := by
  rw [← closedLocals n r out closed,← closedLocals n' r' out' closed',
    closePiEq (fun _ _ _ _ _ => id) left n r injective,closePiEq (fun _ _ _ _ _ => id) right n' r' injective',
    closePiNamed,closePiNamed,binders,body]

end VLean.Core.Families
