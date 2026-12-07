/- Read source recursor types and equations as computations on named local
telescope shapes. The equations use the checked source closing relation. -/
import Proof.Families.RawConstructorReplay

set_option autoImplicit false
namespace VLean.Core.Families.NamedReplay
open CoreSoundness VLean.TermAdmission

def closePis (bs : List ConLeche.Expr) (body : ConLeche.Expr) : ConLeche.Expr :=
  bs.foldr (fun x rest => match x with
    | .fvar d a => .forallE a (rest.abstract1 d 0)
    | _ => rest) body

def closeLams (bs : List ConLeche.Expr) (body : ConLeche.Expr) : ConLeche.Expr :=
  bs.foldr (fun x rest => match x with
    | .fvar d a => .lam a (rest.abstract1 d 0)
    | _ => rest) body

theorem closePis_names (n : Names) (r : Nat → Nat) (xs : List Expr) (e : ConLeche.Expr) :
    closePiAt n r xs e = closePis (xs.map (term n r)) e := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases x <;> simp [closePiAt,closePis,term] at ih ⊢ <;> rw [ih]

theorem termClosePi {e out : Expr} {xs : List Expr} (close : ClosePi Abs e xs out)
    (n : Names) (r : Nat → Nat) (unique : Function.Injective r) :
    term n r out = closePis (xs.map (term n r)) (term n r e) :=
  (closePiEq (fun _ _ _ _ _ => id) close n r unique).trans (closePis_names n r xs _)

theorem termCloseLam {e out : Expr} {xs : List Expr} (close : CloseLam Abs e xs out)
    (n : Names) (r : Nat → Nat) (unique : Function.Injective r) :
    term n r out = closeLams (xs.map (term n r)) (term n r e) := by
  induction close with
  | close_lam_nil => rfl
  | close_lam_snoc e A body out d pre bound ab _ _ _ ih =>
    rw [ih]
    simp only [closeLams,List.map_append,List.map_singleton,List.foldr_append,List.foldr_cons,List.foldr_nil,term]
    rw [abstractMapped n ab r bound (fun _ lt eq => (Nat.ne_of_lt lt) (unique eq))]

theorem translateClosed (n : Names) (r : Nat → Nat) (e : Expr) (closed : e.fvb = 0) :
    term n id e = term n r e := by
  induction e <;> simp_all [term,Expr.fvb]

end VLean.Core.Families.NamedReplay

namespace VLean.Core.Families
open CoreSoundness VLean.TermAdmission NamedReplay

theorem IndexedFrame.readRecursorType {roles ann Γ b m} (a : IndexedFrame roles ann Γ b m)
    (n : Names) (r : Nat → Nat) (inj : Function.Injective r) (closed : m.recursor.type.fvb = 0) :
    let ns := declarationNames n b.recFormals
    (m.recursor.translate n b.recFormals).type =
      closePis ((a.prefixVars ++ a.indices ++ [a.major]).map (term ns r))
        (.app (ConLeche.Expr.mkAppN (term ns r a.motive) (a.indices.map (term ns r))) (term ns r a.major)) := by
  intro ns
  change term ns id m.recursor.type = _
  rw [translateClosed ns r _ closed,termClosePi a.recursor.typeShape ns r inj]
  simp only [IndexedFrame.prefixVars,IndexedFrame.motive,IndexedFrame.major,IndexedFrame.majorType,
    term,apps,RecursorProof.translateApps]

theorem IndexedConstructorSyntax.readEquation {ann b m c params pre motive minor}
    (a : IndexedConstructorSyntax ann b m c params pre motive minor)
    (n : Names) (r : Nat → Nat) (inj : Function.Injective r) (closed : c.rhs.fvb = 0) :
    let ns := declarationNames n b.recFormals
    term ns id c.rhs =
      closeLams ((pre ++ a.fields).map (term ns r))
        (ConLeche.Expr.mkAppN (term ns r minor) (a.fields.map (term ns r))) := by
  intro ns
  rw [translateClosed ns r _ closed,termCloseLam a.kind.equationBody ns r inj]
  exact congrArg _ (RecursorProof.translateApps ns r a.fields minor)

end VLean.Core.Families
