/- A theorem's address commits to its type, not its proof. For non-vacuity
histories, a separately named user axiom of the exact proposition can
supply the checked body. These are declarations of the object language.
An admitted history using them makes no standard-axiom or model claim. -/
import Proof.TermAdmission.NatAddWitnessCases

set_option autoImplicit false
namespace VLean.TermAdmission.WitnessTheoremProxy
open Core Core.Admission Core.Families
open Core.Recursive (baseFull)

def assumption (i : Nat) (key : ConLeche.Name) (arity : Nat) (type : Expr) : Point :=
  ⟨i,key,arity,type,.axiomDecl⟩

def proved (i : Nat) (key : ConLeche.Name) (arity : Nat) (type : Expr) (source : Nat) : Point :=
  ⟨i,key,arity,type,.theoremDecl (.const source (universes arity 0))⟩

theorem assumptionStep {Γ : Context} {i key arity type u}
    (fresh : Fresh Γ i) (closed : Closed arity type) (formed : HasSort Γ type u)
    {reserved : Point → Prop} (auth : reserved (assumption i key arity type)) :
    PointStep reserved Γ (assumption i key arity type) (publishPoint Γ (assumption i key arity type)) := by
  refine .admit fresh auth closed u formed ?_ ?_ <;> intros <;> contradiction

theorem theoremStep {Γ : Context} {i key arity type source u}
    (fresh : Fresh Γ i) (closed : Closed arity type) (formed : HasSort Γ type u)
    (proposition : u.isZero = true)
    (read : Γ.1.constType source arity type 0)
    (inst : LInstS type (universes arity 0) type)
    (bodyClosed : Closed arity (.const source (universes arity 0)))
    {reserved : Point → Prop} (auth : reserved (proved i key arity type source)) :
    PointStep reserved Γ (proved i key arity type source) (publishPoint Γ (proved i key arity type source)) := by
  refine .admit fresh auth closed u formed ?_ (fun _ _ => proposition)
  intro body h
  obtain rfl : .const source (universes arity 0) = body := Option.some.inj h
  exact ⟨bodyClosed,type,baseFull (.check_const _ _ 0 _ _ _
    (by simp [universes]) read inst ⟨rfl,closed.2.1⟩),.inl rfl⟩

end VLean.TermAdmission.WitnessTheoremProxy
