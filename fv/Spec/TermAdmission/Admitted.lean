/- A declaration history lists the newest step first. At any use, a reserved
name is available exactly through a preceding declaration of the matching
value. Rule order gives each type and body access to its predecessors. -/
import Spec.TermAdmission.Reserved

set_option autoImplicit false
namespace VLean.Core.Admission

def canonical : List Point → Nat → Option ConLeche.Name
  | [] => fun _ => none
  | d :: prior => fun i =>
    if i = d.index then
      if Reserved.pointMatches d then some d.name else none
    else canonical prior i

def NewNames (prior : List Point) (d : Point) : Prop :=
  ∀ old ∈ prior, d.name ≠ old.name

/-- Check formation, optional body and protected identity before publishing. -/
inductive PointStep (before : Context) (d : Point) : Context → Prop
  | admit (fresh : Fresh before d.index) (authentic : d.name ∈ Reserved.protectedNames → Reserved.pointMatches d = true) (closed : Closed d.universes d.type)
      (u : Level) (formation : HasSort before d.type u)
      (body : ∀ v, d.value.body? = some v → Closed d.universes v ∧
        ∃ inferred, Check before.1 before.2 v inferred ∧ Converts before inferred d.type)
      (prop : ∀ proof, d.value = .theoremDecl proof → u.isZero = true) :
      PointStep before d (publishPoint before d)

inductive Admits : List Point → Context → Prop
  | empty : Admits [] empty
  | point {prior before after d} (previous : Admits prior before)
      (names : NewNames prior d)
      (step : PointStep before d after) :
      Admits (d :: prior) after

/-- A history of declarations reaching Γ. Keeping the history lets a realizer
refer to the prefix before each of its axioms, including opaque predecessors. -/
structure Admitted (Γ : Context) where
  declarations : List Point
  reaches : Admits declarations Γ

end VLean.Core.Admission
