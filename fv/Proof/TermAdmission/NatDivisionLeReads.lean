/- The proposition-valued LE fragment reads the installed order class,
   without depending on the deciders whose proofs use it. -/
import Proof.TermAdmission.NatDecWitness

set_option autoImplicit false
namespace VLean.TermAdmission.NatDivisionLeReads
open Core Core.Admission Core.Families Core.Families.Example
open Core.Recursive (baseFull)
open CoreSoundness
open Core.Families.Example.Natural (N)
open NatOrderUnfold (leApp natLeApp)

structure Reads (G : Context) : Prop where
  typing : NatDec.LeSlots 21 G
  leUnfold : NatOrderUnfold.LeUnfold G
  leClass : G.1.natOpClass 65 = 0
  leElim : G.1.eliminator 65 = false

variable {G : Context}

theorem shapeNatLe (s : Reads G) (x y : Expr) : Core.Shape G.1 (natLeApp x y) :=
  .shape_const _ 65 [] [x,y] (IotaWitness.spine 65 [] [x,y]) s.leElim (fun h => (h s.leClass).elim)
    (fun h => by rw [s.leClass] at h; cases h)

/-- `x ≤ y` unfolds to `Nat.le x y` for closed `x y`. -/
theorem leEqLe (s : Reads G) {x y : Expr} (lx : x.lbr = 0) (ly : y.lbr = 0) :
    Core.DefEq G.1 G.2 (leApp x y) (natLeApp x y) true :=
  baseFull (.defeq_red _ _ _ true true false (NatOrderUnfold.redLe s.leUnfold lx ly) (fun h => nomatch h)
    (fun _ => rfl) (fun _ => shapeNatLe s _ _)
    ⟨by simp [Expr.lbr,leApp,apps,lx,ly,N,Core.Families.Example.Natural.N],
     by simp [Expr.lbr,natLeApp,lx,ly],.inr rfl⟩)

/-- `x ≤ y` unfolds to `Nat.le x y`, which is then compared with `b`. -/
theorem leTo (s : Reads G) {x y b : Expr} (lx : x.lbr = 0) (ly : y.lbr = 0) (lb : b.lbr = 0)
    (tail : Core.DefEq G.1 G.2 (natLeApp x y) b true) : Core.DefEq G.1 G.2 (leApp x y) b true :=
  baseFull (.defeq_red _ _ _ true true true (NatOrderUnfold.redLe s.leUnfold lx ly) (fun _ => tail)
    (fun h => nomatch h) (fun h => nomatch h)
    ⟨by simp [Expr.lbr,leApp,apps,lx,ly,N,Core.Families.Example.Natural.N],lb,.inr rfl⟩)

end VLean.TermAdmission.NatDivisionLeReads
