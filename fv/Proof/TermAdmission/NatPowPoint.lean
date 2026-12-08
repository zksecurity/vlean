/- The exact Nat.pow point, a unary fold of the partially applied helper. -/
import Proof.TermAdmission.NatPowHelper

set_option autoImplicit false
set_option linter.unusedSimpArgs false
namespace VLean.TermAdmission.NatPowPoint
open Core Core.Admission Core.Families CoreSoundness
open Core.Recursive (baseFull)
open Core.Families.Example (appCheck agrees)
open Core.Families.Example.Natural (N L)
open NatAddWitnessCases (NatSlots checkN fixedConst)
open NatAddWitnessCases.MatchOne (appCheckC piDefEq)
open EqualityElimination (lamCheck)
open NatPowHelper (motive belowAt helperType)

def powValue : Expr := .lam N (.lam N
  (apps (.const 14 [L]) [motive,.bvar 0,.app (.const 43 []) (.bvar 1)]))
def point : Point := ⟨44,ConLeche.natPowName,0,NatAddPoint.addType,.definition powValue⟩

private def foldStep := Expr.pi N (.pi (belowAt (.bvar 0)) N)
private def foldExpected := Expr.pi N (.pi (belowAt (.bvar 0)) (.app motive (.bvar 1)))

private theorem stepConv {G : Context} :
    Core.DefEq G.1 G.2 foldStep foldExpected true := by
  apply piDefEq (d := 0) (by decide) (by decide) (by decide) (by decide) rfl rfl
  exact piDefEq (d := 1) (by decide) (by decide) (by decide) (by decide) rfl rfl
    (NatPredPoint.betaN (k := .fvar 0 N) rfl)

theorem checkedBody {G : Context} (s : NatSlots G)
    (brec : G.1.constType 14 1 NatAddBrecOn.brecType 0)
    (helper : G.1.constType 43 0 helperType 0) :
    Core.Check G.1 G.2 powValue (.pi N (.pi N (.app motive (.bvar 0)))) := by
  let a := Expr.fvar 0 N
  let b := Expr.fvar 1 N
  have ba : Core.Check G.1 G.2 a N := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
  have ex : Core.Check G.1 G.2 b N := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
  have bc : Core.Check G.1 G.2 (.const 14 [L]) NatAddPoint.brecTypeAt :=
    baseFull (.check_const _ _ 0 _ _ _ rfl brec NatAddPoint.brecLevels ⟨rfl,rfl⟩)
  have f := appCheck (Γ := G) (B := .pi N (.pi
    (.pi N (.pi (.app (.app (.const 10 [L]) (.bvar 2)) (.bvar 0)) (.app (.bvar 3) (.bvar 1))))
    (.app (.bvar 2) (.bvar 1)))) bc (NatPowHelper.typeMotive s) rfl (by decide) ⟨rfl,rfl⟩
  have g := appCheck (Γ := G) (x := b)
    (B := .pi (.pi N (.pi (belowAt (.bvar 0)) (.app motive (.bvar 1)))) (.app motive (.bvar 1))) f ex
    rfl (by decide) ⟨rfl,rfl⟩
  have h : Core.Check G.1 G.2 (.app (.const 43 []) a) foldStep :=
    appCheck (Γ := G) (A := N) (B := foldStep) (fixedConst helper rfl rfl rfl) ba rfl (by decide) ⟨rfl,rfl⟩
  have out := appCheckC (Γ := G) (A := foldExpected) (A' := foldStep) (B := .app motive b) g h
    (fun _ => stepConv) rfl (by decide) ⟨rfl,rfl⟩
  have lam := lamCheck (Γ := G) (d := 1) (D := N)
    (b := apps (.const 14 [L]) [motive,.bvar 0,.app (.const 43 []) a])
    (T := .app motive b) (checkN s) out (by decide) ⟨rfl,rfl⟩
    (by simp [agrees,Example.bind,a,b,motive,NatPredPoint.constMotive,N]) (by decide)
  exact lamCheck (Γ := G) (d := 0) (D := N)
    (b := .lam N (apps (.const 14 [L]) [motive,.bvar 0,.app (.const 43 []) (.bvar 1)]))
    (T := .pi N (.app motive (.bvar 0))) (checkN s) lam (by decide) ⟨rfl,rfl⟩
    (by simp [agrees,Example.bind,a,b,motive,NatPredPoint.constMotive,N]) (by decide)

theorem converts {G : Context} : Converts G (.pi N (.pi N (.app motive (.bvar 0)))) NatAddPoint.addType :=
  .inr (piDefEq (d := 0) (mode := false) (by decide) (by decide) (by decide) (by decide) rfl rfl
    (piDefEq (d := 1) (by decide) (by decide) (by decide) (by decide) rfl rfl
      (NatPredPoint.betaFrom (k := .fvar 1 N) rfl)))

theorem step {G : Context} {prior : List Declaration} (s : NatSlots G)
    (brec : G.1.constType 14 1 NatAddBrecOn.brecType 0) (helper : G.1.constType 43 0 helperType 0)
    (matched : Reserved.pointMatches (canonical prior) point = true) (fresh : Fresh G point.index) :
    PointStep (fun p => p.name ∈ Reserved.protectedNames → Reserved.pointMatches (canonical prior) p = true)
      G point (publishPoint G point) := by
  refine .admit fresh (fun _ => matched) ⟨rfl,rfl,by decide⟩ L (NatAddPoint.formed s) ?_ (fun _ h => nomatch h)
  intro w e
  have eq : powValue = w := Option.some.inj e
  subst w
  exact ⟨⟨rfl,rfl,by decide⟩,_,checkedBody s brec helper,converts⟩

end VLean.TermAdmission.NatPowPoint
