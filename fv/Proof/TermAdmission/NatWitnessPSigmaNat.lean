/- The exported Nat fixpoint packages the two arguments in PSigma Nat
   (fun _ => Nat). Check both fields and the case eliminator at that type. -/
import Proof.TermAdmission.PSigmaCasesOn
import Proof.TermAdmission.NatWitnessFixTypes

set_option autoImplicit false
set_option linter.unusedSimpArgs false
namespace VLean.TermAdmission.NatWitnessPSigmaNat
open Core Core.Admission Core.Families Core.Families.Example
open Core.Recursive (baseFull)
open Core.Families.Example.Natural (N L)
open NatAddWitnessCases (NatSlots checkN)
open NatAddWitnessCases.MatchOne (appCheckC)
open NatAddWitness.PUnitBlock (piAt)
open EqualityElimination (lamCheck)

def fibers := Expr.lam N N
def pairs := apps (.const 230 [L,L]) [N,fibers]
def pair (x y : Expr) := apps (.const 231 [L,L]) [N,fibers,x,y]
def cases (w : Level) (m x f : Expr) := apps (.const 233 [w,L,L]) [N,fibers,m,x,f]

structure Slots (G : Context) : Prop where
  nat : NatSlots G
  former : G.1.constType 230 2 PSigmaBlock.psigmaFormer 0
  ctor : G.1.constType 231 2 (PSigmaBlock.psigmaCtor 230) 0
  cases : G.1.constType 233 3 PSigmaCasesOn.casesType 0
  natElim : G.1.eliminator 0 = false
  natClass : G.1.natOpClass 0 = 0

def formerAtOne := Expr.pi (.sort L) (.pi (.pi (.bvar 0) (.sort L)) (.sort L))
def ctorAtOne :=
  Expr.pi (.sort L) (.pi (.pi (.bvar 0) (.sort L)) (.pi (.bvar 1) (.pi (.app (.bvar 1) (.bvar 0))
    (apps (.const 230 [L,L]) [.bvar 3,.bvar 2]))))

local macro "psigmaLevels" : tactic => `(tactic|
  repeat' first
  | exact .linsts_skip _ _ rfl rfl
  | exact .lget_prev [_] _ _ 0 (of_decide_eq_true rfl) (.lget_last [] _ _ rfl)
  | exact .lget_prev [_,_] _ _ 0 (of_decide_eq_true rfl)
      (.lget_prev [_] _ _ 0 (of_decide_eq_true rfl) (.lget_last [] _ _ rfl))
  | exact .lget_prev [_,_] _ _ 1 (of_decide_eq_true rfl) (.lget_last [_] _ _ rfl)
  | exact .lget_last [_,_] _ _ rfl
  | exact .lget_last [_] _ _ rfl
  | exact .linstls_skip _ _ rfl
  | exact .lmax_same _
  | refine LInstAS.linstas_snoc [] [] _ _ _ (.linstas_nil _) ?_
  | refine LInstAS.linstas_snoc [_] [_] _ _ _ ?_ ?_
  | apply LInstS.linsts_pi <;> try rfl
  | apply LInstS.linsts_app <;> try rfl
  | apply LInstS.linsts_sort <;> try rfl
  | apply LInstS.linsts_const <;> try rfl
  | apply LInstLS.linstls_param
  | apply LInstLS.linstls_max <;> first | rfl | decide | skip)

private theorem formerLevels : LInstS PSigmaBlock.psigmaFormer [L,L] formerAtOne := by
  unfold PSigmaBlock.psigmaFormer formerAtOne
  psigmaLevels
private theorem ctorLevels : LInstS (PSigmaBlock.psigmaCtor 230) [L,L] ctorAtOne := by
  unfold PSigmaBlock.psigmaCtor ctorAtOne apps
  psigmaLevels

theorem fiberTyped {G : Context} (s : Slots G) : Core.Check G.1 G.2 fibers (.pi N (.sort L)) :=
  lamCheck (Γ := G) (d := 0) (D := N) (b := N) (T := .sort L) (checkN s.nat) (checkN s.nat)
    (by decide) ⟨rfl,rfl⟩ trivial (by decide)

theorem typePairs {G : Context} (s : Slots G) : Core.Check G.1 G.2 pairs (.sort L) := by
  have f : Core.Check G.1 G.2 (.const 230 [L,L]) formerAtOne :=
    baseFull (.check_const _ _ 0 _ _ _ rfl s.former formerLevels ⟨rfl,rfl⟩)
  have f₁ := appCheck (Γ := G) (A := .sort L) (B := .pi (.pi (.bvar 0) (.sort L)) (.sort L)) f (checkN s.nat)
    rfl (by decide) ⟨rfl,rfl⟩
  exact appCheck (Γ := G) (A := .pi N (.sort L)) (B := .sort L) f₁ (fiberTyped s) rfl (by decide) ⟨rfl,rfl⟩

theorem nShape {G : Context} (s : Slots G) : Shape G.1 N :=
  .shape_const _ 0 [] [] (.spine_head _ (fun _ _ h => nomatch h)) s.natElim
    (fun no _ => (no s.natClass).elim) (fun _ => by decide)

theorem fromFiber {G : Context} (s : Slots G) (x : Expr) (cx : x.lbr = 0) :
    Core.DefEq G.1 G.2 (.app fibers x) N true := by
  have cl : (Expr.app fibers x).lbr = 0 := by simp [Expr.lbr,fibers,N,cx]
  exact baseFull (.defeq_red _ _ _ true true false
    (Recursive.betaStepRow (by simp [Recursive.betaStep,Recursive.openOne,fibers,N]) ⟨cl,rfl⟩)
    (fun h => nomatch h) (fun _ => rfl) (fun _ => nShape s) ⟨cl,rfl,.inr rfl⟩)

theorem toFiber {G : Context} (s : Slots G) (x : Expr) (cx : x.lbr = 0) :
    Core.DefEq G.1 G.2 N (.app fibers x) true :=
  baseFull (.defeq_symm _ _ true true (fromFiber s x cx) ⟨rfl,by simp [Expr.lbr,fibers,N,cx],.inr rfl⟩)

theorem typedPair {G : Context} (s : Slots G) {x y : Expr}
    (tx : Core.Check G.1 G.2 x N) (ty : Core.Check G.1 G.2 y N) (cx : x.lbr = 0) (cy : y.lbr = 0) :
    Core.Check G.1 G.2 (pair x y) pairs := by
  have f : Core.Check G.1 G.2 (.const 231 [L,L]) ctorAtOne :=
    baseFull (.check_const _ _ 0 _ _ _ rfl s.ctor ctorLevels ⟨rfl,rfl⟩)
  have f₁ := appCheck (Γ := G) (A := .sort L) (B := _) f (checkN s.nat) rfl (by decide) ⟨rfl,rfl⟩
  have f₂ := appCheck (Γ := G) (A := .pi N (.sort L)) (B := _) f₁ (fiberTyped s) rfl (by decide) ⟨rfl,rfl⟩
  have f₃ := appCheck (Γ := G) (A := N) (B := .pi (.app fibers (.bvar 0)) pairs)
    f₂ tx cx (by decide) ⟨by simp [Expr.lbr,cx,N,fibers],by simp [Expr.lbr,plug,pairs,apps,fibers,N,cx]⟩
  exact appCheckC (Γ := G) (A := .app fibers x) (A' := N) (B := pairs) f₃ ty
    (fun _ => toFiber s x cx) cy (by decide) ⟨by simp [apps,Expr.lbr,cx,cy,fibers,N],rfl⟩

def casesAtOne (w : Level) : Expr :=
  .pi (.sort L) (.pi (.pi (.bvar 0) (.sort L)) (.pi (.pi (apps (.const 230 [L,L]) [.bvar 1,.bvar 0]) (.sort w))
    (.pi (apps (.const 230 [L,L]) [.bvar 2,.bvar 1])
      (.pi (.pi (.bvar 3) (.pi (.app (.bvar 3) (.bvar 0))
        (.app (.bvar 3) (apps (.const 231 [L,L]) [.bvar 5,.bvar 4,.bvar 1,.bvar 0]))))
        (.app (.bvar 2) (.bvar 1))))))

theorem casesLevels (w : Level) : LInstS PSigmaCasesOn.casesType [w,L,L] (casesAtOne w) := by
  unfold PSigmaCasesOn.casesType casesAtOne PSigmaBlock.F PSigmaBlock.C apps
  psigmaLevels

def minorType (m : Expr) : Expr := .pi N (.pi (.app fibers (.bvar 0)) (.app m (pair (.bvar 1) (.bvar 0))))

theorem typedCasesC {G : Context} (s : Slots G) {w : Level} {m x f Tf : Expr}
    (tm : Core.Check G.1 G.2 m (.pi pairs (.sort w))) (tx : Core.Check G.1 G.2 x pairs)
    (tf : Core.Check G.1 G.2 f Tf)
    (conv : Tf ≠ minorType m → Core.DefEq G.1 G.2 Tf (minorType m) true) (cm : m.lbr = 0) (cx : x.lbr = 0) (cf : f.lbr = 0) :
    Core.Check G.1 G.2 (cases w m x f) (.app m x) := by
  have c : Core.Check G.1 G.2 (.const 233 [w,L,L]) (casesAtOne w) :=
    baseFull (.check_const _ _ 0 _ _ _ rfl s.cases (casesLevels w) ⟨rfl,rfl⟩)
  have g₁ := appCheck (Γ := G) (A := .sort L) (B := _) c (checkN s.nat) rfl (of_decide_eq_true rfl) ⟨rfl,rfl⟩
  have g₂ := appCheck (Γ := G) (A := .pi N (.sort L)) (B := _) g₁ (fiberTyped s) rfl (of_decide_eq_true rfl) ⟨rfl,rfl⟩
  have g₃ := appCheck (Γ := G) (A := .pi pairs (.sort w))
    (B := .pi pairs (.pi (minorType (.bvar 3)) (.app (.bvar 2) (.bvar 1)))) g₂ tm cm (of_decide_eq_true rfl)
    ⟨by simp [Expr.lbr,N,fibers,cm],by simp [Expr.lbr,plug,N,fibers,pairs,apps,cm,minorType,pair]⟩
  have t₃ : Core.Check G.1 G.2 (apps (.const 233 [w,L,L]) [N,fibers,m])
      (.pi pairs (.pi (minorType m) (.app m (.bvar 1)))) := g₃
  have g₄ := appCheck (Γ := G) (A := pairs) (B := .pi (minorType m) (.app m (.bvar 1))) t₃ tx cx
    (by simp [Expr.lbr,minorType,pair,apps,N,fibers,cm])
    ⟨by simp [apps,Expr.lbr,N,fibers,cm,cx],by simp [Expr.lbr,plug,minorType,pair,apps,N,fibers,cm,cx,NatAddGo.plugClosed _ cm]⟩
  have t₄ : Core.Check G.1 G.2 (apps (.const 233 [w,L,L]) [N,fibers,m,x])
      (.pi (minorType m) (.app m x)) := by simpa [apps,plug,minorType,cm,N,fibers,pair,NatAddGo.plugClosed _ cm] using g₄
  have g₅ := appCheckC (Γ := G) (A := minorType m) (A' := Tf) (B := .app m x) t₄ tf conv cf
    (by simp [Expr.lbr,cm,cx])
    ⟨by simp [apps,Expr.lbr,N,fibers,cm,cx,cf],by simp [Expr.lbr,plug,NatAddGo.plugClosed _ cm,NatAddGo.plugClosed _ cx,cm,cx]⟩
  simpa [cases,apps,plug,NatAddGo.plugClosed _ cm,NatAddGo.plugClosed _ cx] using g₅

theorem typedCases {G : Context} (s : Slots G) {w : Level} {m x f : Expr}
    (tm : Core.Check G.1 G.2 m (.pi pairs (.sort w))) (tx : Core.Check G.1 G.2 x pairs)
    (tf : Core.Check G.1 G.2 f (minorType m)) (cm : m.lbr = 0) (cx : x.lbr = 0) (cf : f.lbr = 0) :
    Core.Check G.1 G.2 (cases w m x f) (.app m x) :=
  typedCasesC s tm tx tf (fun h => (h rfl).elim) cm cx cf

end VLean.TermAdmission.NatWitnessPSigmaNat
