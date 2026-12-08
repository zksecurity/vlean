/- The protected Nat.pred: Nat.pow.match_1 at the constant Nat motive with the zero and identity
branches. The step is generic over the match slot and the Unit and numeral slots. -/
import Proof.TermAdmission.NatPredWitnessMatch

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace VLean.TermAdmission.NatPredPoint
open Core Core.Admission Core.Families CoreSoundness
open Core.Recursive (baseFull)
open Core.Families.Example (plug plugCorrect appCheck piCheck agrees)
open Core.Families.Example.Natural (N Z S L)
open NatAddWitnessCases (NatSlots checkN)
open NatAddWitnessCases.MatchOne (appCheckC piDefEq)
open EqualityElimination (lamCheck)
open NatBeqMatch (Un UU checkUn)
open NatPredMatch (Slots zeroNum checkZeroNum matchType)

def predType : Expr := .pi N N
def constMotive : Expr := .lam N N
def predValue : Expr := .lam N
  (.app (.app (.app (.app (.const 36 [L]) constMotive) (.bvar 0)) (.lam Un zeroNum)) (.lam N (.bvar 0)))
def predPoint : Point := ⟨37,ConLeche.natPredName,0,predType,.definition predValue⟩

structure PredSlots (G : Context) : Prop where
  base : Slots G
  matchTy : G.1.constType 36 1 matchType 0

local macro "levelsAtOne" : tactic => `(tactic|
  repeat' first
  | exact .linsts_skip _ _ rfl rfl
  | exact .lget_last [] _ _ rfl
  | exact .lmax_same _
  | exact .linstls_skip _ _ rfl
  | apply LInstS.linsts_pi <;> try rfl
  | apply LInstS.linsts_app <;> try rfl
  | apply LInstS.linsts_sort <;> try rfl
  | apply LInstLS.linstls_param
  | apply LInstLS.linstls_max <;> first | rfl | decide | skip)

private def matchAt : Expr :=
  .pi (.pi N (.sort L)) (.pi N (.pi NatPredMatch.h1T (.pi NatPredMatch.h2T (.app (.bvar 3) (.bvar 2)))))

private theorem matchLevels : LInstS matchType [L] matchAt := by
  unfold matchAt matchType NatAddWitnessCases.mTy NatPredMatch.h1T NatPredMatch.h2T NatBeqMatch.Un
    NatPredMatch.zeroNum NatWitnessOfNat.numeral
  levelsAtOne

private def h1E : Expr := .pi Un (.app constMotive zeroNum)
private def h2E : Expr := .pi N (.app constMotive (.app S (.bvar 0)))

private theorem betaFrom {G : Context} {k : Expr} (cl : k.lbr = 0) :
    Core.DefEq G.1 G.2 (.app constMotive k) N true := by
  have step : Core.Red G.1 G.2 (.app constMotive k) N :=
    Recursive.beta (s := G.1) (ds := G.2) (a := N) (b := N) cl (by decide)
      ⟨by simp [Expr.lbr,constMotive,N,cl],rfl⟩
  exact baseFull (.defeq_red _ _ _ true true true step
    (fun _ => baseFull (.defeq_const 0 [] [] true true (fun _ => rfl) .lvleqa_nil ⟨rfl,rfl,.inr rfl⟩))
    (fun h => nomatch h) (fun h => nomatch h)
    ⟨by simp [Expr.lbr,constMotive,N,cl],rfl,.inr rfl⟩)

private theorem betaN {G : Context} {k : Expr} (cl : k.lbr = 0) :
    Core.DefEq G.1 G.2 N (.app constMotive k) true :=
  baseFull (.defeq_symm _ _ true true (betaFrom cl) ⟨rfl,by simp [Expr.lbr,constMotive,N,cl],.inr rfl⟩)

private theorem zeroConv {G : Context} : Core.DefEq G.1 G.2 (.pi Un N) h1E true := by
  apply piDefEq (d := 0) (by decide) (by decide) (by decide) (by decide) rfl rfl
  exact betaN (by decide)

private theorem succConv {G : Context} : Core.DefEq G.1 G.2 (.pi N N) h2E true := by
  apply piDefEq (d := 0) (by decide) (by decide) (by decide) (by decide) rfl rfl
  exact betaN (k := .app S (.fvar 0 N)) rfl

private theorem checkMotive {G : Context} (s : Slots G) :
    Core.Check G.1 G.2 constMotive (.pi N (.sort L)) :=
  lamCheck (Γ := G) (d := 0) (D := N) (b := N) (T := .sort L) (checkN s.nat) (checkN s.nat)
    (by decide) ⟨rfl,rfl⟩ trivial (by decide)

theorem formed {G : Context} (s : Slots G) : HasSort G predType L :=
  ⟨_,piCheck (Γ := G) (B := N) (checkN s.nat) (checkN s.nat) (.limax_same _) rfl,.inl rfl⟩

theorem checkedBody {G : Context} (s : PredSlots G) :
    Core.Check G.1 G.2 predValue (.pi N (.app constMotive (.bvar 0))) := by
  let x0 := Expr.fvar 0 N
  have hc : Core.Check G.1 G.2 (.const 36 [L]) matchAt :=
    baseFull (.check_const _ _ 0 _ _ _ rfl s.matchTy matchLevels ⟨rfl,rfl⟩)
  have f := appCheck (Γ := G) (B := .pi N (.pi NatPredMatch.h1T (.pi NatPredMatch.h2T (.app (.bvar 3) (.bvar 2))))) hc
    (checkMotive s.base) rfl (by decide) ⟨rfl,rfl⟩
  have g := appCheck (Γ := G) (B := .pi h1E (.pi h2E (.app constMotive (.bvar 2)))) (x := x0) f
    (baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)) rfl (by decide) ⟨rfl,rfl⟩
  have alt1 : Core.Check G.1 G.2 (.lam Un zeroNum) (.pi Un N) :=
    lamCheck (Γ := G) (d := 0) (D := Un) (b := zeroNum) (T := N) (checkUn s.base.units) (checkZeroNum s.base)
      (by decide) ⟨rfl,rfl⟩ trivial (by decide)
  have alt2 : Core.Check G.1 G.2 (.lam N (.bvar 0)) (.pi N N) :=
    lamCheck (Γ := G) (d := 0) (D := N) (b := .bvar 0) (T := N) (checkN s.base.nat)
      (baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)) (by decide) ⟨rfl,rfl⟩ (by simp [agrees,N]) (by decide)
  have j := appCheckC (Γ := G) (A := h1E) (A' := .pi Un N) (B := .pi h2E (.app constMotive x0)) g alt1
    (fun _ => zeroConv) rfl (by decide) ⟨rfl,rfl⟩
  have l := appCheckC (Γ := G) (A := h2E) (A' := .pi N N) (B := .app constMotive x0) j alt2
    (fun _ => succConv) rfl (by decide) ⟨rfl,rfl⟩
  exact lamCheck (Γ := G) (d := 0) (D := N)
    (b := .app (.app (.app (.app (.const 36 [L]) constMotive) (.bvar 0)) (.lam Un zeroNum)) (.lam N (.bvar 0)))
    (T := .app constMotive x0) (checkN s.base.nat) l (by decide) ⟨rfl,rfl⟩
    (by simp [agrees,Example.bind,x0,constMotive,zeroNum,NatWitnessOfNat.numeral,apps,List.foldl,N]) (by decide)

theorem converts {G : Context} : Converts G (.pi N (.app constMotive (.bvar 0))) predType :=
  .inr (piDefEq (d := 0) (mode := false) (by decide) (by decide) (by decide) (by decide) rfl rfl
    (betaFrom (k := .fvar 0 N) rfl))

theorem step {G : Context} (s : PredSlots G) {prior : List Declaration}
    (exactIdentity : Reserved.pointMatches (canonical prior) predPoint = true)
    (fresh : Fresh G predPoint.index) :
    PointStep (fun p => p.name ∈ Reserved.protectedNames → Reserved.pointMatches (canonical prior) p = true)
      G predPoint (publishPoint G predPoint) := by
  refine .admit fresh (fun _ => exactIdentity) ⟨rfl,rfl,by decide⟩ L (formed s.base) ?_ ?_
  · intro w e
    have same : predValue = w := Option.some.inj e
    subst w
    exact ⟨⟨rfl,rfl,by decide⟩,_,checkedBody s,converts⟩
  · intro _ h
    contradiction

end VLean.TermAdmission.NatPredPoint
