/- The Nat decision procedures at slots 176 to 180: `Nat.decLe._proof_1` (theorem, 176) with its
witness axiom (180), `Nat.decLe` (177), `Nat.decLt` (178) and `Nat.ctorIdx` (179). Every step is
generic over the Nat, order, Decidable and Nat.ble slots it reads. -/
import Proof.TermAdmission.DiteWitness
import Proof.TermAdmission.NatWitnessLT
import Proof.TermAdmission.NatPredWitnessMatch

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace VLean.TermAdmission.NatDec
open Core Core.Admission Core.Families CoreSoundness
open Core.Recursive (baseFull)
open Core.Families.Example (plug plugCorrect appCheck piCheck bind agrees)
open Core.Families.Example.Natural (N Z S L)
open EqualityElimination (lamCheck)
open NatAddWitnessCases (NatSlots checkN checkZ checkS casesType mTy sBody)
open NatAddWitnessCases.MatchOne (appCheckC piDefEq)
open NatLeFamily (constAt fvarChecked sortChecked)

variable {G : Context}

/-! ## `Nat.ctorIdx` at slot 179 -/

/-- What `Nat.ctorIdx` reads from the history. -/
structure CtorSlots (G : Context) : Prop where
  nat : NatSlots G
  cases : G.1.constType 11 1 casesType 0
  natAddr : G.1.natAddress 0 = true
  zeroAddr : G.1.natCtorAddress 1 = some false
  succAddr : G.1.natCtorAddress 2 = some true

theorem CtorSlots.support (s : CtorSlots G) : Core.NatSlots G.1 :=
  ⟨⟨1,0,_,s.zeroAddr,s.nat.zero⟩,⟨2,0,_,s.succAddr,s.nat.succ⟩⟩

def constMotive : Expr := .lam N N
def ctorIdxType : Expr := .pi N N
def ctorIdxValue : Expr :=
  .lam N (.app (.app (.app (.app (.const 11 [L]) constMotive) (.bvar 0)) (.natLit 0)) (.lam N (.natLit 1)))
def ctorIdxName : ConLeche.Name := ConLeche.natName.str "ctorIdx"
def ctorIdxPoint : Point := ⟨179,ctorIdxName,0,ctorIdxType,.definition ctorIdxValue⟩

private def casesAtL : Expr :=
  .pi (.pi N (.sort L)) (.pi N (.pi (.app (.bvar 1) Z) (.pi (.pi N sBody) (.app (.bvar 3) (.bvar 2)))))

local macro "decLevels" : tactic => `(tactic|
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

private theorem casesLevelsL : LInstS casesType [L] casesAtL := by
  unfold casesType casesAtL mTy sBody NatAddWitnessCases.u
  decLevels

private theorem betaFrom {k : Expr} (cl : k.lbr = 0) : Core.DefEq G.1 G.2 (.app constMotive k) N true := by
  have step : Core.Red G.1 G.2 (.app constMotive k) N :=
    Recursive.beta (s := G.1) (ds := G.2) (a := N) (b := N) cl (by decide)
      ⟨by simp [Expr.lbr,constMotive,N,cl],rfl⟩
  exact baseFull (.defeq_red _ _ _ true true true step
    (fun _ => baseFull (.defeq_const 0 [] [] true true (fun _ => rfl) .lvleqa_nil ⟨rfl,rfl,.inr rfl⟩))
    (fun h => nomatch h) (fun h => nomatch h)
    ⟨by simp [Expr.lbr,constMotive,N,cl],rfl,.inr rfl⟩)

private theorem betaTo {k : Expr} (cl : k.lbr = 0) : Core.DefEq G.1 G.2 N (.app constMotive k) true :=
  baseFull (.defeq_symm _ _ true true (betaFrom cl) ⟨rfl,by simp [Expr.lbr,constMotive,N,cl],.inr rfl⟩)

private theorem checkConstMotive (s : CtorSlots G) : Core.Check G.1 G.2 constMotive (.pi N (.sort L)) :=
  lamCheck (Γ := G) (d := 0) (D := N) (b := N) (T := .sort L) (checkN s.nat) (checkN s.nat)
    (by decide) ⟨rfl,rfl⟩ trivial (by decide)

private theorem formedIdx (s : CtorSlots G) : HasSort G ctorIdxType L :=
  ⟨_,piCheck (Γ := G) (B := N) (checkN s.nat) (checkN s.nat) (.limax_same _) rfl,.inl rfl⟩

private theorem checkedIdx (s : CtorSlots G) :
    Core.Check G.1 G.2 ctorIdxValue (.pi N (.app constMotive (.bvar 0))) := by
  let x0 := Expr.fvar 0 N
  have hc : Core.Check G.1 G.2 (.const 11 [L]) casesAtL :=
    baseFull (.check_const _ _ 0 _ _ _ rfl s.cases casesLevelsL ⟨rfl,rfl⟩)
  have c1 := appCheck (Γ := G) (A := .pi N (.sort L))
    (B := .pi N (.pi (.app (.bvar 1) Z) (.pi (.pi N sBody) (.app (.bvar 3) (.bvar 2))))) hc (checkConstMotive s) rfl
    (by decide) ⟨rfl,rfl⟩
  have c2 := appCheck (Γ := G) (A := N)
    (B := .pi (.app constMotive Z) (.pi (.pi N (.app constMotive (.app S (.bvar 0)))) (.app constMotive (.bvar 2)))) c1
    (baseFull (.check_fvar _ _ ⟨rfl,rfl⟩) : Core.Check G.1 G.2 x0 N) rfl (by decide) ⟨rfl,rfl⟩
  have lit0 : Core.Check G.1 G.2 (.natLit 0) N :=
    baseFull (.check_nat _ 0 0 _ (by unfold natBounded; decide) s.natAddr s.nat.former s.support ⟨rfl,rfl⟩)
  have lit1 : Core.Check G.1 G.2 (.natLit 1) N :=
    baseFull (.check_nat _ 0 0 _ (by unfold natBounded; decide) s.natAddr s.nat.former s.support ⟨rfl,rfl⟩)
  have c3 := appCheckC (Γ := G) (A := .app constMotive Z) (A' := N)
    (B := .pi (.pi N (.app constMotive (.app S (.bvar 0)))) (.app constMotive x0)) c2 lit0
    (fun _ => betaTo rfl) rfl (by decide) ⟨rfl,rfl⟩
  have lamOne : Core.Check G.1 G.2 (.lam N (.natLit 1)) (.pi N N) := by
    open EqualityElimination in
    exact lamCheck (Γ := G) (D := N) (b := .natLit 1) (T := N) (d := 1) (l := L) (checkN s.nat) lit1
      (by decide) ⟨rfl,rfl⟩ trivial (by decide)
  have c4 := appCheckC (Γ := G) (A := .pi N (.app constMotive (.app S (.bvar 0)))) (A' := .pi N N)
    (B := .app constMotive x0) c3 lamOne
    (fun _ => piDefEq (d := 1) (by decide) (by decide) (by decide) (by decide) rfl rfl
      (betaTo (k := .app S (.fvar 1 N)) rfl)) rfl (by decide) ⟨rfl,rfl⟩
  exact lamCheck (Γ := G) (D := N) (b := .app (.app (.app (.app (.const 11 [L]) constMotive) (.bvar 0)) (.natLit 0))
    (.lam N (.natLit 1))) (T := .app constMotive x0) (d := 0) (l := L) (checkN s.nat) c4 (by decide) ⟨rfl,rfl⟩
    (by simp [agrees,Example.bind,constMotive,N,x0]) (by decide)

private theorem convIdx : Converts G (.pi N (.app constMotive (.bvar 0))) ctorIdxType :=
  .inr (piDefEq (d := 0) (mode := false) (by decide) (by decide) (by decide) (by decide) rfl rfl
    (betaFrom (k := .fvar 0 N) rfl))

theorem ctorIdxStep {auth : Point → Prop} (s : CtorSlots G) (fresh : Fresh G 179) (matched : auth ctorIdxPoint) :
    PointStep auth G ctorIdxPoint (publishPoint G ctorIdxPoint) := by
  refine .admit fresh matched ⟨rfl,rfl,by decide⟩ L (formedIdx s) ?_ (fun _ h => nomatch h)
  intro v h
  obtain rfl := Option.some.inj h
  exact ⟨⟨rfl,rfl,by decide⟩,_,checkedIdx s,convIdx⟩

end VLean.TermAdmission.NatDec
