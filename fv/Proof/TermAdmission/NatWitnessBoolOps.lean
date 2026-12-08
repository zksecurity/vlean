/- Exact Boolean negation, conjunction and disjunction in the Nat
   certificate dependency graph. Each uses the stored Bool recursor. -/
import Proof.TermAdmission.NatWitnessBoolCases
import Proof.TermAdmission.NatAddWitnessPrefix

set_option autoImplicit false
set_option linter.unusedSimpArgs false
namespace VLean.TermAdmission.NatWitnessBoolOps
open Core Core.Admission Core.Families Core.Families.Example
open Core.Recursive (baseFull)
open Core.Families.Example.Natural (L)
open BoolWitness (choice left right recTy)
open NatAddWitness.PUnitBlock (piAt)
open NatAddWitnessCases (fixedConst)
open NatAddWitnessCases.MatchOne (appCheckC piDefEq)
open EqualityElimination (lamCheck)

private def mt : Expr := .lam choice choice
private def a := Expr.fvar 0 choice
private def b := Expr.fvar 1 choice
private def select (low high major : Expr) := apps (.const 18 [L]) [mt,low,high,major]
def notValue : Expr := .lam choice (select right left (.bvar 0))
def andValue : Expr := .lam choice (.lam choice (select left (.bvar 0) (.bvar 1)))
def orValue : Expr := .lam choice (.lam choice (select (.bvar 0) right (.bvar 1)))
def unaryType : Expr := .pi choice choice
def binaryType : Expr := .pi choice (.pi choice choice)

def notPoint : Point := ⟨196,ConLeche.boolName.str "not",0,unaryType,.definition notValue⟩
def andPoint : Point := ⟨199,ConLeche.boolName.str "and",0,binaryType,.definition andValue⟩
def orPoint : Point := ⟨220,ConLeche.boolName.str "or",0,binaryType,.definition orValue⟩

structure Reads (G : Context) : Prop where
  base : NatBoolCases.Slots G
  plain : G.1.natOpClass 15 = 0
  elim : G.1.eliminator 15 = false

private theorem typeB {G : Context} (s : Reads G) : Core.Check G.1 G.2 choice (.sort L) :=
  NatBoolCases.BoolType G s.base

private theorem n (G : Context) (i : Nat) : Core.Check G.1 G.2 (.fvar i choice) choice :=
  baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)

private def recAt : Expr :=
  .pi (.pi choice (.sort L)) (.pi (.app (.bvar 0) left) (.pi (.app (.bvar 1) right)
    (.pi choice (.app (.bvar 3) (.bvar 0)))))
private theorem recLevels : LInstS recTy [L] recAt := by
  unfold recTy recAt BoolWitness.motiveType
  repeat' first
  | exact .linsts_skip _ _ rfl rfl
  | exact .lget_last [] _ _ rfl
  | apply LInstS.linsts_pi <;> try rfl
  | apply LInstS.linsts_sort <;> try rfl
  | apply LInstLS.linstls_param

private theorem mtType {G : Context} (s : Reads G) :
    Core.Check G.1 G.2 mt (.pi choice (.sort L)) :=
  lamCheck (Γ := G) (d := 0) (D := choice) (b := choice) (typeB s) (typeB s) (by decide)
    ⟨rfl,rfl⟩ (by simp [agrees,choice]) (by decide)

private theorem fromMot {G : Context} (s : Reads G) (x : Expr) (cl : x.lbr = 0) :
    Core.DefEq G.1 G.2 (.app mt x) choice true := by
  have hc : (Expr.app mt x).lbr = 0 := by simp [Expr.lbr,mt,choice,cl]
  exact baseFull (.defeq_red _ _ _ true true false
    (Recursive.betaStepRow (by simp [Recursive.betaStep,Recursive.openOne,mt,choice]) ⟨hc,rfl⟩)
    (fun h => nomatch h) (fun _ => rfl)
    (fun _ => .shape_const _ 15 [] [] (.spine_head _ (fun _ _ h => nomatch h)) s.elim
      (fun no _ => (no s.plain).elim) (fun _ => by decide)) ⟨hc,rfl,.inr rfl⟩)

private theorem toMot {G : Context} (s : Reads G) (x : Expr) (cl : x.lbr = 0) :
    Core.DefEq G.1 G.2 choice (.app mt x) true :=
  baseFull (.defeq_symm _ _ true true (fromMot s x cl) ⟨rfl,by simp [Expr.lbr,mt,choice,cl],.inr rfl⟩)

private theorem selectTyped {G : Context} (s : Reads G) {l r x : Expr}
    (tl : Core.Check G.1 G.2 l choice) (tr : Core.Check G.1 G.2 r choice)
    (tx : Core.Check G.1 G.2 x choice) (cl : l.lbr = 0) (cr : r.lbr = 0) (cx : x.lbr = 0) :
    Core.Check G.1 G.2 (select l r x) (.app mt x) := by
  have f : Core.Check G.1 G.2 (.const 18 [L]) recAt :=
    baseFull (.check_const _ _ 0 _ _ _ rfl s.base.recursor recLevels ⟨rfl,rfl⟩)
  have f₁ := appCheck (Γ := G) (A := .pi choice (.sort L)) (B := _) f (mtType s) rfl (by decide) ⟨rfl,rfl⟩
  have f₂ := appCheckC (Γ := G) (A := .app mt left) (A' := choice)
    (B := .pi (.app mt right) (.pi choice (.app mt (.bvar 0)))) f₁ tl (fun _ => toMot s left rfl)
    cl (by decide) ⟨by simp [Expr.lbr,mt,choice,cl],rfl⟩
  have f₃ := appCheckC (Γ := G) (A := .app mt right) (A' := choice) (B := .pi choice (.app mt (.bvar 0)))
    f₂ tr (fun _ => toMot s right rfl) cr (by decide) ⟨by simp [Expr.lbr,mt,choice,cl,cr],rfl⟩
  exact appCheck (Γ := G) (A := choice) (B := .app mt (.bvar 0)) f₃ tx cx (by decide)
    ⟨by simp [Expr.lbr,mt,choice,cl,cr,cx],by simp [Expr.lbr,mt,choice,plug,cx]⟩

private theorem formedUnary {G : Context} (s : Reads G) : HasSort G unaryType L :=
  ⟨_,piAt (Γ := G) (d := 0) (typeB s) (typeB s) (.limax_same _) (by decide) (by decide) rfl rfl,.inl rfl⟩
private theorem formedBinary {G : Context} (s : Reads G) : HasSort G binaryType L :=
  ⟨_,piAt (Γ := G) (d := 0) (typeB s)
    (piAt (Γ := G) (d := 1) (typeB s) (typeB s) (.limax_same _) (by decide) (by decide) rfl rfl)
    (.limax_same _) (by decide) (by decide) rfl rfl,.inl rfl⟩

private theorem typeNot {G : Context} (s : Reads G) :
    Core.Check G.1 G.2 notValue (.pi choice (.app mt (.bvar 0))) :=
  lamCheck (Γ := G) (d := 0) (D := choice) (T := .app mt a) (b := select right left (.bvar 0)) (typeB s)
    (selectTyped s (fixedConst s.base.high rfl rfl rfl) (fixedConst s.base.low rfl rfl rfl) (n G 0) rfl rfl rfl)
    (by decide) ⟨rfl,rfl⟩ (by simp [agrees,mt,a,choice]) (by decide)

private theorem convUnary {G : Context} (s : Reads G) :
    Converts G (.pi choice (.app mt (.bvar 0))) unaryType :=
  .inr (piDefEq (d := 0) (by decide) (by decide) (by decide) (by decide) rfl rfl (fromMot s a rfl))

theorem notStep {G : Context} {auth : Point → Prop} (s : Reads G) (fresh : Fresh G 196)
    (matched : auth notPoint) : PointStep auth G notPoint (publishPoint G notPoint) := by
  refine .admit fresh matched ⟨rfl,rfl,by decide⟩ L (formedUnary s) ?_ (fun _ h => nomatch h)
  intro body h
  obtain rfl : notValue = body := Option.some.inj h
  exact ⟨⟨rfl,rfl,by decide⟩,_,typeNot s,convUnary s⟩

private def binaryInferred := Expr.pi choice (.pi choice (.app mt (.bvar 1)))

private theorem checkedAnd {G : Context} (s : Reads G) : Core.Check G.1 G.2 andValue binaryInferred := by
  have h := selectTyped s (fixedConst s.base.low rfl rfl rfl) (n G 1) (n G 0) rfl rfl rfl
  have f := lamCheck (Γ := G) (d := 1) (D := choice) (b := select left (.bvar 0) a) (typeB s) h
    (by decide) ⟨rfl,rfl⟩ (by simp [agrees,mt,a,choice]) (by decide)
  exact lamCheck (Γ := G) (d := 0) (D := choice) (b := .lam choice (select left (.bvar 0) (.bvar 1))) (typeB s)
    f (by decide) ⟨rfl,rfl⟩ (by simp [agrees,mt,a,choice,Example.bind]) (by decide)

private theorem checkedOr {G : Context} (s : Reads G) : Core.Check G.1 G.2 orValue binaryInferred := by
  have h := selectTyped s (n G 1) (fixedConst s.base.high rfl rfl rfl) (n G 0) rfl rfl rfl
  have f := lamCheck (Γ := G) (d := 1) (D := choice) (b := select (.bvar 0) right a) (typeB s) h
    (by decide) ⟨rfl,rfl⟩ (by simp [agrees,mt,a,choice]) (by decide)
  exact lamCheck (Γ := G) (d := 0) (D := choice) (b := .lam choice (select (.bvar 0) right (.bvar 1))) (typeB s)
    f (by decide) ⟨rfl,rfl⟩ (by simp [agrees,mt,a,choice,Example.bind]) (by decide)

private theorem convBinary {G : Context} (s : Reads G) : Converts G binaryInferred binaryType := by
  apply Or.inr
  apply piDefEq (d := 0) (by decide) (by decide) (by decide) (by decide) rfl rfl
  apply piDefEq (d := 1) (by decide) (by decide) (by decide) (by decide) rfl rfl
  exact fromMot s a rfl

theorem andStep {G : Context} {auth : Point → Prop} (s : Reads G) (fresh : Fresh G 199)
    (matched : auth andPoint) : PointStep auth G andPoint (publishPoint G andPoint) := by
  refine .admit fresh matched ⟨rfl,rfl,by decide⟩ L (formedBinary s) ?_ (fun _ h => nomatch h)
  intro body h
  obtain rfl : andValue = body := Option.some.inj h
  exact ⟨⟨rfl,rfl,by decide⟩,_,checkedAnd s,convBinary s⟩

theorem orStep {G : Context} {auth : Point → Prop} (s : Reads G) (fresh : Fresh G 220)
    (matched : auth orPoint) : PointStep auth G orPoint (publishPoint G orPoint) := by
  refine .admit fresh matched ⟨rfl,rfl,by decide⟩ L (formedBinary s) ?_ (fun _ h => nomatch h)
  intro body h
  obtain rfl : orValue = body := Option.some.inj h
  exact ⟨⟨rfl,rfl,by decide⟩,_,checkedOr s,convBinary s⟩

private def hist : Reserved.History := fun i =>
  match i with
  | 15 => some ConLeche.boolName
  | 16 => some ConLeche.boolFalseName
  | 17 => some ConLeche.boolTrueName
  | 18 => some (ConLeche.boolName.str "rec")
  | _ => none

theorem authenticated :
    Reserved.pointMatches hist notPoint = true ∧ Reserved.pointMatches hist andPoint = true ∧
    Reserved.pointMatches hist orPoint = true := by decide

end VLean.TermAdmission.NatWitnessBoolOps
