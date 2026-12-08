/- Formation of the exported noConfusion_of_Nat proposition. Its theorem
   point uses an earlier object-language axiom of the identical type. -/
import Proof.TermAdmission.WitnessTheoremProxy
import Proof.TermAdmission.NatWitnessEq
import Proof.TermAdmission.NatBeqWitnessPoint
import Proof.TermAdmission.NatWitnessBoolCases
import Proof.TermAdmission.NatWitnessTrueFamily
import Proof.TermAdmission.NatWitnessFalseFamily

set_option autoImplicit false
set_option linter.unusedSimpArgs false
namespace VLean.TermAdmission.NatDivNoConfusion
open Core Core.Admission Core.Families Core.Families.Example
open Core.Recursive (baseFull)
open Core.Families.Example.Natural (N L)
open NatAddWitnessCases (NatSlots checkN fixedConst)
open NatAddWitness.PUnitBlock (piAt)
open NatAddWitnessCases.MatchOne (appCheckC)
open EqualityElimination (lamCheck)
open BoolWitness (choice left right recTy)

private abbrev u : Level := .param 0
private abbrev T : Expr := .sort u
private abbrev P : Expr := .sort .zero
private def A : Expr := .fvar 0 T
private def f : Expr := .fvar 1 (.pi A N)
private def x : Expr := .fvar 2 A
private def y : Expr := .fvar 3 A
private def eq (a x y : Expr) := apps (.const 170 [u]) [a,x,y]
private def motive : Expr := .lam choice P
private def test (g a b : Expr) : Expr := apps (.const 26 []) [.app g a,.app g b]
private def result (g a b : Expr) : Expr :=
  apps (.const 18 [L]) [motive,NatFalseFamily.former,NatTrueFamily.truth,test g a b]

def declType := Expr.pi T (.pi (.pi (.bvar 0) N) (.pi (.bvar 1) (.pi (.bvar 2)
  (.pi (eq (.bvar 3) (.bvar 1) (.bvar 0)) (result (.bvar 3) (.bvar 2) (.bvar 1))))))
def key : ConLeche.Name := .str .anonymous "noConfusion_of_Nat"
def proxy := WitnessTheoremProxy.assumption 193 (.str .anonymous "witness_noConfusion_of_Nat") 1 declType
def point := WitnessTheoremProxy.proved 192 key 1 declType 193

structure Slots (G : Context) : Prop where
  nat : NatSlots G
  eq : G.1.constType 170 1 QuotientPackage.eqType 0
  bool : NatBoolCases.Slots G
  beq : G.1.constType 26 0 NatBeqPoint.beqType 0
  falseTy : G.1.constType 153 0 P 0
  trueTy : G.1.constType 150 0 P 0

private abbrev recTypeAt := Expr.pi (.pi choice (.sort L)) (.pi (.app (.bvar 0) left)
  (.pi (.app (.bvar 1) right) (.pi choice (.app (.bvar 3) (.bvar 0)))))

local macro "levelsIdentity" : tactic => `(tactic|
  repeat' first
  | exact .linsts_skip _ _ rfl rfl
  | exact .lget_last [] _ _ rfl
  | apply LInstS.linsts_pi <;> try rfl
  | apply LInstS.linsts_sort <;> try rfl
  | apply LInstLS.linstls_param)

private theorem eqLevels : LInstS QuotientPackage.eqType [u] QuotientPackage.eqType := by
  levelsIdentity
private theorem recLevels : LInstS recTy [L] recTypeAt := by
  levelsIdentity
private theorem declLevels : LInstS declType [u] declType := by
  repeat' first
  | exact .linsts_skip _ _ rfl rfl
  | exact .lget_last [] _ _ rfl
  | apply LInstS.linsts_pi <;> try rfl
  | apply LInstS.linsts_sort <;> try rfl
  | apply LInstS.linsts_app <;> try rfl
  | apply LInstS.linsts_const <;> try rfl
  | apply LInstLS.linstls_param
  | refine LInstAS.linstas_snoc [] [] _ _ _ (.linstas_nil _) ?_

private theorem typeA (G : Context) : Core.Check G.1 G.2 A T := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
private theorem typeX (G : Context) : Core.Check G.1 G.2 x A := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
private theorem typeY (G : Context) : Core.Check G.1 G.2 y A := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)

private theorem typedEq {G : Context} (s : Slots G) : Core.Check G.1 G.2 (eq A x y) P := by
  have hd : Core.Check G.1 G.2 (.const 170 [u]) QuotientPackage.eqType :=
    baseFull (.check_const _ _ 0 _ _ _ rfl s.eq eqLevels ⟨rfl,rfl⟩)
  have f₁ := appCheck (Γ := G) (B := .pi (.bvar 0) (.pi (.bvar 1) P)) hd (typeA G) rfl (by decide) ⟨rfl,rfl⟩
  have f₂ := appCheck (Γ := G) (B := .pi A P) f₁ (typeX G) rfl (by decide) ⟨rfl,rfl⟩
  exact appCheck (Γ := G) (B := P) f₂ (typeY G) rfl (by decide) ⟨rfl,rfl⟩

private theorem typeTest {G : Context} (s : Slots G) : Core.Check G.1 G.2 (test f x y) choice := by
  have ff : Core.Check G.1 G.2 f (.pi A N) := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
  have a := appCheck (Γ := G) (B := N) ff (typeX G) rfl (by decide) ⟨rfl,rfl⟩
  have b := appCheck (Γ := G) (B := N) ff (typeY G) rfl (by decide) ⟨rfl,rfl⟩
  have hc := appCheck (Γ := G) (B := .pi N choice) (fixedConst s.beq rfl rfl rfl) a rfl (by decide) ⟨rfl,rfl⟩
  exact appCheck (Γ := G) (B := choice) hc b rfl (by decide) ⟨rfl,rfl⟩

private theorem betaMotive {G : Context} (i : Nat) :
    Core.DefEq G.1 G.2 P (.app motive (.const i [])) true := by
  have red : Core.Red G.1 G.2 (.app motive (.const i [])) P := Recursive.betaStepRow rfl ⟨rfl,rfl⟩
  exact baseFull (.defeq_symm _ _ true true (baseFull (.defeq_red _ _ _ true true false red
    (fun h => nomatch h) (fun _ => rfl)
    (fun _ => .shape_other _ _ [] (.spine_head _ (fun _ _ h => nomatch h)) trivial)
    ⟨rfl,rfl,.inr rfl⟩)) ⟨rfl,rfl,.inr rfl⟩)

private theorem typedResult {G : Context} (s : Slots G) :
    Core.Check G.1 G.2 (result f x y) (.app motive (test f x y)) := by
  have hm : Core.Check G.1 G.2 motive (.pi choice (.sort L)) :=
    lamCheck (Γ := G) (d := 0) (D := choice) (b := P) (NatBoolCases.BoolType G s.bool)
      (baseFull (.check_sort _ ⟨rfl,rfl⟩)) (by decide) ⟨rfl,rfl⟩ True.intro (by decide)
  have hc : Core.Check G.1 G.2 (.const 18 [L]) recTypeAt :=
    baseFull (.check_const _ _ 0 _ _ _ rfl s.bool.recursor recLevels ⟨rfl,rfl⟩)
  have g := appCheck (Γ := G) (B := .pi (.app (.bvar 0) left) (.pi (.app (.bvar 1) right)
    (.pi choice (.app (.bvar 3) (.bvar 0))))) hc hm rfl (by decide) ⟨rfl,rfl⟩
  have h := appCheckC (Γ := G) (B := .pi (.app motive right) (.pi choice (.app motive (.bvar 0))))
    g (fixedConst s.falseTy rfl rfl rfl) (fun _ => betaMotive 16) rfl (by decide) ⟨rfl,rfl⟩
  have rr := appCheckC (Γ := G) (B := .pi choice (.app motive (.bvar 0))) h
    (fixedConst s.trueTy rfl rfl rfl) (fun _ => betaMotive 17) rfl (by decide) ⟨rfl,rfl⟩
  exact appCheck (Γ := G) (B := .app motive (.bvar 0)) rr (typeTest s) rfl (by decide) ⟨rfl,rfl⟩

theorem formed {G : Context} (s : Slots G) : HasSort G declType .zero := by
  have hR : Core.Check G.1 G.2 (.pi (eq A x y) (result f x y)) P := by
    refine baseFull (.check_pi _ _ _ _ _ 4 _ _ _ (by decide) (.inst_skip _ _ _ rfl (by decide))
      (typedEq s) (.inl rfl) (typedResult s) (.inr (Recursive.betaStepRow rfl ⟨rfl,rfl⟩))
      (.limax_zero_r _) ⟨rfl,rfl⟩)
  have hY := piAt (Γ := G) (d := 3) (typeA G) hR (.limax_zero_r _) (by decide) (by decide) rfl rfl
  have hX := piAt (Γ := G) (d := 2) (typeA G) hY (.limax_zero_r _) (by decide) (by decide) rfl rfl
  have hFn : Core.Check G.1 G.2 (.pi A N) (.sort (.max u L)) := by
    -- At a positive codomain the rule computes max, with the level
    -- forms preserved by the same construction used for the family.
    change Core.Check G.1 G.2 (.pi A N) (.sort (.max u L))
    exact piCheck (Γ := G) (B := N) (typeA G) (checkN s.nat) (by familyImaxFact) rfl
  have hF := piAt (Γ := G) (d := 1) hFn hX (.limax_zero_r _) (by decide) (by decide) rfl rfl
  exact ⟨_,piAt (Γ := G) (d := 0) (baseFull (.check_sort _ ⟨rfl,rfl⟩)) hF
    (.limax_zero_r _) (by decide) (by decide) rfl rfl,.inl rfl⟩

theorem proxyStep {G : Context} {auth : Point → Prop} (n : Slots G) (fresh : Fresh G 193)
    (matchAuth : auth proxy) : PointStep auth G proxy (publishPoint G proxy) :=
  WitnessTheoremProxy.assumptionStep fresh ⟨rfl,rfl,by decide⟩ (formed n) matchAuth

theorem step {G : Context} {auth : Point → Prop} (n : Slots G) (fresh : Fresh G 192)
    (ty : G.1.constType 193 1 declType 0) (matchAuth : auth point) :
    PointStep auth G point (publishPoint G point) :=
  WitnessTheoremProxy.theoremStep fresh ⟨rfl,rfl,by decide⟩ (formed n) rfl ty
    declLevels ⟨rfl,rfl,by decide⟩ matchAuth

private def reference : Reserved.History := fun i =>
  match i with
  | 0 => some ConLeche.natName
  | 15 => some ConLeche.boolName
  | 18 => some (ConLeche.boolName.str "rec")
  | 26 => some ConLeche.natBeqName
  | 150 => some NatTrueFamily.name
  | 153 => some ConLeche.falseName
  | 170 => some ConLeche.eqName
  | _ => none

set_option maxRecDepth 100000 in
theorem authenticated : Reserved.pointMatches reference point = true := by decide

end VLean.TermAdmission.NatDivNoConfusion
