/- Specialize the checked well-founded fixpoint to two Nat arguments.
   Its measure projects the first argument with the exported PSigma matcher. -/
import Proof.TermAdmission.NatWitnessPSigmaNat
import Proof.TermAdmission.NatWitnessFixPoint

set_option autoImplicit false
set_option linter.unusedSimpArgs false
namespace VLean.TermAdmission.NatWitnessPairFix
open Core Core.Admission Core.Families Core.Families.Example
open Core.Recursive (baseFull)
open Core.Families.Example.Natural (N L)
open NatWitnessPSigmaNat (pairs pair cases fibers minorType)
open NatWitnessFixTypes (result recur worker fixTypeAt)
open NatAddWitnessCases (checkN)
open NatAddWitnessCases.MatchOne (appCheckC piDefEq)
open NatAddWitness.PUnitBlock (piAt)
open EqualityElimination (lamCheck)

def M : Expr := .lam pairs N
def pick : Expr := .lam N (.lam N (.bvar 1))
def size : Expr := .lam pairs (cases L M (.bvar 0) pick)
def workerType := worker L pairs M size
def recArg (x : Expr) := recur L pairs M size x

structure Slots (G : Context) : Prop where
  pairs : NatWitnessPSigmaNat.Slots G
  fix : G.1.constType 243 2 (fixTypeAt (.param 0) (.param 1)) 0

def namedM (x : Expr) : Expr := .app M x

theorem typedMI {G : Context} (s : Slots G) : Core.Check G.1 G.2 M (result pairs L) :=
  lamCheck (Γ := G) (d := 0) (D := pairs) (b := N) (T := .sort L)
    (NatWitnessPSigmaNat.typePairs s.pairs) (checkN s.pairs.nat) (by decide) ⟨rfl,rfl⟩ trivial (by decide)

theorem MRed {G : Context} (a : Expr) (ca : a.lbr = 0) : Core.Red G.1 G.2 (namedM a) N :=
  Recursive.betaStepRow (by simp [namedM,M,Recursive.betaStep,Recursive.openOne,N])
    ⟨by simp [namedM,Expr.lbr,M,pairs,fibers,apps,N,ca],rfl⟩

theorem fromM {G : Context} (s : Slots G) (a : Expr) (ca : a.lbr = 0) :
    Core.DefEq G.1 G.2 (namedM a) N true :=
  baseFull (.defeq_red _ _ _ true true false (MRed a ca) (fun h => nomatch h) (fun _ => rfl)
    (fun _ => NatWitnessPSigmaNat.nShape s.pairs)
    ⟨by simp [namedM,Expr.lbr,M,pairs,fibers,apps,N,ca],rfl,.inr rfl⟩)

theorem toM {G : Context} (s : Slots G) (a : Expr) (ca : a.lbr = 0) :
    Core.DefEq G.1 G.2 N (namedM a) true :=
  baseFull (.defeq_symm _ _ true true (fromM s a ca)
    ⟨rfl,by simp [namedM,Expr.lbr,M,pairs,fibers,apps,N,ca],.inr rfl⟩)

private def a := Expr.fvar 0 N
private def b := Expr.fvar 1 N
private def p := Expr.fvar 0 pairs
private theorem vN (G : Context) (i : Nat) : Core.Check G.1 G.2 (.fvar i N) N :=
  baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)

private theorem pickTyped {G : Context} (s : Slots G) : Core.Check G.1 G.2 pick (.pi N (.pi N N)) := by
  have v := lamCheck (Γ := G) (d := 1) (D := N) (b := a) (T := N) (checkN s.pairs.nat)
    (vN G 0) (by decide) ⟨rfl,rfl⟩ (by simp [agrees,N]) (by decide)
  exact lamCheck (Γ := G) (d := 0) (D := N) (b := .lam N (.bvar 1)) (checkN s.pairs.nat)
    v (by decide) ⟨rfl,rfl⟩ (by simp [agrees,N,Example.bind]) (by decide)

private theorem pickConv {G : Context} (s : Slots G) :
    Core.DefEq G.1 G.2 (.pi N (.pi N N)) (minorType M) true := by
  apply piDefEq (d := 0) (by decide) (by decide) (by decide) (by decide) rfl rfl
  exact baseFull (.defeq_pi N (.app fibers a) N (namedM (pair a (.bvar 0))) N (namedM (pair a b))
    1 true true (fun _ => NatWitnessPSigmaNat.toFiber s.pairs a rfl)
    (by decide) (by decide) (plugCorrect _ rfl _ 0 (by decide)) (plugCorrect _ rfl _ 0 (by decide))
    (fun _ => toM s (pair a b) rfl) ⟨rfl,rfl,.inr rfl⟩)

theorem sizeTyped {G : Context} (s : Slots G) :
    Core.Check G.1 G.2 size (.pi pairs (namedM (.bvar 0))) := by
  have tp : Core.Check G.1 G.2 p pairs := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
  have f : Core.Check G.1 G.2 (.const 233 [L,L,L]) (NatWitnessPSigmaNat.casesAtOne L) :=
    baseFull (.check_const _ _ 0 _ _ _ rfl s.pairs.cases (NatWitnessPSigmaNat.casesLevels L) ⟨rfl,rfl⟩)
  have f₁ := appCheck (Γ := G) (A := .sort L) (B := _) f (checkN s.pairs.nat) rfl (by decide) ⟨rfl,rfl⟩
  have f₂ := appCheck (Γ := G) (A := .pi N (.sort L)) (B := _) f₁ (NatWitnessPSigmaNat.fiberTyped s.pairs)
    rfl (by decide) ⟨rfl,rfl⟩
  have f₃ := appCheck (Γ := G) (A := result pairs L)
    (B := .pi pairs (.pi (minorType (.bvar 3)) (.app (.bvar 2) (.bvar 1)))) f₂ (typedMI s)
    rfl (by decide) ⟨rfl,rfl⟩
  have f₄ := appCheck (Γ := G) (A := pairs) (B := .pi (minorType M) (namedM (.bvar 1))) f₃ tp
    rfl (by decide) ⟨rfl,rfl⟩
  have full : Core.Check G.1 G.2 (cases L M p pick) (namedM p) :=
    appCheckC (Γ := G) (A := minorType M) (A' := .pi N (.pi N N)) (B := namedM p) f₄
      (pickTyped s) (fun _ => pickConv s) rfl (by decide) ⟨rfl,rfl⟩
  exact lamCheck (Γ := G) (d := 0) (D := pairs) (b := cases L M (.bvar 0) pick)
    (NatWitnessPSigmaNat.typePairs s.pairs) full (by decide) ⟨rfl,rfl⟩
    (by simp [agrees,M,p,Example.bind,pairs,fibers,apps,N,namedM]) (by decide)

theorem sizeConv {G : Context} (s : Slots G) :
    Core.DefEq G.1 G.2 (.pi pairs (namedM (.bvar 0))) (NatWitnessFixTypes.measure pairs) true :=
  piDefEq (d := 0) (by decide) (by decide) (by decide) (by decide) rfl rfl (fromM s p rfl)

private theorem levels : LInstS (fixTypeAt (.param 0) (.param 1)) [L,L] (fixTypeAt L L) := by
  unfold fixTypeAt result NatWitnessFixTypes.measure NatWitnessFixTypes.workerBody NatWitnessFixTypes.inv apps
  repeat' first
  | exact .linsts_skip _ _ rfl rfl
  | exact .lget_prev [_] _ _ 0 (by decide) (.lget_last [] _ _ rfl)
  | exact .lget_last [_] _ _ rfl
  | exact .linstls_skip _ _ rfl
  | refine LInstAS.linstas_snoc [] [] _ _ _ (.linstas_nil _) ?_
  | refine LInstAS.linstas_snoc [_] [_] _ _ _ ?_ ?_
  | apply LInstS.linsts_pi <;> try rfl
  | apply LInstS.linsts_app <;> try rfl
  | apply LInstS.linsts_sort <;> try rfl
  | apply LInstS.linsts_const <;> try rfl
  | apply LInstLS.linstls_param

def fixCall (f : Expr) := apps (.const 243 [L,L]) [pairs,M,size,f]

theorem typedFix {G : Context} (s : Slots G) {f : Expr} (tf : Core.Check G.1 G.2 f workerType)
    (cf : f.lbr = 0) : Core.Check G.1 G.2 (fixCall f) (.pi pairs (namedM (.bvar 0))) := by
  have c : Core.Check G.1 G.2 (.const 243 [L,L]) (fixTypeAt L L) :=
    baseFull (.check_const _ _ 0 _ _ _ rfl s.fix levels ⟨rfl,rfl⟩)
  have p := appCheck (Γ := G) (A := .sort L) (B := _) c (NatWitnessPSigmaNat.typePairs s.pairs)
    rfl (by decide) ⟨rfl,rfl⟩
  have q := appCheck (Γ := G) (A := result pairs L) (B := _) p (typedMI s)
    rfl (by decide) ⟨rfl,rfl⟩
  have r := appCheckC (Γ := G) (A := NatWitnessFixTypes.measure pairs) (A' := .pi pairs (namedM (.bvar 0)))
    (B := .pi (worker L pairs M (.bvar 2)) (.pi pairs (namedM (.bvar 0)))) q (sizeTyped s)
    (fun _ => sizeConv s) rfl (by decide) ⟨rfl,rfl⟩
  exact appCheck (Γ := G) (A := workerType) (B := .pi pairs (namedM (.bvar 0))) r tf cf (by decide)
    ⟨by simp [Expr.lbr,cf,pairs,M,size,apps,N,fibers,cases,pick],by simp [Expr.lbr,plug,pairs,fibers,apps,N,M,namedM,cf]⟩

end VLean.TermAdmission.NatWitnessPairFix
