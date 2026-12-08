/- The exact Nat.shiftLeft helper reuses the binary structural fold.
Class operations are read through typed slots, while the actual declaration
records determine the identities during admission. -/
import Proof.TermAdmission.NatAddWitnessHelper
import Proof.TermAdmission.NatMulMatch

set_option autoImplicit false
set_option linter.unusedSimpArgs false
namespace VLean.TermAdmission.NatShiftHelper
open Core Core.Admission Core.Families CoreSoundness
open Core.Recursive (baseFull)
open Core.Families.Example
open Core.Families.Example.Natural (N S L)
open EqualityElimination (lamCheck)
open NatAddPoint (helperType belowAt motive result addType)
open NatAddWitnessCases (checkN checkS fixedConst)
open NatAddWitnessCases.MatchOne (appCheckC piDefEq)
open NatAddHelper (matchMotive predecessor BelowSuccAt)
open NatMulMatch (numZero matchType)

private def adds (a b : Expr) : Expr := .app (.app (.const 16 []) a) b
structure ClassSlots where
  hMul : Nat
  instHMul : Nat
  instMulNat : Nat

def twice (p : ClassSlots) (a : Expr) :=
  apps (.const p.hMul [.zero,.zero,.zero])
    [N,N,N,apps (.const p.instHMul [.zero]) [N,.const p.instMulNat []],
      NatWitnessOfNat.numeral 2,a]

def zeroBranch := Expr.lam N (.lam (belowAt numZero) (.bvar 1))
def succBranch (p : ClassSlots) := Expr.lam N (.lam N (.lam (belowAt (.app S (.bvar 0)))
  (.app (.proj 7 0 (.bvar 0)) (twice p (.bvar 2)))))
def matchApp (p : ClassSlots) (a k : Expr) := apps (.const 100 [L]) [matchMotive,a,k,zeroBranch,succBranch p]

def helperValue (p : ClassSlots) : Expr := .lam N (.lam (belowAt (.bvar 0)) (.lam N
  (.app (matchApp p (.bvar 0) (.bvar 2)) (.bvar 1))))
def point (p : ClassSlots) : Point := ⟨101,ConLeche.natShiftLeftName.str "_f",0,helperType,.definition (helperValue p)⟩

structure Slots (G : Context) (p : ClassSlots) : Prop where
  basis : NatAddHelper.Slots G
  matchTy : G.1.constType 100 1 matchType 0
  numeral : Core.Check G.1 G.2 numZero N
  twice : ∀ a, Core.Check G.1 G.2 a N → a.lbr = 0 → Core.Check G.1 G.2 (twice p a) N

private theorem typeZero {G : Context} {p : ClassSlots} (s : Slots G p) :
    Core.Check G.1 G.2 zeroBranch (.pi N (.pi (belowAt numZero) N)) := by
  let a := Expr.fvar 0 N
  have ha : Core.Check G.1 G.2 a N := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
  have inside := lamCheck (Γ := G) (d := 1) (D := belowAt numZero) (b := a)
    (NatAddHelper.typeBelow s.basis s.numeral rfl) ha (by decide)
    ⟨rfl,rfl⟩ (by simp [agrees,N]) (by decide)
  exact lamCheck (Γ := G) (d := 0) (D := N) (b := .lam (belowAt numZero) (.bvar 1))
    (checkN s.basis.nat) inside (by decide) ⟨rfl,rfl⟩
    (by simp [agrees,Example.bind,belowAt,motive,result,N,numZero,NatWitnessOfNat.numeral,apps,a]) (by decide)

private def predResult := Expr.app motive predecessor
private def succBelow := belowAt (.app S predecessor)
private def ih := Expr.fvar 2 succBelow

private theorem typeSucc {G : Context} {p : ClassSlots} (s : Slots G p) (red : BelowSuccAt G) :
    Core.Check G.1 G.2 (succBranch p) (.pi N (.pi N (.pi (belowAt (.app S (.bvar 0))) N))) := by
  let a := Expr.fvar 0 N
  have ha : Core.Check G.1 G.2 a N := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
  have hk : Core.Check G.1 G.2 predecessor N := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
  have hs := appCheck (Γ := G) (B := N) (checkS s.basis.nat) hk rfl (by decide) ⟨rfl,rfl⟩
  have hcall : Core.Check G.1 G.2 (.app (.proj 7 0 ih) (twice p a)) N :=
    baseFull (.check_app _ _ _ _ _ _ _ (NatAddHelper.typeProjection s.basis red)
      (.inr (Recursive.betaStepRow rfl ⟨rfl,rfl⟩)) (s.twice a ha rfl) (fun ne => (ne rfl).elim)
      (.inst_skip _ _ _ rfl (by decide)) ⟨rfl,rfl⟩)
  have inner := lamCheck (Γ := G) (d := 2) (D := succBelow)
    (b := .app (.proj 7 0 (.bvar 0)) (twice p a))
    (NatAddHelper.typeBelow s.basis hs rfl) hcall (by change 2 ≤ 2; decide) ⟨rfl,rfl⟩ (by simp [agrees,N]) (by decide)
  have mid := lamCheck (Γ := G) (d := 1) (D := N)
    (b := .lam (belowAt (.app S (.bvar 0))) (.app (.proj 7 0 (.bvar 0)) (twice p a)))
    (checkN s.basis.nat) inner (by change 1 ≤ 1; decide) ⟨rfl,rfl⟩
    (by simp [agrees,Example.bind,succBelow,belowAt,motive,result,predecessor,S,N,twice,apps,NatWitnessOfNat.numeral]) (by decide)
  exact lamCheck (Γ := G) (d := 0) (D := N) (b := .lam N (.lam (belowAt (.app S (.bvar 0)))
    (.app (.proj 7 0 (.bvar 0)) (twice p (.bvar 2)))))
    (checkN s.basis.nat) mid (by change 0 ≤ 0; decide) ⟨rfl,rfl⟩
    (by simp [agrees,Example.bind,succBelow,belowAt,motive,result,predecessor,S,N,twice,apps,NatWitnessOfNat.numeral]) (by decide)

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

private def matchAt :=
  Expr.pi (.pi N (.pi N (.sort L))) (.pi N (.pi N
    (.pi NatMulMatch.h1T (.pi NatAddWitnessCases.MatchOne.h2T
      (.app (.app (.bvar 4) (.bvar 3)) (.bvar 2))))))

private theorem matchLevels : LInstS matchType [L] matchAt := by
  unfold matchAt matchType NatAddWitnessCases.MatchOne.moTy
  levelsAtOne

private def motiveAt (a k : Expr) := Expr.app (.app matchMotive a) k
private def zeroExpected := Expr.pi N (motiveAt (.bvar 0) numZero)
private def succExpected := Expr.pi N (.pi N (motiveAt (.bvar 1) (.app S (.bvar 0))))

private theorem zeroConv {G : Context} :
    Core.DefEq G.1 G.2 (.pi N (.pi (belowAt numZero) N)) zeroExpected true := by
  apply piDefEq (d := 0) (by decide) (by decide) (by decide) (by decide) rfl rfl
  apply baseFull
  exact .defeq_symm _ _ true true
    (baseFull (.defeq_red _ _ _ true true false (Recursive.betaChainRow (k := 1) rfl rfl)
      (fun h => nomatch h) (fun _ => rfl)
      (fun _ => .shape_other _ _ [] (.spine_head _ (fun _ _ h => nomatch h)) trivial)
      ⟨rfl,rfl,.inr rfl⟩)) ⟨rfl,rfl,.inr rfl⟩

private theorem succConv {G : Context} :
    Core.DefEq G.1 G.2 (.pi N (.pi N (.pi (belowAt (.app S (.bvar 0))) N))) succExpected true := by
  apply piDefEq (d := 0) (by decide) (by decide) (by decide) (by decide) rfl rfl
  apply piDefEq (d := 1) (by decide) (by decide) (by decide) (by decide) rfl rfl
  apply baseFull
  exact .defeq_symm _ _ true true
    (baseFull (.defeq_red _ _ _ true true false (Recursive.betaChainRow (k := 1) rfl rfl)
      (fun h => nomatch h) (fun _ => rfl)
      (fun _ => .shape_other _ _ [] (.spine_head _ (fun _ _ h => nomatch h)) trivial)
      ⟨rfl,rfl,.inr rfl⟩)) ⟨rfl,rfl,.inr rfl⟩

private def k0 := Expr.fvar 0 N
private def a2 := Expr.fvar 2 N

private theorem checkedMatch {G : Context} {p : ClassSlots} (s : Slots G p) (red : BelowSuccAt G) :
    Core.Check G.1 G.2 (matchApp p a2 k0) (motiveAt a2 k0) := by
  have hc : Core.Check G.1 G.2 (.const 100 [L]) matchAt :=
    baseFull (.check_const _ _ 0 _ _ _ rfl s.matchTy matchLevels ⟨rfl,rfl⟩)
  have f := appCheck (Γ := G) (B := .pi N (.pi N
    (.pi NatMulMatch.h1T (.pi NatAddWitnessCases.MatchOne.h2T
      (.app (.app (.bvar 4) (.bvar 3)) (.bvar 2)))))) hc
    (NatAddHelper.typeMatchMotive s.basis) rfl (by decide) ⟨rfl,rfl⟩
  have g := appCheck (Γ := G) (B := .pi N (.pi zeroExpected (.pi succExpected (motiveAt (.bvar 3) (.bvar 2)))))
    (x := a2) f (baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)) rfl (by decide) ⟨rfl,rfl⟩
  have i := appCheck (Γ := G) (B := .pi zeroExpected (.pi succExpected (motiveAt a2 (.bvar 2))))
    (x := k0) g (baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)) rfl (by decide) ⟨rfl,rfl⟩
  have j := appCheckC (Γ := G) (B := .pi succExpected (motiveAt a2 k0)) i (typeZero s)
    (fun _ => zeroConv) rfl (by decide) ⟨rfl,rfl⟩
  exact appCheckC (Γ := G) (B := motiveAt a2 k0) j (typeSucc s red)
    (fun _ => succConv) rfl (by decide) ⟨rfl,rfl⟩

theorem checkedBody {G : Context} {p : ClassSlots} (s : Slots G p) (red : BelowSuccAt G) :
    Core.Check G.1 G.2 (helperValue p) helperType := by
  let belowK := belowAt k0
  let step := Expr.fvar 1 belowK
  have hstep : Core.Check G.1 G.2 step belowK := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
  have happ : Core.Check G.1 G.2 (.app (matchApp p a2 k0) step) N :=
    baseFull (.check_app _ _ _ _ _ _ _ (checkedMatch s red)
      (.inr (Recursive.betaChainRow (k := 1) rfl rfl)) hstep (fun ne => (ne rfl).elim)
      (.inst_skip _ _ _ rfl (by decide)) ⟨rfl,rfl⟩)
  have inner := lamCheck (Γ := G) (d := 2) (D := N) (b := .app (matchApp p (.bvar 0) k0) step)
    (checkN s.basis.nat) happ (by change 2 ≤ 2; decide) ⟨rfl,rfl⟩ (by simp [agrees,N]) (by decide)
  have major : Core.Check G.1 G.2 k0 N := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
  have mid := lamCheck (Γ := G) (d := 1) (D := belowK) (b := .lam N
    (.app (matchApp p (.bvar 0) k0) (.bvar 1)))
    (NatAddHelper.typeBelow s.basis major rfl) inner (by change 1 ≤ 1; decide) ⟨rfl,rfl⟩ (by simp [agrees,Example.bind,N]) (by decide)
  exact lamCheck (Γ := G) (d := 0) (D := N) (b := .lam (belowAt (.bvar 0)) (.lam N
    (.app (matchApp p (.bvar 0) (.bvar 2)) (.bvar 1))))
    (checkN s.basis.nat) mid (by change 0 ≤ 0; decide) ⟨rfl,rfl⟩
    (by simp [agrees,Example.bind,belowK,k0,belowAt,motive,result,N]) (by decide)

theorem step {G : Context} {p : ClassSlots} (s : Slots G p) (red : BelowSuccAt G) {prior : List Declaration}
    (fresh : Fresh G (point p).index) :
    PointStep (fun p => p.name ∈ Reserved.protectedNames → Reserved.pointMatches (canonical prior) p = true)
      G (point p) (publishPoint G (point p)) := by
  refine .admit fresh (fun h => ((by decide : ConLeche.natShiftLeftName.str "_f" ∉ Reserved.protectedNames) h).elim)
    ⟨rfl,rfl,by change 0 ≤ 0; decide⟩ L (NatAddHelper.formed s.basis) ?_ ?_
  · intro w e
    have same : helperValue p = w := Option.some.inj e
    subst w
    exact ⟨⟨rfl,rfl,by change 0 ≤ 0; decide⟩,_,checkedBody s red,.inl rfl⟩
  · intro _ h
    contradiction

end VLean.TermAdmission.NatShiftHelper
