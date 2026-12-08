/- The compiler-generated step for Nat.sub. Its successor arm applies Nat.pred to the first field
of the canonical PProd computed by Nat.below; its zero arm is stated at the exported numeral. -/
import Proof.TermAdmission.NatAddWitnessAdd
import Proof.TermAdmission.NatSubWitnessMatch
import Proof.TermAdmission.NatPredWitnessPoint

set_option autoImplicit false
namespace VLean.TermAdmission.NatSubHelper
open Core Core.Admission Core.Families CoreSoundness
open Core.Recursive (baseFull)
open Core.Families.Example
open Core.Families.Example.Natural (N Z S L U)
open EqualityElimination (lamCheck)
open NatAddPoint (helperType belowAt motive result)
open NatAddWitnessCases (NatSlots checkN checkZ checkS)
open NatAddWitnessCases.MatchOne (appCheckC piDefEq)
open NatPredMatch (zeroNum checkZeroNum)
open NatSubMatch (matchType)
open CoreSoundness.IotaWitness (spine)

def matchMotive := Expr.lam N (.lam N (.pi (belowAt (.bvar 0)) N))
def zeroBranch := Expr.lam N (.lam (belowAt zeroNum) (.bvar 1))
def succBranch := Expr.lam N (.lam N (.lam (belowAt (.app S (.bvar 0)))
  (.app (.const 37 []) (.app (.proj 7 0 (.bvar 0)) (.bvar 2)))))
def matchApp (a k : Expr) := Expr.app (.app (.app (.app (.app (.const 40 [L]) matchMotive) a) k) zeroBranch) succBranch

def helperValue : Expr := .lam N (.lam (belowAt (.bvar 0)) (.lam N
  (.app (matchApp (.bvar 0) (.bvar 2)) (.bvar 1))))
def point : Point := ⟨38,ConLeche.natSubName.str "_f",0,helperType,.definition helperValue⟩

private abbrev belowType := Expr.pi (.pi N (.sort L)) (.pi N (.sort L))

structure Slots (G : Context) : Prop where
  base : NatPredMatch.Slots G
  predTy : G.1.constType 37 0 NatPredPoint.predType 0
  belowTy : G.1.constType 10 1 NatAddBelow.declType 0
  matchTy : G.1.constType 40 1 matchType 0
  prodTy : G.1.constType 7 2 StructuralShape.pprodFormer 0
  mkTy : G.1.constType 8 2 (StructuralShape.pprodCtor 7) 0
  univs : G.2.universeCount 7 = 2
  parent : G.2.ctorOf 8 7 0
  fields : G.2.ctorData 8 2 2 0
  ind : G.2.indData 7 2 0 1 0

def prod (a b : Expr) := Expr.app (.app (.const 7 [L,L]) a) b
def predecessor : Expr := .fvar 1 N

/-- Only one open major is needed for the successor branch's projection.
Its second parameter is the residual recursive Nat.rec on the local. -/
def BelowSuccAt (G : Context) : Prop :=
  ∃ residual, residual.lbr = 0 ∧
    Core.Red G.1 G.2 (belowAt (.app S predecessor)) (prod (.app motive predecessor) residual)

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

private theorem belowLevels : LInstS NatAddBelow.declType [L] belowType := by
  unfold NatAddBelow.declType NatAddBelow.motiveTy NatAddBelow.carrier NatAddBelow.resultLevel belowType
  levelsAtOne

theorem typeMotive {G : Context} (s : NatSlots G) :
    Core.Check G.1 G.2 motive (.pi N (.sort L)) :=
  lamCheck (Γ := G) (d := 0) (D := N) (b := result) (T := .sort L) (checkN s)
    (piCheck (Γ := G) (B := N) (checkN s) (checkN s) (.limax_same _) rfl)
    (by decide) ⟨rfl,rfl⟩ trivial (by decide)

theorem typeBelow {G : Context} (s : Slots G) {k : Expr}
    (hk : Core.Check G.1 G.2 k N) (cl : k.lbr = 0) :
    Core.Check G.1 G.2 (belowAt k) (.sort L) := by
  have hc : Core.Check G.1 G.2 (.const 10 [L]) belowType :=
    baseFull (.check_const _ _ 0 _ _ _ rfl s.belowTy belowLevels ⟨rfl,rfl⟩)
  have h := appCheck (Γ := G) (B := .pi N (.sort L)) hc (typeMotive s.base.nat) rfl (by decide) ⟨rfl,rfl⟩
  exact appCheck (Γ := G) (B := .sort L) h hk cl (by decide)
    ⟨by change max 0 k.lbr = 0; simp [cl],rfl⟩

theorem formed {G : Context} (s : Slots G) : HasSort G helperType L := by
  have k : Core.Check G.1 G.2 (.fvar 0 N) N := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
  have body := piCheck (Γ := G) (B := N) (checkN s.base.nat) (checkN s.base.nat) (.limax_same _) rfl
  have inner := piCheck (Γ := G) (B := result) (typeBelow s k rfl) body (.limax_same _) rfl
  exact ⟨_,piCheck (Γ := G) (B := .pi (belowAt (.bvar 0)) result)
    (checkN s.base.nat) inner (.limax_same _) rfl,.inl rfl⟩

private theorem typeMatchMotive {G : Context} (s : Slots G) :
    Core.Check G.1 G.2 matchMotive (.pi N (.pi N (.sort L))) := by
  have k : Core.Check G.1 G.2 (.fvar 1 N) N := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
  have rc := piCheck (Γ := G) (B := N) (typeBelow s k rfl) (checkN s.base.nat) (.limax_same _) rfl
  have inn := lamCheck (Γ := G) (d := 1) (D := N) (b := .pi (belowAt (.bvar 0)) N)
    (T := .sort L) (checkN s.base.nat) rc (by decide) ⟨rfl,rfl⟩ trivial (by decide)
  exact lamCheck (Γ := G) (d := 0) (D := N) (b := .lam N (.pi (belowAt (.bvar 0)) N))
    (checkN s.base.nat) inn (by decide) ⟨rfl,rfl⟩ (by simp [agrees,Example.bind,N]) (by decide)

private theorem typeZero {G : Context} (s : Slots G) :
    Core.Check G.1 G.2 zeroBranch (.pi N (.pi (belowAt zeroNum) N)) := by
  have n : Core.Check G.1 G.2 (.fvar 0 N) N := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
  have inner := lamCheck (Γ := G) (d := 1) (D := belowAt zeroNum) (b := .fvar 0 N)
    (typeBelow s (checkZeroNum s.base) rfl) n (by decide) ⟨rfl,rfl⟩ (by simp [agrees,N]) (by decide)
  exact lamCheck (Γ := G) (d := 0) (D := N) (b := .lam (belowAt zeroNum) (.bvar 1))
    (checkN s.base.nat) inner (by decide) ⟨rfl,rfl⟩
    (by simp [agrees,Example.bind,belowAt,motive,result,N,Z,zeroNum,NatWitnessOfNat.numeral,apps,List.foldl]) (by decide)

private theorem lfirst : LInstLS (.param 0) [L,L] L :=
  .linstls_param _ _ _ (.lget_prev [L] _ _ 0 (by decide) (.lget_last [] _ _ rfl))
private theorem lsecond : LInstLS (.param 1) [L,L] L := .linstls_param _ _ _ (.lget_last [L] _ _ rfl)

private theorem prodLevels : LInstS StructuralShape.pprodFormer [L,L]
    (.pi (.sort L) (.pi (.sort L) (.sort L))) := by
  have res : LInstLS (.max (.max L (.param 0)) (.param 1)) [L,L] L :=
    .linstls_max _ _ _ _ _ _ (by decide)
      (.linstls_max _ _ _ _ _ _ (by decide) (.linstls_skip _ _ rfl) lfirst (.lmax_same _))
      lsecond (.lmax_same _)
  exact .linsts_pi _ _ _ _ _ rfl (.linsts_sort _ _ _ rfl lfirst)
    (.linsts_pi _ _ _ _ _ rfl (.linsts_sort _ _ _ rfl lsecond) (.linsts_sort _ _ _ rfl res))

private def mkShifted := Expr.pi (.sort L) (.pi (.sort L)
  (.pi (.bvar 1) (.pi (.bvar 1) (prod (.bvar 3) (.bvar 2)))))

private theorem mkLevels : LInstS (StructuralShape.pprodCtor 7) [L,L] mkShifted := by
  unfold StructuralShape.pprodCtor mkShifted prod
  repeat' first
  | exact .linsts_skip _ _ rfl rfl
  | exact .linsts_sort _ _ _ rfl lfirst
  | exact .linsts_sort _ _ _ rfl lsecond
  | exact .linsts_const _ _ _ _ rfl
      (.linstas_snoc [_] [_] _ _ _ (.linstas_snoc [] [] _ _ _ (.linstas_nil _) lfirst) lsecond)
  | apply LInstS.linsts_pi <;> try rfl
  | apply LInstS.linsts_app <;> try rfl

private def predResult := Expr.app motive predecessor
private def succBelow := belowAt (.app S predecessor)
private def ih := Expr.fvar 2 succBelow

private theorem typeProjection {G : Context} (s : Slots G) (red : BelowSuccAt G) :
    Core.Check G.1 G.2 (.proj 7 0 ih) predResult := by
  obtain ⟨rest,cl,r⟩ := red
  let family := prod predResult rest
  have hf : Core.Infer G.1 G.2 (.const 7 [L,L]) (.pi (.sort L) (.pi (.sort L) (.sort L))) :=
    baseFull (.infer_const _ _ 0 _ _ _ rfl s.prodTy prodLevels ⟨rfl,rfl⟩)
  have ha := appInfer (Γ := G) (x := predResult) (B := .pi (.sort L) (.sort L)) hf rfl (by decide) ⟨rfl,rfl⟩
  have inf : Core.Infer G.1 G.2 family (.sort L) :=
    appInfer (Γ := G) (x := rest) (B := .sort L) ha cl (by decide)
      ⟨by change max 0 rest.lbr = 0; simp [cl],rfl⟩
  refine Recursive.deriveFull (.core (.check_proj _ _ _ _ ?_ ⟨rfl,rfl⟩))
  refine ⟨succBelow,family,StructuralShape.pprodCtor 7,mkShifted,8,2,0,0,[L,L],
    [predResult,rest],[],[],s.univs.symm,by decide,s.parent,spine 7 [L,L] [predResult,rest],
    rfl,mkLevels,baseFull (.check_fvar _ _ ⟨rfl,rfl⟩),.inr r,s.ind,s.fields,s.mkTy,?_,
    rfl,StructuralShape.pprodFormer,0,2,.max (.max L (.param 0)) (.param 1),s.prodTy,
    .inl ⟨.pi_tail_step _ _ _ _ (.pi_tail_step _ _ _ _ (.pi_tail_nil _)),rfl⟩⟩
  apply ProjectionRows.Result.proj_result_data predResult (.pi rest family)
  · exact ⟨_,L,inf,.inl rfl,rfl⟩
  · refine .proj_cursor_param [predResult] rest (.sort L)
      (.pi predResult (.pi (.bvar 1) (prod predResult (.bvar 2)))) _ ?_ (by simp)
      (plugCorrect [rest] (by simp [arrayLbr,cl]) _ 0 (by change (Expr.pi predResult (.pi (.bvar 1) (prod predResult (.bvar 2)))).lbr ≤ 1; decide))
    exact .proj_cursor_param [] predResult (.sort L) _ _ .proj_cursor_nil (by simp)
      (plugCorrect [predResult] rfl _ 0 (by decide))

private theorem typeSucc {G : Context} (s : Slots G) (red : BelowSuccAt G) :
    Core.Check G.1 G.2 succBranch (.pi N (.pi N (.pi (belowAt (.app S (.bvar 0))) N))) := by
  let a := Expr.fvar 0 N
  have ha : Core.Check G.1 G.2 a N := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
  have hk : Core.Check G.1 G.2 predecessor N := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
  have hs := appCheck (Γ := G) (B := N) (checkS s.base.nat) hk rfl (by decide) ⟨rfl,rfl⟩
  have hcall : Core.Check G.1 G.2 (.app (.proj 7 0 ih) a) N :=
    baseFull (.check_app _ _ _ _ _ _ _ (typeProjection s red)
      (.inr (Recursive.betaStepRow rfl ⟨rfl,rfl⟩)) ha (fun ne => (ne rfl).elim)
      (.inst_skip _ _ _ rfl (by decide)) ⟨rfl,rfl⟩)
  have predC : Core.Check G.1 G.2 (.const 37 []) NatPredPoint.predType :=
    NatAddWitnessCases.fixedConst s.predTy rfl rfl rfl
  have h : Core.Check G.1 G.2 (.app (.const 37 []) (.app (.proj 7 0 ih) a)) N :=
    appCheck (Γ := G) (B := N) predC hcall rfl (by decide) ⟨rfl,rfl⟩
  have inner := lamCheck (Γ := G) (d := 2) (D := succBelow)
    (b := .app (.const 37 []) (.app (.proj 7 0 (.bvar 0)) a))
    (typeBelow s hs rfl) h (by decide) ⟨rfl,rfl⟩ (by simp [agrees,N]) (by decide)
  have mid := lamCheck (Γ := G) (d := 1) (D := N)
    (b := .lam (belowAt (.app S (.bvar 0))) (.app (.const 37 []) (.app (.proj 7 0 (.bvar 0)) a)))
    (checkN s.base.nat) inner (by decide) ⟨rfl,rfl⟩
    (by simp [agrees,Example.bind,succBelow,belowAt,motive,result,predecessor,S,N]) (by decide)
  exact lamCheck (Γ := G) (d := 0) (D := N)
    (b := .lam N (.lam (belowAt (.app S (.bvar 0))) (.app (.const 37 []) (.app (.proj 7 0 (.bvar 0)) (.bvar 2)))))
    (checkN s.base.nat) mid (by decide) ⟨rfl,rfl⟩
    (by simp [agrees,Example.bind,succBelow,belowAt,motive,result,predecessor,S,N]) (by decide)

private def matchAt :=
  Expr.pi (.pi N (.pi N (.sort L))) (.pi N (.pi N
    (.pi NatSubMatch.h1T (.pi NatSubMatch.h2T
      (.app (.app (.bvar 4) (.bvar 3)) (.bvar 2))))))

private theorem matchLevels : LInstS matchType [L] matchAt := by
  unfold matchAt NatSubMatch.matchType NatMulMatch.matchType NatAddWitnessCases.MatchOne.moTy
    NatSubMatch.h1T NatSubMatch.h2T NatMulMatch.h1T NatAddWitnessCases.MatchOne.h2T
    NatMulMatch.numZero NatWitnessOfNat.numeral
  levelsAtOne

private def motiveAt (a k : Expr) := Expr.app (.app matchMotive a) k
private def zeroExpected := Expr.pi N (motiveAt (.bvar 0) zeroNum)
private def succExpected := Expr.pi N (.pi N (motiveAt (.bvar 1) (.app S (.bvar 0))))

private theorem zeroConv {G : Context} :
    Core.DefEq G.1 G.2 (.pi N (.pi (belowAt zeroNum) N)) zeroExpected true := by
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

private theorem checkedMatch {G : Context} (s : Slots G) (red : BelowSuccAt G) :
    Core.Check G.1 G.2 (matchApp a2 k0) (motiveAt a2 k0) := by
  have hc : Core.Check G.1 G.2 (.const 40 [L]) matchAt :=
    baseFull (.check_const _ _ 0 _ _ _ rfl s.matchTy matchLevels ⟨rfl,rfl⟩)
  have f := appCheck (Γ := G) (B := .pi N (.pi N
    (.pi NatSubMatch.h1T (.pi NatSubMatch.h2T
      (.app (.app (.bvar 4) (.bvar 3)) (.bvar 2)))))) hc
    (typeMatchMotive s) rfl (by decide) ⟨rfl,rfl⟩
  have g := appCheck (Γ := G) (B := .pi N (.pi zeroExpected (.pi succExpected (motiveAt (.bvar 3) (.bvar 2)))))
    (x := a2) f (baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)) rfl (by decide) ⟨rfl,rfl⟩
  have i := appCheck (Γ := G) (B := .pi zeroExpected (.pi succExpected (motiveAt a2 (.bvar 2))))
    (x := k0) g (baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)) rfl (by decide) ⟨rfl,rfl⟩
  have j := appCheckC (Γ := G) (B := .pi succExpected (motiveAt a2 k0)) i (typeZero s)
    (fun _ => zeroConv) rfl (by decide) ⟨rfl,rfl⟩
  exact appCheckC (Γ := G) (B := motiveAt a2 k0) j (typeSucc s red)
    (fun _ => succConv) rfl (by decide) ⟨rfl,rfl⟩

theorem checkedBody {G : Context} (s : Slots G) (red : BelowSuccAt G) :
    Core.Check G.1 G.2 helperValue helperType := by
  let belowK := belowAt k0
  let step := Expr.fvar 1 belowK
  have hstep : Core.Check G.1 G.2 step belowK := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
  have happ : Core.Check G.1 G.2 (.app (matchApp a2 k0) step) N :=
    baseFull (.check_app _ _ _ _ _ _ _ (checkedMatch s red)
      (.inr (Recursive.betaChainRow (k := 1) rfl rfl)) hstep (fun ne => (ne rfl).elim)
      (.inst_skip _ _ _ rfl (by decide)) ⟨rfl,rfl⟩)
  have inner := lamCheck (Γ := G) (d := 2) (D := N) (b := .app (matchApp (.bvar 0) k0) step)
    (checkN s.base.nat) happ (by decide) ⟨rfl,rfl⟩ (by simp [agrees,N]) (by decide)
  have major : Core.Check G.1 G.2 k0 N := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
  have mid := lamCheck (Γ := G) (d := 1) (D := belowK) (b := .lam N
    (.app (matchApp (.bvar 0) k0) (.bvar 1)))
    (typeBelow s major rfl) inner (by decide) ⟨rfl,rfl⟩ (by simp [agrees,Example.bind,N]) (by decide)
  exact lamCheck (Γ := G) (d := 0) (D := N) (b := .lam (belowAt (.bvar 0)) (.lam N
    (.app (matchApp (.bvar 0) (.bvar 2)) (.bvar 1))))
    (checkN s.base.nat) mid (by decide) ⟨rfl,rfl⟩
    (by simp [agrees,Example.bind,belowK,k0,belowAt,motive,result,N]) (by decide)

theorem step {G : Context} (s : Slots G) (red : BelowSuccAt G) {prior : List Declaration}
    (fresh : Fresh G point.index) :
    PointStep (fun p => p.name ∈ Reserved.protectedNames → Reserved.pointMatches (canonical prior) p = true)
      G point (publishPoint G point) := by
  refine .admit fresh (fun h => ((by decide : point.name ∉ Reserved.protectedNames) h).elim)
    ⟨rfl,rfl,by decide⟩ L (formed s) ?_ ?_
  · intro w e
    have same : helperValue = w := Option.some.inj e
    subst w
    exact ⟨⟨rfl,rfl,by decide⟩,_,checkedBody s red,.inl rfl⟩
  · intro _ h
    contradiction

end VLean.TermAdmission.NatSubHelper
