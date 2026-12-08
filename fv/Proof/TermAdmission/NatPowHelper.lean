/- The exported Nat.pow recursion step uses the unary motive for a fixed base.
Its successor branch multiplies the preceding result by that base. -/
import Proof.TermAdmission.NatPredWitnessPoint
import Proof.TermAdmission.NatMulHelper

set_option autoImplicit false
set_option linter.unusedSimpArgs false
namespace VLean.TermAdmission.NatPowHelper
open Core Core.Admission Core.Families CoreSoundness
open Core.Recursive (baseFull)
open Core.Families.Example
open Core.Families.Example.Natural (N S L)
open EqualityElimination (lamCheck)
open NatAddWitnessCases (checkN checkS fixedConst)
open NatAddWitnessCases.MatchOne (appCheckC piDefEq)
open CoreSoundness.IotaWitness (spine)
open NatBeqMatch (Un checkUn)
open NatPredMatch (zeroNum checkZeroNum)

def motive : Expr := NatPredPoint.constMotive
def belowAt (k : Expr) := Expr.app (.app (.const 10 [L]) motive) k
def helperType : Expr := .pi N (.pi N (.pi (belowAt (.bvar 0)) N))
def matchMotive := Expr.lam N (.pi (belowAt (.bvar 0)) N)
def oneNum := NatWitnessOfNat.numeral 1
def zeroBranch := Expr.lam Un (.lam (belowAt zeroNum) oneNum)
private def times (a b : Expr) : Expr := apps (.const 35 []) [a,b]
def succBranch (a : Expr) := Expr.lam N (.lam (belowAt (.app S (.bvar 0)))
  (times (.proj 7 0 (.bvar 0)) a))
def matchApp (a k : Expr) := apps (.const 36 [L]) [matchMotive,k,zeroBranch,succBranch a]
def helperValue : Expr := .lam N (.lam N (.lam (belowAt (.bvar 0))
  (.app (matchApp (.bvar 4) (.bvar 1)) (.bvar 0))))
def point : Point := ⟨43,ConLeche.natPowName.str "_f",0,helperType,.definition helperValue⟩

private abbrev belowType := Expr.pi (.pi N (.sort L)) (.pi N (.sort L))

structure Slots (G : Context) : Prop where
  base : NatPredMatch.Slots G
  belowTy : G.1.constType 10 1 NatAddBelow.declType 0
  matchTy : G.1.constType 36 1 NatPredMatch.matchType 0
  mulTy : G.1.constType 35 0 NatAddPoint.addType 0
  prodTy : G.1.constType 7 2 StructuralShape.pprodFormer 0
  mkTy : G.1.constType 8 2 (StructuralShape.pprodCtor 7) 0
  univs : G.2.universeCount 7 = 2
  parent : G.2.ctorOf 8 7 0
  fields : G.2.ctorData 8 2 2 0
  ind : G.2.indData 7 2 0 1 0

def prod (a b : Expr) := apps (.const 7 [L,L]) [a,b]
def predecessor : Expr := .fvar 1 N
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

theorem typeMotive {G : Context} (s : NatAddWitnessCases.NatSlots G) :
    Core.Check G.1 G.2 motive (.pi N (.sort L)) :=
  lamCheck (Γ := G) (d := 0) (D := N) (b := N) (T := .sort L) (checkN s) (checkN s)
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
  have inner := piCheck (Γ := G) (B := N) (typeBelow s k rfl) (checkN s.base.nat) (.limax_same _) rfl
  have mid := piCheck (Γ := G) (B := .pi (belowAt (.bvar 0)) N) (checkN s.base.nat) inner (.limax_same _) rfl
  exact ⟨_,piCheck (Γ := G) (B := .pi N (.pi (belowAt (.bvar 0)) N))
    (checkN s.base.nat) mid (.limax_same _) rfl,.inl rfl⟩

private theorem typeMatchMotive {G : Context} (s : Slots G) :
    Core.Check G.1 G.2 matchMotive (.pi N (.sort L)) := by
  have k : Core.Check G.1 G.2 (.fvar 0 N) N := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
  have h := piCheck (Γ := G) (B := N) (typeBelow s k rfl) (checkN s.base.nat) (.limax_same _) rfl
  exact lamCheck (Γ := G) (d := 0) (D := N) (b := .pi (belowAt (.bvar 0)) N) (T := .sort L)
    (checkN s.base.nat) h (by decide) ⟨rfl,rfl⟩ trivial (by decide)

private theorem typeZero {G : Context} (s : Slots G) :
    Core.Check G.1 G.2 zeroBranch (.pi Un (.pi (belowAt zeroNum) N)) := by
  have b := checkZeroNum s.base
  have one : Core.Check G.1 G.2 oneNum N :=
    NatWitnessOfNat.numeralTyped s.base.numerals NaturalLiteral.boundedOne s.base.natAddr s.base.support
  have h := lamCheck (Γ := G) (d := 1) (D := belowAt zeroNum) (b := oneNum) (T := N)
    (typeBelow s b rfl) one (by decide) ⟨rfl,rfl⟩ (by simp [agrees,N]) (by decide)
  exact lamCheck (Γ := G) (d := 0) (D := Un) (b := .lam (belowAt zeroNum) oneNum)
    (checkUn s.base.units) h (by decide) ⟨rfl,rfl⟩
    (by simp [agrees,Example.bind,N,belowAt,motive,NatPredPoint.constMotive,Un,zeroNum,oneNum,NatWitnessOfNat.numeral,apps])
    (by decide)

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

theorem typeProjection {G : Context} (s : Slots G) (red : BelowSuccAt G) :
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

private def base := Expr.fvar 0 N
private def exponent := Expr.fvar 1 N

private theorem typeSucc {G : Context} (s : Slots G) (red : BelowSuccAt G) :
    Core.Check G.1 G.2 (succBranch base) (.pi N (.pi (belowAt (.app S (.bvar 0))) N)) := by
  have ba : Core.Check G.1 G.2 base N := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
  have kn : Core.Check G.1 G.2 predecessor N := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
  have hs := appCheck (Γ := G) (B := N) (checkS s.base.nat) kn rfl (by decide) ⟨rfl,rfl⟩
  have pr : Core.Check G.1 G.2 (.proj 7 0 ih) predResult :=
    -- The projection's declared type beta-reduces to Nat. The application
    -- check below uses that definitional equality for the Nat.mul argument.
    typeProjection s red
  have mul := appCheckC (Γ := G) (A := N) (A' := predResult) (B := .pi N N)
    (fixedConst s.mulTy rfl rfl rfl) pr (fun _ => NatPredPoint.betaFrom rfl) rfl (by decide) ⟨rfl,rfl⟩
  have mb : Core.Check G.1 G.2 (times (.proj 7 0 ih) base) N :=
    appCheck (Γ := G) (A := N) (B := N) mul ba rfl (by decide) ⟨rfl,rfl⟩
  have inner := lamCheck (Γ := G) (d := 2) (D := succBelow) (b := times (.proj 7 0 (.bvar 0)) base)
    (typeBelow s hs rfl) mb (by decide) ⟨rfl,rfl⟩ (by simp [agrees,N]) (by decide)
  exact lamCheck (Γ := G) (d := 1) (D := N)
    (b := .lam (belowAt (.app S (.bvar 0))) (times (.proj 7 0 (.bvar 0)) base))
    (checkN s.base.nat) inner (by decide) ⟨rfl,rfl⟩
    (by simp [agrees,Example.bind,succBelow,belowAt,motive,NatPredPoint.constMotive,predecessor,S,N]) (by decide)

private def h1E := Expr.pi Un (.app matchMotive zeroNum)
private def h2E := Expr.pi N (.app matchMotive (.app S (.bvar 0)))

private theorem minorConv {G : Context} {k : Expr} (cl : k.lbr = 0) :
    Core.DefEq G.1 G.2 (.pi (belowAt k) N) (.app matchMotive k) true := by
  have red : Core.Red G.1 G.2 (.app matchMotive k) (.pi (belowAt k) N) := by
    have := Recursive.beta (s := G.1) (ds := G.2) (a := N) (b := .pi (belowAt (.bvar 0)) N)
      cl (by decide)
    exact this ⟨by simp [Expr.lbr,matchMotive,belowAt,motive,NatPredPoint.constMotive,N,cl],
      by simp [Expr.lbr,Recursive.openOne,belowAt,motive,NatPredPoint.constMotive,N,cl]⟩
  have f := baseFull (.defeq_red _ _ _ true true false red (fun h => nomatch h) (fun _ => rfl)
    (fun _ => .shape_other _ _ [] (.spine_head _ (fun _ _ h => nomatch h)) trivial)
    ⟨by simp [Expr.lbr,matchMotive,belowAt,motive,NatPredPoint.constMotive,N,cl],
      by simp [Expr.lbr,belowAt,motive,NatPredPoint.constMotive,N,cl],.inr rfl⟩)
  exact baseFull (.defeq_symm _ _ true true f
    ⟨by simp [Expr.lbr,belowAt,motive,NatPredPoint.constMotive,N,cl],
      by simp [Expr.lbr,matchMotive,belowAt,motive,NatPredPoint.constMotive,N,cl],.inr rfl⟩)

private theorem checkedMatch {G : Context} (s : Slots G) (red : BelowSuccAt G) :
    Core.Check G.1 G.2 (matchApp base exponent) (.app matchMotive exponent) := by
  have head : Core.Check G.1 G.2 (.const 36 [L]) NatPredPoint.matchAt :=
    baseFull (.check_const _ _ 0 _ _ _ rfl s.matchTy NatPredPoint.matchLevels ⟨rfl,rfl⟩)
  have f := appCheck (Γ := G) (B := .pi N (.pi NatPredMatch.h1T (.pi NatPredMatch.h2T (.app (.bvar 3) (.bvar 2)))))
    head (typeMatchMotive s) rfl (by decide) ⟨rfl,rfl⟩
  have g := appCheck (Γ := G) (B := .pi h1E (.pi h2E (.app matchMotive (.bvar 2)))) (x := exponent) f
    (baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)) rfl (by decide) ⟨rfl,rfl⟩
  have z := appCheckC (Γ := G) (A := h1E) (A' := .pi Un (.pi (belowAt zeroNum) N))
    (B := .pi h2E (.app matchMotive exponent)) g (typeZero s)
    (fun _ => piDefEq (d := 0) (by decide) (by decide) (by decide) (by decide) rfl rfl (minorConv (k := zeroNum) rfl))
    rfl (by decide) ⟨rfl,rfl⟩
  exact appCheckC (Γ := G) (A := h2E) (A' := .pi N (.pi (belowAt (.app S (.bvar 0))) N))
    (B := .app matchMotive exponent) z (typeSucc s red)
    (fun _ => piDefEq (d := 0) (by decide) (by decide) (by decide) (by decide) rfl rfl
      (minorConv (k := .app S (.fvar 0 N)) rfl))
    rfl (by decide) ⟨rfl,rfl⟩

theorem checkedBody {G : Context} (s : Slots G) (red : BelowSuccAt G) :
    Core.Check G.1 G.2 helperValue helperType := by
  let slot := Expr.fvar 2 (belowAt exponent)
  have slotTy : Core.Check G.1 G.2 slot (belowAt exponent) := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
  have body : Core.Check G.1 G.2 (.app (matchApp base exponent) slot) N :=
    baseFull (.check_app _ _ _ _ _ _ _ (checkedMatch s red)
      (.inr (Recursive.betaStepRow rfl ⟨rfl,rfl⟩)) slotTy (fun ne => (ne rfl).elim)
      (.inst_skip _ _ _ rfl (by decide)) ⟨rfl,rfl⟩)
  have n : Core.Check G.1 G.2 exponent N := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
  have inner := lamCheck (Γ := G) (d := 2) (D := belowAt exponent)
    (b := .app (matchApp base exponent) (.bvar 0)) (typeBelow s n rfl) body
    (by decide) ⟨rfl,rfl⟩ (by simp [agrees,N]) (by decide)
  have mid := lamCheck (Γ := G) (d := 1) (D := N) (b := .lam (belowAt (.bvar 0))
    (.app (matchApp base (.bvar 1)) (.bvar 0))) (checkN s.base.nat) inner
    (by decide) ⟨rfl,rfl⟩ (by simp [agrees,Example.bind,exponent,belowAt,motive,NatPredPoint.constMotive,N]) (by decide)
  exact lamCheck (Γ := G) (d := 0) (D := N) (b := .lam N (.lam (belowAt (.bvar 0))
    (.app (matchApp (.bvar 4) (.bvar 1)) (.bvar 0)))) (checkN s.base.nat) mid
    (by decide) ⟨rfl,rfl⟩ (by simp [agrees,Example.bind,exponent,belowAt,motive,NatPredPoint.constMotive,N]) (by decide)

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

end VLean.TermAdmission.NatPowHelper
