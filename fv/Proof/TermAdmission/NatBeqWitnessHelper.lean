/- The compiler-generated step for Nat.beq: the structural fold matches both arguments and its
fourth alternative reads the first field of the PProd Nat.below computes at the successor. The
first alternative takes a Unit, so the points are generic over the two Unit slots. -/
import Proof.TermAdmission.NatBleWitnessHelper
import Proof.TermAdmission.NatBeqWitnessMatch

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace VLean.TermAdmission.NatBeqHelper
open Core Core.Admission Core.Families CoreSoundness
open Core.Recursive (baseFull)
open Core.Families.Example
open Core.Families.Example.Natural (N Z S L U)
open EqualityElimination (lamCheck)
open NatAddWitnessCases (NatSlots checkN checkZ checkS fixedConst)
open NatAddWitnessCases.MatchOne (appCheckC piDefEq)
open CoreSoundness.IotaWitness (spine)
open NatBleHelper (B result motive belowAt helperType matchMotive prod predecessor BelowSuccAt)
open NatBeqMatch (Un UU checkUn UnitSlots)

def alt1 := Expr.lam Un (.lam (belowAt Z) (.const 17 []))
def alt2 := Expr.lam N (.lam (belowAt Z) (.const 16 []))
def alt3 := Expr.lam N (.lam (belowAt (.app S (.bvar 0))) (.const 16 []))
def alt4 := Expr.lam N (.lam N (.lam (belowAt (.app S (.bvar 1))) (.app (.proj 7 0 (.bvar 0)) (.bvar 1))))
def matchApp (x y : Expr) :=
  Expr.app (.app (.app (.app (.app (.app (.app (.const 24 [L]) matchMotive) x) y) alt1) alt2) alt3) alt4

def helperValue : Expr := .lam N (.lam (belowAt (.bvar 0)) (.lam N
  (.app (matchApp (.bvar 2) (.bvar 0)) (.bvar 1))))
def point : Point := ⟨25,(ConLeche.natName.str "beq").str "_f",0,helperType,.definition helperValue⟩

structure Slots (G : Context) : Prop where
  nat : NatSlots G
  belowTy : G.1.constType 10 1 NatAddBelow.declType 0
  matchTy : G.1.constType 24 1 NatBeqMatch.matchType 0
  prodTy : G.1.constType 7 2 StructuralShape.pprodFormer 0
  mkTy : G.1.constType 8 2 (StructuralShape.pprodCtor 7) 0
  univs : G.2.universeCount 7 = 2
  parent : G.2.ctorOf 8 7 0
  fields : G.2.ctorData 8 2 2 0
  ind : G.2.indData 7 2 0 1 0
  boolTy : G.1.constType 15 0 (.sort L) 0
  trueTy : G.1.constType 17 0 B 0
  falseTy : G.1.constType 16 0 B 0
  units : UnitSlots G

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

private abbrev belowType := Expr.pi (.pi N (.sort L)) (.pi N (.sort L))

private theorem belowLevels : LInstS NatAddBelow.declType [L] belowType := by
  unfold NatAddBelow.declType NatAddBelow.motiveTy NatAddBelow.carrier NatAddBelow.resultLevel belowType
  levelsAtOne


theorem typeBool {G : Context} (s : Slots G) : Core.Check G.1 G.2 B (.sort L) :=
  fixedConst s.boolTy rfl rfl rfl

theorem typeResult {G : Context} (s : Slots G) : Core.Check G.1 G.2 result (.sort L) :=
  piCheck (Γ := G) (B := B) (checkN s.nat) (typeBool s) (.limax_same _) rfl

theorem typeMotive {G : Context} (s : Slots G) : Core.Check G.1 G.2 motive (.pi N (.sort L)) :=
  lamCheck (Γ := G) (d := 0) (D := N) (b := result) (T := .sort L) (checkN s.nat)
    (typeResult s) (by decide) ⟨rfl,rfl⟩ trivial (by decide)

theorem typeBelow {G : Context} (s : Slots G) {k : Expr}
    (hk : Core.Check G.1 G.2 k N) (cl : k.lbr = 0) :
    Core.Check G.1 G.2 (belowAt k) (.sort L) := by
  have hc : Core.Check G.1 G.2 (.const 10 [L]) belowType :=
    baseFull (.check_const _ _ 0 _ _ _ rfl s.belowTy belowLevels ⟨rfl,rfl⟩)
  have h := appCheck (Γ := G) (B := .pi N (.sort L)) hc (typeMotive s) rfl (by decide) ⟨rfl,rfl⟩
  exact appCheck (Γ := G) (B := .sort L) h hk cl (by decide)
    ⟨by change max 0 k.lbr = 0; simp [cl],rfl⟩

theorem formed {G : Context} (s : Slots G) : HasSort G helperType L := by
  have k : Core.Check G.1 G.2 (.fvar 0 N) N := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
  have inner := piCheck (Γ := G) (B := result) (typeBelow s k rfl) (typeResult s) (.limax_same _) rfl
  exact ⟨_,piCheck (Γ := G) (B := .pi (belowAt (.bvar 0)) result)
    (checkN s.nat) inner (.limax_same _) rfl,.inl rfl⟩

private theorem typeMatchMotive {G : Context} (s : Slots G) :
    Core.Check G.1 G.2 matchMotive (.pi N (.pi N (.sort L))) := by
  have k : Core.Check G.1 G.2 (.fvar 0 N) N := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
  have rc := piCheck (Γ := G) (B := B) (typeBelow s k rfl) (typeBool s) (.limax_same _) rfl
  have inn := lamCheck (Γ := G) (d := 1) (D := N) (b := .pi (belowAt (.fvar 0 N)) B)
    (T := .sort L) (checkN s.nat) rc (by decide) ⟨rfl,rfl⟩ trivial (by decide)
  exact lamCheck (Γ := G) (d := 0) (D := N) (b := .lam N (.pi (belowAt (.bvar 1)) B))
    (checkN s.nat) inn (by decide) ⟨rfl,rfl⟩ (by simp [agrees,Example.bind,N,belowAt,motive,result,B]) (by decide)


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


/-- The Unit-taking first alternative. -/
private theorem typeOne {G : Context} (s : Slots G) :
    Core.Check G.1 G.2 alt1 (.pi Un (.pi (belowAt Z) B)) := by
  have t : Core.Check G.1 G.2 (.const 17 []) B := fixedConst s.trueTy rfl rfl rfl
  have inner := lamCheck (Γ := G) (d := 1) (D := belowAt Z) (b := .const 17 []) (T := B)
    (typeBelow s (checkZ s.nat) rfl) t (by decide) ⟨rfl,rfl⟩ trivial (by decide)
  exact lamCheck (Γ := G) (d := 0) (D := Un) (b := .lam (belowAt Z) (.const 17 []))
    (checkUn s.units) inner (by decide) ⟨rfl,rfl⟩
    (by simp [agrees,Example.bind,belowAt,motive,result,N,Z,B,Un]) (by decide)

private theorem typeTwo {G : Context} (s : Slots G) :
    Core.Check G.1 G.2 alt2 (.pi N (.pi (belowAt Z) B)) := by
  have t : Core.Check G.1 G.2 (.const 16 []) B := fixedConst s.falseTy rfl rfl rfl
  have inner := lamCheck (Γ := G) (d := 1) (D := belowAt Z) (b := .const 16 []) (T := B)
    (typeBelow s (checkZ s.nat) rfl) t (by decide) ⟨rfl,rfl⟩ trivial (by decide)
  exact lamCheck (Γ := G) (d := 0) (D := N) (b := .lam (belowAt Z) (.const 16 []))
    (checkN s.nat) inner (by decide) ⟨rfl,rfl⟩
    (by simp [agrees,Example.bind,belowAt,motive,result,N,Z,B]) (by decide)

private theorem typeThree {G : Context} (s : Slots G) :
    Core.Check G.1 G.2 alt3 (.pi N (.pi (belowAt (.app S (.bvar 0))) B)) := by
  have f : Core.Check G.1 G.2 (.const 16 []) B := fixedConst s.falseTy rfl rfl rfl
  have k : Core.Check G.1 G.2 (.fvar 0 N) N := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
  have hs := appCheck (Γ := G) (B := N) (checkS s.nat) k rfl (by decide) ⟨rfl,rfl⟩
  have inner := lamCheck (Γ := G) (d := 1) (D := belowAt (.app S (.fvar 0 N))) (b := .const 16 []) (T := B)
    (typeBelow s hs rfl) f (by decide) ⟨rfl,rfl⟩ trivial (by decide)
  exact lamCheck (Γ := G) (d := 0) (D := N) (b := .lam (belowAt (.app S (.bvar 0))) (.const 16 []))
    (checkN s.nat) inner (by decide) ⟨rfl,rfl⟩
    (by simp [agrees,Example.bind,belowAt,motive,result,N,S,B]) (by decide)

private theorem typeFour {G : Context} (s : Slots G) (red : BelowSuccAt G) :
    Core.Check G.1 G.2 alt4 (.pi N (.pi N (.pi (belowAt (.app S (.bvar 1))) B))) := by
  let m := Expr.fvar 1 N
  have hm : Core.Check G.1 G.2 m N := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
  have hk : Core.Check G.1 G.2 predecessor N := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
  have hs := appCheck (Γ := G) (B := N) (checkS s.nat) hk rfl (by decide) ⟨rfl,rfl⟩
  have hcall : Core.Check G.1 G.2 (.app (.proj 7 0 ih) m) B :=
    baseFull (.check_app _ _ _ _ _ _ _ (typeProjection s red)
      (.inr (Recursive.betaStepRow rfl ⟨rfl,rfl⟩)) hm (fun ne => (ne rfl).elim)
      (.inst_skip _ _ _ rfl (by decide)) ⟨rfl,rfl⟩)
  have inner := lamCheck (Γ := G) (d := 2) (D := succBelow)
    (b := .app (.proj 7 0 (.bvar 0)) m) (T := B)
    (typeBelow s hs rfl) hcall (by decide) ⟨rfl,rfl⟩ (by simp [agrees,B]) (by decide)
  have mid := lamCheck (Γ := G) (d := 1) (D := N)
    (b := .lam (belowAt (.app S predecessor)) (.app (.proj 7 0 (.bvar 0)) (.bvar 1)))
    (T := .pi succBelow B) (checkN s.nat) inner (by decide) ⟨rfl,rfl⟩
    (by simp [agrees,Example.bind,succBelow,belowAt,motive,result,predecessor,S,N,B]) (by decide)
  exact lamCheck (Γ := G) (d := 0) (D := N)
    (b := .lam N (.lam (belowAt (.app S (.bvar 1))) (.app (.proj 7 0 (.bvar 0)) (.bvar 1))))
    (checkN s.nat) mid (by decide) ⟨rfl,rfl⟩
    (by simp [agrees,Example.bind,succBelow,belowAt,motive,result,predecessor,S,N,B]) (by decide)


private def matchAt :=
  Expr.pi (.pi N (.pi N (.sort L))) (.pi N (.pi N
    (.pi NatBeqMatch.h1T (.pi NatBeqMatch.h2T (.pi NatBeqMatch.h3T (.pi NatBeqMatch.h4T
      (.app (.app (.bvar 6) (.bvar 5)) (.bvar 4))))))))

private theorem matchLevels : LInstS NatBeqMatch.matchType [L] matchAt := by
  unfold matchAt NatBeqMatch.matchType NatAddWitnessCases.MatchOne.moTy NatBeqMatch.h1T NatBeqMatch.h2T
    NatBeqMatch.h3T NatBeqMatch.h4T NatBeqMatch.Un
  levelsAtOne

private def motiveAt (a k : Expr) := Expr.app (.app matchMotive a) k
private def zeroE := Expr.pi Un (motiveAt Z Z)
private def s2E := Expr.pi N (motiveAt Z (.app S (.bvar 0)))
private def s3E := Expr.pi N (motiveAt (.app S (.bvar 0)) Z)
private def s4E := Expr.pi N (.pi N (motiveAt (.app S (.bvar 1)) (.app S (.bvar 0))))

private theorem zeroConv {G : Context} :
    Core.DefEq G.1 G.2 (.pi Un (.pi (belowAt Z) B)) zeroE true := by
  apply piDefEq (d := 0) (by decide) (by decide) (by decide) (by decide) rfl rfl
  apply baseFull
  exact .defeq_symm _ _ true true
    (baseFull (.defeq_red _ _ _ true true false (Recursive.betaChainRow (k := 1) rfl rfl)
      (fun h => nomatch h) (fun _ => rfl)
      (fun _ => .shape_other _ _ [] (.spine_head _ (fun _ _ h => nomatch h)) trivial)
      ⟨rfl,rfl,.inr rfl⟩)) ⟨rfl,rfl,.inr rfl⟩

private theorem succConv2 {G : Context} :
    Core.DefEq G.1 G.2 (.pi N (.pi (belowAt Z) B)) s2E true := by
  apply piDefEq (d := 0) (by decide) (by decide) (by decide) (by decide) rfl rfl
  apply baseFull
  exact .defeq_symm _ _ true true
    (baseFull (.defeq_red _ _ _ true true false (Recursive.betaChainRow (k := 1) rfl rfl)
      (fun h => nomatch h) (fun _ => rfl)
      (fun _ => .shape_other _ _ [] (.spine_head _ (fun _ _ h => nomatch h)) trivial)
      ⟨rfl,rfl,.inr rfl⟩)) ⟨rfl,rfl,.inr rfl⟩

private theorem succConv3 {G : Context} :
    Core.DefEq G.1 G.2 (.pi N (.pi (belowAt (.app S (.bvar 0))) B)) s3E true := by
  apply piDefEq (d := 0) (by decide) (by decide) (by decide) (by decide) rfl rfl
  apply baseFull
  exact .defeq_symm _ _ true true
    (baseFull (.defeq_red _ _ _ true true false (Recursive.betaChainRow (k := 1) rfl rfl)
      (fun h => nomatch h) (fun _ => rfl)
      (fun _ => .shape_other _ _ [] (.spine_head _ (fun _ _ h => nomatch h)) trivial)
      ⟨rfl,rfl,.inr rfl⟩)) ⟨rfl,rfl,.inr rfl⟩

private theorem succConv4 {G : Context} :
    Core.DefEq G.1 G.2 (.pi N (.pi N (.pi (belowAt (.app S (.bvar 1))) B))) s4E true := by
  apply piDefEq (d := 0) (by decide) (by decide) (by decide) (by decide) rfl rfl
  apply piDefEq (d := 1) (by decide) (by decide) (by decide) (by decide) rfl rfl
  apply baseFull
  exact .defeq_symm _ _ true true
    (baseFull (.defeq_red _ _ _ true true false (Recursive.betaChainRow (k := 1) rfl rfl)
      (fun h => nomatch h) (fun _ => rfl)
      (fun _ => .shape_other _ _ [] (.spine_head _ (fun _ _ h => nomatch h)) trivial)
      ⟨rfl,rfl,.inr rfl⟩)) ⟨rfl,rfl,.inr rfl⟩

private def x0 := Expr.fvar 0 N
private def y2 := Expr.fvar 2 N

private theorem checkedMatch {G : Context} (s : Slots G) (red : BelowSuccAt G) :
    Core.Check G.1 G.2 (matchApp x0 y2) (motiveAt x0 y2) := by
  have hc : Core.Check G.1 G.2 (.const 24 [L]) matchAt :=
    baseFull (.check_const _ _ 0 _ _ _ rfl s.matchTy matchLevels ⟨rfl,rfl⟩)
  have f := appCheck (Γ := G) (B := .pi N (.pi N
    (.pi NatBeqMatch.h1T (.pi NatBeqMatch.h2T (.pi NatBeqMatch.h3T (.pi NatBeqMatch.h4T
      (.app (.app (.bvar 6) (.bvar 5)) (.bvar 4)))))))) hc
    (typeMatchMotive s) rfl (by decide) ⟨rfl,rfl⟩
  have g := appCheck (Γ := G)
    (B := .pi N (.pi zeroE (.pi s2E (.pi s3E (.pi s4E (motiveAt (.bvar 5) (.bvar 4)))))))
    (x := x0) f (baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)) rfl (by decide) ⟨rfl,rfl⟩
  have i := appCheck (Γ := G) (B := .pi zeroE (.pi s2E (.pi s3E (.pi s4E (motiveAt x0 (.bvar 4))))))
    (x := y2) g (baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)) rfl (by decide) ⟨rfl,rfl⟩
  have j := appCheckC (Γ := G) (B := .pi s2E (.pi s3E (.pi s4E (motiveAt x0 y2)))) i (typeOne s)
    (fun _ => zeroConv) rfl (by decide) ⟨rfl,rfl⟩
  have l := appCheckC (Γ := G) (B := .pi s3E (.pi s4E (motiveAt x0 y2))) j (typeTwo s)
    (fun _ => succConv2) rfl (by decide) ⟨rfl,rfl⟩
  have m := appCheckC (Γ := G) (B := .pi s4E (motiveAt x0 y2)) l (typeThree s)
    (fun _ => succConv3) rfl (by decide) ⟨rfl,rfl⟩
  exact appCheckC (Γ := G) (B := motiveAt x0 y2) m (typeFour s red)
    (fun _ => succConv4) rfl (by decide) ⟨rfl,rfl⟩

theorem checkedBody {G : Context} (s : Slots G) (red : BelowSuccAt G) :
    Core.Check G.1 G.2 helperValue helperType := by
  let belowK := belowAt x0
  let step := Expr.fvar 1 belowK
  have hstep : Core.Check G.1 G.2 step belowK := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
  have happ : Core.Check G.1 G.2 (.app (matchApp x0 y2) step) B :=
    baseFull (.check_app _ _ _ _ _ _ _ (checkedMatch s red)
      (.inr (Recursive.betaChainRow (k := 1) rfl rfl)) hstep (fun ne => (ne rfl).elim)
      (.inst_skip _ _ _ rfl (by decide)) ⟨rfl,rfl⟩)
  have inner := lamCheck (Γ := G) (d := 2) (D := N) (b := .app (matchApp x0 (.bvar 0)) step) (T := B)
    (checkN s.nat) happ (by decide) ⟨rfl,rfl⟩ (by simp [agrees,N,B]) (by decide)
  have major : Core.Check G.1 G.2 x0 N := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
  have mid := lamCheck (Γ := G) (d := 1) (D := belowK) (b := .lam N
    (.app (matchApp x0 (.bvar 0)) (.bvar 1)))
    (typeBelow s major rfl) inner (by decide) ⟨rfl,rfl⟩ (by simp [agrees,Example.bind,N,B]) (by decide)
  exact lamCheck (Γ := G) (d := 0) (D := N) (b := .lam (belowAt (.bvar 0)) (.lam N
    (.app (matchApp (.bvar 2) (.bvar 0)) (.bvar 1))))
    (checkN s.nat) mid (by decide) ⟨rfl,rfl⟩
    (by simp [agrees,Example.bind,belowK,x0,belowAt,motive,result,N,B]) (by decide)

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

end VLean.TermAdmission.NatBeqHelper
