/- The compiler-generated step for Nat.ble: the structural fold matches both
arguments and its third alternative reads the first field of the PProd Nat.below
computes at the successor. -/
import Proof.TermAdmission.NatAddWitnessHelper
import Proof.TermAdmission.NatBleWitnessMatch

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace VLean.TermAdmission.NatBleHelper
open Core Core.Admission Core.Families CoreSoundness
open Core.Recursive (baseFull)
open Core.Families.Example
open Core.Families.Example.Natural (N Z S L U)
open EqualityElimination (lamCheck)
open NatAddWitnessCases (NatSlots checkN checkZ checkS fixedConst)
open NatAddWitnessCases.MatchOne (appCheckC piDefEq)
open CoreSoundness.IotaWitness (spine)

def B : Expr := .const 15 []
def result : Expr := .pi N B
def motive : Expr := .lam N result
def belowAt (k : Expr) := Expr.app (.app (.const 10 [L]) motive) k
def helperType : Expr := .pi N (.pi (belowAt (.bvar 0)) result)

def matchMotive := Expr.lam N (.lam N (.pi (belowAt (.bvar 1)) B))
def alt1 := Expr.lam N (.lam (belowAt Z) (.const 17 []))
def alt2 := Expr.lam N (.lam (belowAt (.app S (.bvar 0))) (.const 16 []))
def alt3 := Expr.lam N (.lam N (.lam (belowAt (.app S (.bvar 1))) (.app (.proj 7 0 (.bvar 0)) (.bvar 1))))
def matchApp (x y : Expr) :=
  Expr.app (.app (.app (.app (.app (.app (.const 19 [L]) matchMotive) x) y) alt1) alt2) alt3

def helperValue : Expr := .lam N (.lam (belowAt (.bvar 0)) (.lam N
  (.app (matchApp (.bvar 2) (.bvar 0)) (.bvar 1))))
def point : Point := ⟨20,(ConLeche.natName.str "ble").str "_f",0,helperType,.definition helperValue⟩

structure Slots (G : Context) : Prop where
  nat : NatSlots G
  belowTy : G.1.constType 10 1 NatAddBelow.declType 0
  matchTy : G.1.constType 19 1 NatBleMatch.matchType 0
  prodTy : G.1.constType 7 2 StructuralShape.pprodFormer 0
  mkTy : G.1.constType 8 2 (StructuralShape.pprodCtor 7) 0
  univs : G.2.universeCount 7 = 2
  parent : G.2.ctorOf 8 7 0
  fields : G.2.ctorData 8 2 2 0
  ind : G.2.indData 7 2 0 1 0
  boolTy : G.1.constType 15 0 (.sort L) 0
  trueTy : G.1.constType 17 0 B 0
  falseTy : G.1.constType 16 0 B 0

def prod (a b : Expr) := Expr.app (.app (.const 7 [L,L]) a) b
def predecessor : Expr := .fvar 0 N

/-- The successor equation of Nat.below on a local. -/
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

private theorem typeOne {G : Context} (s : Slots G) :
    Core.Check G.1 G.2 alt1 (.pi N (.pi (belowAt Z) B)) := by
  have t : Core.Check G.1 G.2 (.const 17 []) B := fixedConst s.trueTy rfl rfl rfl
  have inner := lamCheck (Γ := G) (d := 1) (D := belowAt Z) (b := .const 17 []) (T := B)
    (typeBelow s (checkZ s.nat) rfl) t (by decide) ⟨rfl,rfl⟩ trivial (by decide)
  exact lamCheck (Γ := G) (d := 0) (D := N) (b := .lam (belowAt Z) (.const 17 []))
    (checkN s.nat) inner (by decide) ⟨rfl,rfl⟩
    (by simp [agrees,Example.bind,belowAt,motive,result,N,Z,B]) (by decide)

private theorem typeTwo {G : Context} (s : Slots G) :
    Core.Check G.1 G.2 alt2 (.pi N (.pi (belowAt (.app S (.bvar 0))) B)) := by
  have f : Core.Check G.1 G.2 (.const 16 []) B := fixedConst s.falseTy rfl rfl rfl
  have k : Core.Check G.1 G.2 (.fvar 0 N) N := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
  have hs := appCheck (Γ := G) (B := N) (checkS s.nat) k rfl (by decide) ⟨rfl,rfl⟩
  have inner := lamCheck (Γ := G) (d := 1) (D := belowAt (.app S (.fvar 0 N))) (b := .const 16 []) (T := B)
    (typeBelow s hs rfl) f (by decide) ⟨rfl,rfl⟩ trivial (by decide)
  exact lamCheck (Γ := G) (d := 0) (D := N) (b := .lam (belowAt (.app S (.bvar 0))) (.const 16 []))
    (checkN s.nat) inner (by decide) ⟨rfl,rfl⟩
    (by simp [agrees,Example.bind,belowAt,motive,result,N,S,B]) (by decide)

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

end VLean.TermAdmission.NatBleHelper
