/- The exported List.below fold. Its successor branch builds the product of
   the tail's motive with its recursive package. -/
import Proof.TermAdmission.StringWitnessListSlots

set_option autoImplicit false
set_option linter.unusedSimpArgs false
namespace VLean.TermAdmission.StringWitnessListBelow
open Core Core.Admission Core.Families Core.Families.Example
open Core.Recursive (baseFull)
open Core.Families.Example.ListStringSlots
open Core.Families.Example.ListStringSlots.CasesOn (m z)
open NatAddWitness.PUnitBlock (piAt)
open NatAddWitnessCases.MatchOne (appCheckC piDefEq)
open NatWitnessBitwise (piDefEq2 lamBind)
open EqualityElimination (lamCheck)

def w := Level.max l v
def w' := Level.max (.max (.succ .zero) v) w
def carrier := Expr.sort w
def carrier' := Expr.sort w'
def fixedMot := Expr.lam L carrier
def recAt (r : Level) : Expr :=
  let motiveType := Expr.pi (.app F (.bvar 0)) (.sort r)
  let zeroType := Expr.app (.bvar 0) (nilAt (.bvar 1))
  let stepType := Expr.pi (.bvar 2) (.pi (.app F (.bvar 3))
    (.pi (.app (.bvar 3) (.bvar 0)) (.app (.bvar 4) (consAt (.bvar 5) (.bvar 2) (.bvar 1)))))
  .pi T (.pi motiveType (.pi zeroType (.pi stepType (.pi (.app F (.bvar 3)) (.app (.bvar 3) (.bvar 0))))))
def rec := Expr.const 218 [.succ w,u]
def baseUnit := Expr.const 4 [w]
def prod := Expr.const 7 [v,w]
def h := Expr.fvar 3 A
def t := Expr.fvar 4 L
def ih := Expr.fvar 5 carrier
def pairType (m x y : Expr) := apps prod [.app m x,y]
def minor := close false [ih,t,h] (pairType m t ih)
def full := apps rec [A,fixedMot,baseUnit,minor,z]

def declaredType := close true [z,m,A] carrier
def inferredType := close true [z,m,A] (.app fixedMot z)
def value := close false [z,m,A] full
def point : Point := ⟨361,ConLeche.listName.str "below",2,declaredType,.definition value⟩

structure Slots (G : Context) : Prop where
  list : CasesOn.Slots G
  unit : G.1.constType 4 1 (.sort (.param 0)) 0
  prod : G.1.constType 7 2 StructuralShape.pprodFormer 0

private theorem normV : LNorm v v := NatAddWitness.PProdBlock.normParam 0
private theorem vOffset : LOffset v v 0 := NatAddWitness.PProdBlock.offParam 0
private theorem lOffset : LOffset l u 1 :=
  .loffset_succ _ _ _ (NatAddWitness.PProdBlock.offParam 1)
private theorem normL : LNorm l l := .lnorm_atom _ _ _ lOffset (.inr ⟨1,rfl⟩)
private theorem flatV : LFlat v v := .lflat_leaf _ (fun _ _ h => nomatch h)
private theorem flatL : LFlat l l := .lflat_leaf _ (fun _ _ h => nomatch h)

private theorem normList {a b : Level} (fv : LFlat (.max a b) v) (fl : LFlat (.max a b) l) :
    LNList (.max a b) 0 [l,v] (.max v l) v 1 := by
  refine .lnlist_snoc _ _ _ _ _ _ _ _ 0 0 1 1 1 [l]
    (.lnorm_arg _ _ _ _ _ fv normV flatV) vOffset (by decide)
    (.lnlist_one _ _ _ _ 0 1 (.lnorm_arg _ _ _ _ _ fl normL flatL) lOffset lOffset)
    lOffset (.llt_param _ _ 0 0 0 1 vOffset (NatAddWitness.PProdBlock.offParam 1) (by decide))
    vOffset ?_ rfl (fun h => nomatch h)
  apply LMaxS.lmax_plain v l v u 0 1 (by intro h; cases h) (by intro h; cases h) vOffset lOffset
  · exact .inl (.llt_param _ _ 0 0 0 1 vOffset (NatAddWitness.PProdBlock.offParam 1) (by decide))
  · simp [distinctChildren,l,v,u]
  · simp [distinctChildren,l,v,u]

private theorem domV : LDom v [l,v] :=
  .ldom_leaf _ _ _ (fun _ _ h => nomatch h) normV
    (.ldomn_leaf _ _ _ _ _ 1 0 0 (fun _ _ h => nomatch h) (.lget_last [_] _ _ rfl)
      vOffset vOffset (by decide) (.inr rfl))
private theorem domL : LDom l [l,v] :=
  .ldom_leaf _ _ _ (fun _ _ h => nomatch h) normL
    (.ldomn_leaf _ _ _ _ _ 0 1 1 (fun _ _ h => nomatch h)
      (.lget_prev [_] _ _ 0 (by decide) (.lget_last [] _ _ rfl))
      lOffset lOffset (by decide) (.inr rfl))
private theorem domOne : LDom (.succ .zero) [l,v] :=
  .ldom_leaf _ _ _ (fun _ _ h => nomatch h) NatAddWitness.PProdBlock.normOne
    (.ldomn_leaf _ _ _ _ _ 0 1 1 (fun _ _ h => nomatch h)
      (.lget_prev [_] _ _ 0 (by decide) (.lget_last [] _ _ rfl))
      NatAddWitness.PProdBlock.offOne lOffset (by decide) (.inl rfl))

theorem normW : LNorm w (.max v l) :=
  .lnorm_max _ _ _ _ _ 0 1 [l,v] (.loffset_base _ (fun _ h => nomatch h))
    (normList (.lflat_r _ _ _ flatV) (.lflat_l _ _ _ flatL))
    (.ldom_max _ _ _ domL domV)
theorem normW' : LNorm w' (.max v l) :=
  .lnorm_max _ _ _ _ _ 0 1 [l,v] (.loffset_base _ (fun _ h => nomatch h))
    (normList (.lflat_r _ _ _ (.lflat_r _ _ _ flatV)) (.lflat_r _ _ _ (.lflat_l _ _ _ flatL)))
    (.ldom_max _ _ _ (.ldom_max _ _ _ domOne domV) (.ldom_max _ _ _ domL domV))

theorem sortConv (G : Context) :
    Core.DefEq G.1 G.2 carrier' carrier true :=
  baseFull (.defeq_sort _ _ _ true true normW' normW ⟨rfl,rfl,.inr rfl⟩)

private theorem sortAt (G : Context) (a : Level) : Core.Check G.1 G.2 (.sort a) (.sort (.succ a)) :=
  baseFull (.check_sort _ ⟨rfl,rfl⟩)
theorem typeFixed {G : Context} (s : Slots G) :
    Core.Check G.1 G.2 fixedMot (.pi L (.sort (.succ w))) :=
  lamCheck (Γ := G) (d := 2) (D := L) (b := carrier) (T := .sort (.succ w))
    (CasesOn.typeL s.list) (sortAt G w) (by decide) ⟨rfl,rfl⟩ trivial (by decide)

private theorem betaToSort {G : Context} {x : Expr} (cx : x.lbr = 0) (mode : Bool) :
    Core.DefEq G.1 G.2 (.app fixedMot x) carrier mode := by
  have b : Core.Red G.1 G.2 (.app fixedMot x) carrier :=
    Recursive.beta (s := G.1) (ds := G.2) cx (by decide) ⟨by simp [Expr.lbr,fixedMot,L,familyAt,F,A,T,cx,carrier],rfl⟩
  exact baseFull (.defeq_red _ _ _ true mode false b (fun h => nomatch h) (fun _ => rfl)
    (fun _ => .shape_other _ _ [] (.spine_head _ (fun _ _ h => nomatch h)) trivial)
    ⟨by simp [Expr.lbr,fixedMot,L,familyAt,F,A,T,cx,carrier],rfl,.inr rfl⟩)
private theorem fromSort {G : Context} {x : Expr} (cx : x.lbr = 0) :
    Core.DefEq G.1 G.2 carrier (.app fixedMot x) true :=
  baseFull (.defeq_symm _ _ true true (betaToSort cx true)
    ⟨rfl,by simp [Expr.lbr,fixedMot,L,familyAt,F,A,T,cx,carrier],.inr rfl⟩)

theorem unitLevels : LInstS (.sort (.param 0)) [w] carrier :=
  .linsts_sort _ _ _ rfl (.linstls_param _ _ _ (.lget_last [] _ _ rfl))
theorem prodLevels : LInstS StructuralShape.pprodFormer [v,w]
    (.pi (.sort v) (.pi carrier carrier')) := by
  have a : LInstLS (.param 0) [v,w] v :=
    .linstls_param _ _ _ (.lget_prev [_] _ _ 0 (by decide) (.lget_last [] _ _ rfl))
  have b : LInstLS (.param 1) [v,w] w := .linstls_param _ _ _ (.lget_last [_] _ _ rfl)
  have out : LInstLS (.max (.max (.succ .zero) (.param 0)) (.param 1)) [v,w] w' :=
    .linstls_max _ _ _ _ _ _ (by decide)
      (.linstls_max _ _ _ _ _ _ (by decide) (.linstls_skip _ _ rfl) a (by familyMaxFact))
      b (by familyMaxFact)
  exact .linsts_pi _ _ _ _ _ rfl (.linsts_sort _ _ _ rfl a)
    (.linsts_pi _ _ _ _ _ rfl (.linsts_sort _ _ _ rfl b) (.linsts_sort _ _ _ rfl out))

theorem recLevelsAt (r : Level) : LInstS recursorType [r,u] (recAt r) := by
  have hs : LInstLS (.param 0) [r,u] r :=
    .linstls_param _ _ _ (.lget_prev [_] _ _ 0 (by change 0 + 1 < 2; decide) (.lget_last [] _ _ rfl))
  have ht : LInstLS (.param 1) [r,u] u := .linstls_param _ _ _ (.lget_last [_] _ _ rfl)
  change LInstS (recAt v) _ _
  unfold recAt T F nilAt consAt N C apps
  repeat' first
  | exact .linsts_skip _ _ rfl rfl
  | exact hs
  | exact ht
  | apply LInstS.linsts_pi <;> try rfl
  | apply LInstS.linsts_app <;> try rfl
  | apply LInstS.linsts_const <;> try rfl
  | apply LInstS.linsts_sort <;> try rfl
  | refine LInstAS.linstas_snoc [] [] _ _ _ (.linstas_nil _) ?_
  | apply LInstLS.linstls_succ

theorem recLevels : LInstS recursorType [.succ w,u] (recAt (.succ w)) :=
  recLevelsAt _

local macro "scopeBelow" : tactic => `(tactic|
  simp [agrees,Example.bind,close,h,t,ih,m,z,A,T,L,v,u,l,w,w',carrier,carrier',
    familyAt,F,C,N,R,motType,fixedMot,prod,baseUnit,minor,full,rec,pairType,apps,Expr.lbr])
local macro "imaxBelow" : tactic => `(tactic|
  first
  | exact .limax_same _
  | exact .limax_pos _ _ _ (by decide) (by familyMaxFact)
  | apply LIMaxS.limax_plain <;> (first | rfl | (intro h; simp_all [l,u,v,w,w']) | familyDistinctFact))

private theorem minorChecked {G : Context} (s : Slots G) :
    Core.Check G.1 G.2 minor (.pi A (.pi L (.pi carrier carrier'))) := by
  have tt : Core.Check G.1 G.2 t L := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
  have recCall : Core.Check G.1 G.2 ih carrier := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
  have p := appCheck (Γ := G) (A := .sort v) (B := .pi carrier carrier')
    (baseFull (.check_const _ _ 0 _ _ _ rfl s.prod prodLevels ⟨rfl,rfl⟩))
    (CasesOn.typeM tt rfl) rfl (by decide) ⟨rfl,rfl⟩
  have typed : Core.Check G.1 G.2 (pairType m t ih) carrier' :=
    appCheck (Γ := G) (A := carrier) (B := carrier') p recCall rfl (by decide) ⟨rfl,rfl⟩
  have f := lamBind (d := 5) (sortAt G w) typed (by decide) ⟨rfl,rfl⟩
    (by scopeBelow) (by decide) rfl
  have g := lamBind (d := 4) (CasesOn.typeL s.list) f (by decide) ⟨rfl,rfl⟩
    (by scopeBelow) (by decide) rfl
  exact lamBind (d := 3) (CasesOn.typeA G) g (by decide) ⟨rfl,rfl⟩ (by scopeBelow) (by decide) rfl

private def minorWant : Expr :=
  .pi A (.pi L (.pi (.app fixedMot (.bvar 0)) (.app fixedMot (consAt A (.bvar 2) (.bvar 1)))))

private theorem minorConv (G : Context) :
    Core.DefEq G.1 G.2 (.pi A (.pi L (.pi carrier carrier'))) minorWant true := by
  apply piDefEq (d := 3) (by decide) (by decide) (by decide) (by decide) rfl rfl
  apply piDefEq (d := 4) (by decide) (by decide) (by decide) (by decide) rfl rfl
  refine piDefEq2 (d := 5) (fromSort (x := t) rfl)
    (by decide) (by decide) (by decide) (by decide) rfl rfl ?_
  have r : Core.Red G.1 G.2 (.app fixedMot (consAt A h t)) carrier :=
    Recursive.beta (s := G.1) (ds := G.2) (by decide) (by decide) ⟨rfl,rfl⟩
  have inv : Core.DefEq G.1 G.2 carrier carrier' true :=
    baseFull (.defeq_symm _ _ true true (sortConv G) ⟨rfl,rfl,.inr rfl⟩)
  exact baseFull (.defeq_symm _ _ true true
    (baseFull (.defeq_red _ _ _ true true true r (fun _ => inv) (by intro h; contradiction)
      (by intro h; contradiction) ⟨rfl,rfl,.inr rfl⟩)) ⟨rfl,rfl,.inr rfl⟩)

private theorem checkedFull {G : Context} (s : Slots G) :
    Core.Check G.1 G.2 full (.app fixedMot z) := by
  have rc : Core.Check G.1 G.2 rec (recAt (.succ w)) :=
    baseFull (.check_const _ _ 0 _ _ _ rfl s.list.recursor recLevels ⟨rfl,rfl⟩)
  have a := appCheck (Γ := G) (x := A) rc (CasesOn.typeA G) rfl (by decide) ⟨rfl,rfl⟩
  have b := appCheck (Γ := G) (x := fixedMot) a (typeFixed s) rfl (by decide) ⟨rfl,rfl⟩
  have un : Core.Check G.1 G.2 baseUnit carrier :=
    baseFull (.check_const _ _ 0 _ _ _ rfl s.unit unitLevels ⟨rfl,rfl⟩)
  have c := appCheckC (Γ := G) (x := baseUnit) b un (fun _ => fromSort (x := nilAt A) rfl)
    rfl (by decide) ⟨rfl,rfl⟩
  have d := appCheckC (Γ := G) (x := minor) c (minorChecked s) (fun _ => minorConv G)
    rfl (by decide) ⟨rfl,rfl⟩
  exact appCheck (Γ := G) (x := z) d (baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)) rfl (by decide) ⟨rfl,rfl⟩

private theorem checked {G : Context} (s : Slots G) : Core.Check G.1 G.2 value inferredType := by
  have a := lamBind (d := 2) (CasesOn.typeL s.list) (checkedFull s)
    (by decide) ⟨rfl,rfl⟩ (by scopeBelow) (by decide) rfl
  have b := lamBind (d := 1) (CasesOn.typeMot s.list) a
    (by decide) ⟨rfl,rfl⟩ (by scopeBelow) (by decide) rfl
  exact lamBind (d := 0) (sortAt G l) b (by decide) ⟨rfl,rfl⟩
    (by scopeBelow) (by decide) rfl

private theorem formed {G : Context} (s : Slots G) : ∃ k, HasSort G declaredType k := by
  have a := piAt (Γ := G) (d := 2) (CasesOn.typeL s.list) (sortAt G w)
    (by imaxBelow) (by decide) (by decide) rfl rfl
  have b := piAt (Γ := G) (d := 1) (CasesOn.typeMot s.list) a (by imaxBelow)
    (by decide) (by decide) rfl rfl
  exact ⟨_,_,piAt (Γ := G) (d := 0) (sortAt G l) b (by imaxBelow)
    (by decide) (by decide) rfl rfl,.inl rfl⟩

private theorem converts (G : Context) : Converts G inferredType declaredType := by
  refine .inr ?_
  apply piDefEq (d := 0) (by decide) (by decide) (by decide) (by decide) rfl rfl
  apply piDefEq (d := 1) (by decide) (by decide) (by decide) (by decide) rfl rfl
  exact piDefEq (d := 2) (by decide) (by decide) (by decide) (by decide) rfl rfl (betaToSort (x := z) rfl true)

theorem step {G : Context} {auth : Point → Prop} (s : Slots G) (fresh : Fresh G 361)
    (authentic : auth point) : PointStep auth G point (publishPoint G point) := by
  obtain ⟨k,formed⟩ := formed s
  refine .admit fresh authentic ⟨rfl,rfl,by decide⟩ k formed ?_ (fun _ h => nomatch h)
  intro w h
  obtain rfl := Option.some.inj h
  exact ⟨⟨rfl,rfl,by decide⟩,_,checked s,converts G⟩

private def names : Reserved.History := fun
  | 4 => some (.str .anonymous "PUnit")
  | 7 => some (.str .anonymous "PProd")
  | 200 => some ConLeche.listName
  | 218 => some (ConLeche.listName.str "rec")
  | _ => none

theorem exactRecord : Reserved.pointMatches names point = true := by decide

end VLean.TermAdmission.StringWitnessListBelow
