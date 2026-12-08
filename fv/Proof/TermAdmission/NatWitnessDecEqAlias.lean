/- DecidableEq is the exported polymorphic abbreviation. Its two closed
   instances use the corresponding checked decider through delta and beta. -/
import Proof.TermAdmission.NatWitnessDecEq

set_option autoImplicit false
set_option linter.unusedSimpArgs false
namespace VLean.TermAdmission.NatWitnessDecEqAlias
open Core Core.Admission Core.Families Core.Families.Example
open Core.Recursive (baseFull)
open Core.Families.Example.Natural (L N)
open NatAddWitness.PUnitBlock (piAt)
open NatAddWitness.PProdBlock (offOne offParam normOne normParam nonMaxOne nonMaxParam baseZero)
open NatAddWitnessCases (fixedConst)
open NatAddWitnessCases.MatchOne (piDefEq)
open EqualityElimination (lamCheck)

private abbrev u : Level := .param 0
private abbrev A : Expr := .fvar 0 (.sort u)
private abbrev P : Expr := .sort .zero
private def dec (e : Expr) := Expr.app (.const 162 []) e
private def eqN (w : Level) (α a b : Expr) := NatModuloNamedPattern.eq w α a b
def typeAt (w : Level) : Expr := .pi (.sort w) (.sort (.max L w))
def valueAt (w : Level) : Expr :=
  .lam (.sort w) (.pi (.bvar 0) (.pi (.bvar 1) (dec (eqN w (.bvar 2) (.bvar 1) (.bvar 0)))))
def point : Point := ⟨131,.str .anonymous "DecidableEq",1,typeAt u,.definition (valueAt u)⟩

private theorem maxNorm {a b : Level} (one : LArg (.max a b) L)
    (param : LArg (.max a b) u) (dom : LDom (.max a b) [u,L]) :
    LNorm (.max a b) (.max L u) := by
  refine .lnorm_max _ a b _ L 0 1 [u,L] (.loffset_base _ (fun _ h => nomatch h)) ?_ dom
  refine .lnlist_snoc _ L .zero u u u L (.max L u) 0 1 0 0 1 [u] one offOne (by simp) ?_
    (offParam 0) ?_ offOne ?_ rfl (fun _ => by decide)
  · exact .lnlist_one _ u u u 0 0 param (offParam 0) (offParam 0)
  · exact .llt_zero _ _ 0 0 u (.loffset_base _ baseZero) (offParam 0) (fun h => nomatch h)
  · familyMaxFact


private theorem domL : LDom L [u,L] :=
  .ldom_leaf _ _ _ nonMaxOne normOne
    (.ldomn_leaf _ L .zero .zero _ 1 1 1 nonMaxOne (.lget_last [u] _ _ rfl)
      offOne offOne (Nat.le_refl _) (.inl rfl))
private theorem domU : LDom u [u,L] :=
  .ldom_leaf _ _ _ (nonMaxParam 0) (normParam 0)
    (.ldomn_leaf _ u u u _ 0 0 0 (nonMaxParam 0) (.lget_prev [u] _ _ 0 (by decide) (.lget_last [] _ _ rfl))
      (offParam 0) (offParam 0) (Nat.le_refl _) (.inr rfl))

private theorem normLeft : LNorm (.max u L) (.max L u) :=
  maxNorm (.lnorm_arg _ _ L L L (.lflat_r _ _ _ (.lflat_leaf _ nonMaxOne)) normOne (.lflat_leaf _ nonMaxOne))
    (.lnorm_arg _ _ u u u (.lflat_l _ _ _ (.lflat_leaf _ (nonMaxParam 0))) (normParam 0) (.lflat_leaf _ (nonMaxParam 0)))
    (.ldom_max _ _ _ domU domL)
private theorem normRight : LNorm (.max L u) (.max L u) :=
  maxNorm (.lnorm_arg _ _ L L L (.lflat_l _ _ _ (.lflat_leaf _ nonMaxOne)) normOne (.lflat_leaf _ nonMaxOne))
    (.lnorm_arg _ _ u u u (.lflat_r _ _ _ (.lflat_leaf _ (nonMaxParam 0))) (normParam 0) (.lflat_leaf _ (nonMaxParam 0)))
    (.ldom_max _ _ _ domL domU)

structure Slots (G : Context) : Prop where
  eq : G.1.constType 170 1 QuotientPackage.eqType 0
  decFormer : G.1.constType 162 0 DecidableClass.formerType 0

private theorem sortAt (G : Context) (w : Level) : Core.Check G.1 G.2 (.sort w) (.sort (.succ w)) :=
  baseFull (.check_sort _ ⟨rfl,rfl⟩)
private theorem xType (G : Context) (i : Nat) : Core.Check G.1 G.2 (.fvar i A) A :=
  baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
private theorem typeA (G : Context) : Core.Check G.1 G.2 A (.sort u) :=
  baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)

theorem formed (G : Context) : ∃ w, HasSort G (typeAt u) w :=
  ⟨_,_,piAt (Γ := G) (d := 0) (sortAt G u) (sortAt G (.max L u))
    (LIMaxS.limax_pos _ _ _ rfl (by familyMaxFact)) (by decide) (by decide) rfl rfl,.inl rfl⟩

theorem checked {G : Context} (s : Slots G) :
    Core.Check G.1 G.2 (valueAt u) (.pi (.sort u) (.sort (.max u L))) := by
  have prop := NatModuloNamedPattern.typedEq s.eq u (typeA G) (xType G 1) (xType G 2) rfl rfl rfl
  have call := appCheck (Γ := G) (A := P) (B := .sort L) (fixedConst s.decFormer rfl rfl rfl) prop
    rfl (by decide) ⟨rfl,rfl⟩
  have pi₂ := piAt (Γ := G) (d := 2) (typeA G) call (.limax_pos _ _ _ rfl (by familyMaxFact))
    (by decide) (by decide) rfl rfl
  have pi₁ := piAt (Γ := G) (d := 1) (typeA G) pi₂
    (.limax_pos _ _ _ rfl (.lmax_absorb_r _ _ _ (.inl rfl))) (by decide) (by decide) rfl rfl
  exact lamCheck (Γ := G) (d := 0) (D := .sort u) (b := .pi (.bvar 0) (.pi (.bvar 1)
      (dec (eqN u (.bvar 2) (.bvar 1) (.bvar 0))))) (sortAt G u) (by exact pi₁)
    (by decide) ⟨rfl,rfl⟩ (by simp [agrees,Example.bind]) (by decide)

theorem step {G : Context} {auth : Point → Prop} (s : Slots G)
    (fresh : Fresh G 131) (matched : auth point) : PointStep auth G point (publishPoint G point) := by
  obtain ⟨k,formed⟩ := formed G
  refine .admit fresh matched ⟨rfl,rfl,by decide⟩ k formed ?_ (fun _ h => nomatch h)
  intro body h
  obtain rfl : valueAt u = body := Option.some.inj h
  refine ⟨⟨rfl,rfl,by decide⟩,_,checked s,.inr ?_⟩
  exact piDefEq (d := 0) (by decide) (by decide) (by decide) (by decide) rfl rfl
    (baseFull (.defeq_sort _ _ _ true true normLeft normRight ⟨rfl,rfl,.inr rfl⟩))

private def hist : Reserved.History := fun i =>
  if i = 170 then some ConLeche.eqName else if i = 162 then some (.str .anonymous "Decidable") else none

theorem authenticated : Reserved.pointMatches hist point = true := by decide

private def data (isBool : Bool) : Expr := .const (if isBool then 15 else 0) []
private def decl (isBool : Bool) : Nat := if isBool then 130 else 127
def instanceType (isBool : Bool) := Expr.app (.const 131 [L]) (data isBool)
def instancePoint (isBool : Bool) : Point :=
  ⟨if isBool then 195 else 194,.str .anonymous (if isBool then "instDecidableEqBool" else "instDecidableEqNat"),
    0,instanceType isBool,.definition (.const (decl isBool) [])⟩

structure InstanceSlots (isBool : Bool) (G : Context) : Prop where
  alias : G.1.constType 131 1 (typeAt u) 0
  value : G.1.constValue 131 (valueAt u) 0
  plain : G.1.natOpClass 131 = 0
  noElim : G.1.eliminator 131 = false
  former : G.1.constType (if isBool then 15 else 0) 0 (.sort L) 0
  decider : G.1.constType (decl isBool) 0 (NatWitnessDecEq.decType isBool) 0

private theorem typeLevels : LInstS (typeAt u) [L] (.pi (.sort L) (.sort L)) := by
  have lu : LInstLS u [L] L := .linstls_param _ _ _ (.lget_last [] _ _ rfl)
  exact .linsts_pi _ _ _ _ _ rfl (.linsts_sort _ _ _ rfl lu)
    (.linsts_sort _ _ _ rfl (.linstls_max _ _ _ _ _ _ (by decide)
      (.linstls_skip _ _ rfl) lu (.lmax_same _)))

private theorem valueLevels : LInstS (valueAt u) [L] (valueAt L) := by
  unfold valueAt dec eqN NatModuloNamedPattern.eq apps
  repeat' first
  | exact .linsts_skip _ _ rfl rfl
  | exact .lget_last [] _ _ rfl
  | refine LInstAS.linstas_snoc [] [] _ _ _ (.linstas_nil _) ?_
  | apply LInstS.linsts_pi <;> try rfl
  | apply LInstS.linsts_lam <;> try rfl
  | apply LInstS.linsts_app <;> try rfl
  | apply LInstS.linsts_sort <;> try rfl
  | apply LInstS.linsts_const <;> try rfl
  | apply LInstLS.linstls_param

theorem instanceFormed {G : Context} {k : Bool} (s : InstanceSlots k G) : HasSort G (instanceType k) L := by
  have f : Core.Check G.1 G.2 (.const 131 [L]) (.pi (.sort L) (.sort L)) :=
    baseFull (.check_const _ _ 0 _ _ _ rfl s.alias typeLevels ⟨rfl,rfl⟩)
  exact ⟨_,appCheck (Γ := G) (A := .sort L) (B := .sort L) f
    (fixedConst s.former rfl rfl rfl) rfl (by decide) ⟨rfl,rfl⟩,.inl rfl⟩

theorem instanceRed {G : Context} {k : Bool} (s : InstanceSlots k G) :
    Core.Red G.1 G.2 (instanceType k) (NatWitnessDecEq.decType k) := by
  have d : Core.Red G.1 G.2 (.const 131 [L]) (valueAt L) :=
    baseFull (.red_delta _ _ _ _ _ _ _ rfl s.plain s.noElim s.value s.alias valueLevels ⟨rfl,rfl⟩)
  have f : Core.Red G.1 G.2 (instanceType k) (.app (valueAt L) (data k)) :=
    baseFull (.red_app _ _ _ d ⟨rfl,rfl⟩)
  have b : Core.Red G.1 G.2 (.app (valueAt L) (data k)) (NatWitnessDecEq.decType k) :=
    Recursive.betaStepRow rfl ⟨rfl,rfl⟩
  exact NatAddGo.redTrans f b ⟨rfl,rfl⟩

private theorem instanceConverts {G : Context} {k : Bool} (s : InstanceSlots k G) :
    Converts G (NatWitnessDecEq.decType k) (instanceType k) := by
  have r := instanceRed s
  exact .inr (baseFull (.defeq_symm _ _ true false
    (baseFull (.defeq_red _ _ _ true true false r (fun h => nomatch h) (fun _ => rfl)
      (fun _ => .shape_other _ _ [] (.spine_head _ (fun _ _ h => nomatch h)) trivial)
      ⟨rfl,rfl,.inr rfl⟩)) ⟨rfl,rfl,.inl rfl⟩))

theorem instanceStep {G : Context} {k : Bool} {auth : Point → Prop} (s : InstanceSlots k G)
    (fresh : Fresh G (instancePoint k).index) (matched : auth (instancePoint k)) :
    PointStep auth G (instancePoint k) (publishPoint G (instancePoint k)) := by
  refine .admit fresh matched ⟨rfl,rfl,of_decide_eq_true rfl⟩ L (instanceFormed s) ?_ (fun _ h => nomatch h)
  intro body h
  obtain rfl : Expr.const (decl k) [] = body := Option.some.inj h
  exact ⟨⟨rfl,rfl,of_decide_eq_true rfl⟩,_,fixedConst s.decider rfl rfl rfl,instanceConverts s⟩

private def instHist : Reserved.History := fun i =>
  match i with
  | 0 => some ConLeche.natName
  | 15 => some ConLeche.boolName
  | 127 => some (NatWitnessDecEq.eqName false)
  | 130 => some (NatWitnessDecEq.eqName true)
  | 131 => some (.str .anonymous "DecidableEq")
  | _ => none

theorem instanceAuthenticated (k : Bool) : Reserved.pointMatches instHist (instancePoint k) = true := by
  cases k <;> decide

end VLean.TermAdmission.NatWitnessDecEqAlias
