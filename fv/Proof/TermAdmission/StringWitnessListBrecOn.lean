/- The exported List.brecOn projects the motive component returned by
   List.brecOn.go. This file checks the projection at its actual universes. -/
import Proof.TermAdmission.StringWitnessListBelow

set_option autoImplicit false
set_option linter.unusedSimpArgs false
namespace VLean.TermAdmission.StringWitnessListBrecOn
open Core Core.Admission Core.Families Core.Families.Example
open Core.Recursive (baseFull)
open Core.Families.Example.ListStringSlots
open Core.Families.Example.ListStringSlots.CasesOn (m z)
open CoreSoundness.IotaWitness (spine)
open NatAddWitness.PUnitBlock (piAt)
open NatWitnessBitwise (lamBind)
open EqualityElimination (lamCheck)
open StringWitnessListBelow (w w' carrier carrier' prod)

def below (m a x : Expr) := apps (.const 361 [v,u]) [a,m,x]
def product (m a x : Expr) := apps prod [.app m x,below m a x]
def stepType := Expr.pi L (.pi (below m A (.bvar 0)) (.app m (.bvar 1)))
def f := Expr.fvar 3 stepType
def target := Expr.app m z
def goType := close true [f,z,m,A] (product m A z)
def brecType := close true [f,z,m,A] target
def call := apps (.const 362 [v,u]) [A,m,z,f]
def brecValue := close false [f,z,m,A] (.proj 7 0 call)
def point : Point := ⟨364,ConLeche.listName.str "brecOn",2,brecType,.definition brecValue⟩

structure Slots (G : Context) : Prop where
  basis : StringWitnessListBelow.Slots G
  belowTy : G.1.constType 361 2 StringWitnessListBelow.declaredType 0
  goTy : G.1.constType 362 2 goType 0
  mkTy : G.1.constType 8 2 (StructuralShape.pprodCtor 7) 0
  univs : G.2.universeCount 7 = 2
  parent : G.2.ctorOf 8 7 0
  fields : G.2.ctorData 8 2 2 0
  ind : G.2.indData 7 2 0 1 0

private theorem idV : LInstLS v [v,u] v :=
  .linstls_param _ _ _ (.lget_prev [_] _ _ 0 (by decide) (.lget_last [] _ _ rfl))
private theorem idU : LInstLS u [v,u] u := .linstls_param _ _ _ (.lget_last [_] _ _ rfl)
private theorem idW : LInstLS w [v,u] w :=
  .linstls_max _ _ _ _ _ _ (by decide) (.linstls_succ _ _ _ idU) idV (by familyMaxFact)
local macro "listIdLevels" : tactic => `(tactic|
  repeat' first
  | exact .linsts_skip _ _ rfl rfl
  | exact idV
  | exact idU
  | exact idW
  | apply LInstS.linsts_sort <;> try rfl
  | apply LInstS.linsts_const <;> try rfl
  | apply LInstS.linsts_pi <;> try rfl
  | apply LInstS.linsts_app <;> try rfl
  | refine LInstAS.linstas_snoc [_] [_] _ _ _ ?_ ?_
  | refine LInstAS.linstas_snoc [] [] _ _ _ (.linstas_nil _) ?_
  | apply LInstLS.linstls_succ)

theorem belowLevels : LInstS StringWitnessListBelow.declaredType [v,u] StringWitnessListBelow.declaredType := by
  change LInstS (.pi T (.pi (.pi (.app F (.bvar 0)) (.sort v)) (.pi (.app F (.bvar 1)) carrier))) _ _
  unfold T F carrier
  listIdLevels
theorem goLevels : LInstS goType [v,u] goType := by
  change LInstS (.pi T (.pi (.pi (.app F (.bvar 0)) (.sort v)) (.pi (.app F (.bvar 1))
    (.pi (.pi (.app F (.bvar 2)) (.pi (below (.bvar 2) (.bvar 3) (.bvar 0)) (.app (.bvar 3) (.bvar 1))))
      (product (.bvar 2) (.bvar 3) (.bvar 1)))))) _ _
  unfold T F below product prod apps
  listIdLevels

theorem typeBelow {G : Context} (_s : CasesOn.Slots G)
    (b : G.1.constType 361 2 StringWitnessListBelow.declaredType 0) {x : Expr} (hx : Core.Check G.1 G.2 x L) (cx : x.lbr = 0) :
    Core.Check G.1 G.2 (below m A x) carrier := by
  have hh : Core.Check G.1 G.2 (.const 361 [v,u]) StringWitnessListBelow.declaredType :=
    baseFull (.check_const _ _ 0 _ _ _ rfl b belowLevels ⟨rfl,rfl⟩)
  have f := appCheck (Γ := G) (x := A) hh (CasesOn.typeA G) rfl (by decide) ⟨rfl,rfl⟩
  have g : Core.Check G.1 G.2 (apps (.const 361 [v,u]) [A,m]) (.pi L carrier) :=
    appCheck (Γ := G) (x := m) f (baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)) rfl (by decide) ⟨rfl,rfl⟩
  exact appCheck (Γ := G) (B := carrier) g hx cx (by decide)
    ⟨by simp [Expr.lbr,cx,apps,A,T,m,motType,L,familyAt,F],rfl⟩

local macro "brecIMax" : tactic => `(tactic|
  first
  | exact .limax_same _
  | exact .limax_pos _ _ _ (by decide) (by familyMaxFact)
  | apply LIMaxS.limax_plain <;> (first | rfl | (intro h; simp_all [l,u,v,w,w']) | familyDistinctFact))

theorem stepFormed {G : Context} (s : CasesOn.Slots G)
    (b : G.1.constType 361 2 StringWitnessListBelow.declaredType 0) :
    Core.Check G.1 G.2 stepType (.sort (.imax l (.imax w v))) := by
  let j := Expr.fvar 2 L
  have jT : Core.Check G.1 G.2 j L := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
  have inner := piAt (Γ := G) (d := 3) (k := .imax w v) (typeBelow s b jT rfl) (CasesOn.typeM jT rfl)
    (by brecIMax) (by decide) (by decide) rfl rfl
  exact piAt (Γ := G) (d := 2) (CasesOn.typeL s) inner (by brecIMax)
    (by decide) (by decide) rfl rfl

theorem formed {G : Context} (s : Slots G) : ∃ k, HasSort G brecType k := by
  have formed := stepFormed s.basis.list s.belowTy
  have zT : Core.Check G.1 G.2 z L := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
  have a := piAt (Γ := G) (d := 3) formed (CasesOn.typeM zT rfl)
    (by brecIMax) (by decide) (by decide) rfl rfl
  have b := piAt (Γ := G) (d := 2) (CasesOn.typeL s.basis.list) a
    (by brecIMax) (by decide) (by decide) rfl rfl
  have c := piAt (Γ := G) (d := 1) (CasesOn.typeMot s.basis.list) b
    (by brecIMax) (by decide) (by decide) rfl rfl
  have st : Core.Check G.1 G.2 T (.sort (.succ l)) := baseFull (.check_sort _ ⟨rfl,rfl⟩)
  exact ⟨_,_,piAt (Γ := G) (d := 0) st c (by brecIMax) (by decide) (by decide) rfl rfl,.inl rfl⟩

private theorem checkCall {G : Context} (s : Slots G) :
    Core.Check G.1 G.2 call (product m A z) := by
  have hh : Core.Check G.1 G.2 (.const 362 [v,u]) goType :=
    baseFull (.check_const _ _ 0 _ _ _ rfl s.goTy goLevels ⟨rfl,rfl⟩)
  have a := appCheck (Γ := G) (x := A) hh (CasesOn.typeA G) rfl (by decide) ⟨rfl,rfl⟩
  have b := appCheck (Γ := G) (x := m) a (baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)) rfl (by decide) ⟨rfl,rfl⟩
  have c := appCheck (Γ := G) (x := z) b (baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)) rfl (by decide) ⟨rfl,rfl⟩
  exact appCheck (Γ := G) (x := f) c (baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)) rfl (by decide) ⟨rfl,rfl⟩

def mkShift (a b : Level) : Expr :=
  .pi (.sort a) (.pi (.sort b) (.pi (.bvar 1) (.pi (.bvar 1) (apps (.const 7 [a,b]) [.bvar 3,.bvar 2]))))

theorem mkShiftLevels (a b : Level) : LInstS (StructuralShape.pprodCtor 7) [a,b] (mkShift a b) := by
  have h0 : LInstLS (.param 0) [a,b] a := .linstls_param _ _ _ (.lget_prev [_] _ _ 0 (by change 0 + 1 < 2; decide) (.lget_last [] _ _ rfl))
  have h1 : LInstLS (.param 1) [a,b] b := .linstls_param _ _ _ (.lget_last [_] _ _ rfl)
  unfold StructuralShape.pprodCtor mkShift apps
  repeat' first
  | exact .linsts_skip _ _ rfl rfl
  | exact h0
  | exact h1
  | apply LInstS.linsts_pi <;> try rfl
  | apply LInstS.linsts_app <;> try rfl
  | apply LInstS.linsts_const <;> try rfl
  | apply LInstS.linsts_sort <;> try rfl
  | refine LInstAS.linstas_snoc [_] [_] _ _ _ ?_ ?_
  | refine LInstAS.linstas_snoc [] [] _ _ _ (.linstas_nil _) ?_

private theorem inferProduct {G : Context} (s : Slots G) :
    Core.Infer G.1 G.2 (product m A z) carrier' := by
  have pp : Core.Infer G.1 G.2 prod (.pi (.sort v) (.pi carrier carrier')) :=
    baseFull (.infer_const _ _ 0 _ _ _ rfl s.basis.prod StringWitnessListBelow.prodLevels ⟨rfl,rfl⟩)
  have f := appInfer (Γ := G) (x := target) pp rfl (by decide) ⟨rfl,rfl⟩
  exact appInfer (Γ := G) (x := below m A z) f rfl (by decide) ⟨rfl,rfl⟩

private theorem checkProj {G : Context} (s : Slots G) :
    Core.Check G.1 G.2 (.proj 7 0 call) target := by
  let a := target
  let b := below m A z
  let q := product m A z
  refine Recursive.deriveFull (.core (.check_proj _ _ _ _ ?_ ⟨rfl,rfl⟩))
  refine ⟨q,q,StructuralShape.pprodCtor 7,mkShift v w,8,2,0,0,[v,w],
    [a,b],[],[],s.univs.symm,by decide,s.parent,spine 7 [v,w] [a,b],
    rfl,mkShiftLevels v w,checkCall s,.inl rfl,s.ind,s.fields,s.mkTy,?_,rfl,StructuralShape.pprodFormer,
    0,2,.max (.max (.succ .zero) (.param 0)) (.param 1),s.basis.prod,.inl ⟨?_,rfl⟩⟩
  · apply ProjectionRows.Result.proj_result_data a (.pi b q)
    · exact ⟨carrier',w',inferProduct s,.inl rfl,rfl⟩
    · refine .proj_cursor_param [a] b carrier
          (.pi a (.pi (.bvar 1) (apps prod [a,.bvar 2]))) _ ?_ (by decide)
          (plugCorrect [b] rfl (.pi a (.pi (.bvar 1) (apps prod [a,.bvar 2]))) 0 (by decide))
      exact .proj_cursor_param [] a (.sort v) _ _ .proj_cursor_nil (by decide)
        (plugCorrect [a] rfl _ 0 (by decide))
  · exact .pi_tail_step _ _ _ _ (.pi_tail_step _ _ _ _ (.pi_tail_nil _))

local macro "brecScope" : tactic => `(tactic|
  simp [agrees,Example.bind,close,f,stepType,target,call,below,A,T,L,z,m,motType,
    familyAt,F,apps,Expr.lbr])

theorem checked {G : Context} (s : Slots G) : Core.Check G.1 G.2 brecValue brecType := by
  have formed := stepFormed s.basis.list s.belowTy
  have a := lamBind (d := 3) formed (checkProj s)
    (by decide) ⟨rfl,rfl⟩ (by brecScope) (by decide) rfl
  have b := lamBind (d := 2) (CasesOn.typeL s.basis.list) a
    (by decide) ⟨rfl,rfl⟩ (by brecScope) (by decide) rfl
  have c := lamBind (d := 1) (CasesOn.typeMot s.basis.list) b
    (by decide) ⟨rfl,rfl⟩ (by brecScope) (by decide) rfl
  exact lamBind (G := G) (d := 0) (baseFull (.check_sort _ ⟨rfl,rfl⟩)) c
    (by decide) ⟨rfl,rfl⟩ (by brecScope) (by decide) rfl

theorem step {G : Context} {auth : Point → Prop} (s : Slots G) (fresh : Fresh G 364)
    (authentic : auth point) : PointStep auth G point (publishPoint G point) := by
  obtain ⟨k,formed⟩ := formed s
  refine .admit fresh authentic ⟨rfl,rfl,by decide⟩ k formed ?_ (fun _ h => nomatch h)
  intro w h
  obtain rfl := Option.some.inj h
  exact ⟨⟨rfl,rfl,by decide⟩,_,checked s,.inl rfl⟩

private def names : Reserved.History := fun
  | 7 => some (.str .anonymous "PProd")
  | 200 => some ConLeche.listName
  | 361 => some (ConLeche.listName.str "below")
  | 362 => some ((ConLeche.listName.str "brecOn").str "go")
  | _ => none

theorem exactRecord : Reserved.pointMatches names point = true := by decide

end VLean.TermAdmission.StringWitnessListBrecOn
