/- `List.below` at the levels `[S a, a]` of `List.append._f` and `List.concat._f`: the delta of slot 361, three betas,
the ordinary iota step of `List.rec` at a cons and nine betas, down to `PProd (M t) (List.rec … t)`. The motive is the
closed `fun _ => Y → List α`. -/
import Proof.TermAdmission.StringWitnessListMatch
import Proof.TermAdmission.StringWitnessListBelowReduction
import Proof.TermAdmission.NatAddWitnessGo
import Proof.TermAdmission.StringWitnessListBrecOn

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace VLean.TermAdmission.StringListBelowAt
open Core Core.Admission Core.Families Core.Families.Example CoreSoundness
open Core.Recursive (baseFull)
open CoreSoundness.IotaWitness (spine)
open VLean.TermAdmission.StringListMatch (a lv Ls Lc nilE consE Y)
open VLean.Core.Families.Example.ListStringSlots (formerType recursorType consBody)
open VLean.TermAdmission.StringWitnessListBelowReduction (Slots)
open VLean.TermAdmission.StringListMatch renaming T → Ts, A → As

/-- `List.below.{S a, a} A F x`. -/
def bel (F x : Expr) : Expr := apps (.const 361 [lv,a]) [As,F,x]
/-- The motive of the below package: `fun _ => Y → List α`. -/
def Fm (lst : Bool) : Expr := .lam (Ls As) (.pi (Y lst As) (Ls As))

def rL : Level := .succ lv
def carrierS : Expr := .sort lv
def fixedMotS : Expr := .lam (Ls As) carrierS
def unitS : Expr := .const 4 [lv]
def prodC : Expr := .const 7 [lv,lv]
def stepS (lst : Bool) : Expr :=
  .lam As (.lam (Ls As) (.lam carrierS (apps prodC [.app (Fm lst) (.bvar 1),.bvar 0])))
def recG : Expr := .const 218 [rL,a]
def argsAt (lst : Bool) : List Expr := [As,fixedMotS,unitS,stepS lst]
def reduceAt (lst : Bool) (x : Expr) : Expr := apps recG (argsAt lst ++ [x])
def prodAt (lst : Bool) (x : Expr) : Expr := apps prodC [.app (Fm lst) x,reduceAt lst x]

def hd : Expr := .fvar 4 As
def tl : Expr := .fvar 5 (Ls As)
def consH : Expr := consE As hd tl

/-- The instantiated body of `List.below`. -/
def valueAt : Expr :=
  .lam Ts (.lam (.pi (Ls (.bvar 0)) (.sort lv)) (.lam (Ls (.bvar 1))
    (apps recG [.bvar 2,.lam (Ls (.bvar 2)) carrierS,unitS,
      .lam (.bvar 2) (.lam (Ls (.bvar 3)) (.lam carrierS (apps prodC [.app (.bvar 4) (.bvar 1),.bvar 0]))),.bvar 0])))

def consRhsAt (r : Level) : Expr :=
  .lam Ts (.lam (.pi (Ls (.bvar 0)) (.sort r)) (.lam (.app (.bvar 0) (nilE (.bvar 1)))
    (.lam (.pi (.bvar 2) (.pi (Ls (.bvar 3)) (.pi (.app (.bvar 3) (.bvar 0))
      (.app (.bvar 4) (consE (.bvar 5) (.bvar 2) (.bvar 1)))))) 
      (.lam (.bvar 3) (.lam (Ls (.bvar 4))
        (apps (.bvar 2) [.bvar 1,.bvar 0,apps (.const 218 [r,a]) [.bvar 5,.bvar 4,.bvar 3,.bvar 2,.bvar 0]]))))))

private theorem idV (r : Level) : LInstLS (.param 0) [r,a] r :=
  .linstls_param _ _ _ (.lget_prev [_] _ _ 0 (by simp) (.lget_last [] _ _ rfl))
private theorem idU (r : Level) : LInstLS (.param 1) [r,a] a :=
  .linstls_param _ _ _ (.lget_last [_] _ _ rfl)
private theorem idW : LInstLS StringWitnessListBelow.w [lv,a] lv :=
  .linstls_max _ _ _ _ _ _ (by decide) (.linstls_succ _ _ _ (idU lv)) (idV lv) (.lmax_same _)

local macro "rhsLevels" : tactic => `(tactic|
  repeat' first
  | exact .linsts_skip _ _ rfl rfl
  | exact idV _
  | exact idU _
  | exact idW
  | apply LInstS.linsts_sort <;> try rfl
  | apply LInstS.linsts_const <;> try rfl
  | apply LInstS.linsts_pi <;> try rfl
  | apply LInstS.linsts_lam <;> try rfl
  | apply LInstS.linsts_app <;> try rfl
  | refine LInstAS.linstas_snoc [_] [_] _ _ _ ?_ ?_
  | refine LInstAS.linstas_snoc [] [] _ _ _ (.linstas_nil _) ?_
  | apply LInstLS.linstls_succ)

theorem consLevels : LInstS consBody [rL,a] (consRhsAt rL) := by
  change LInstS (VLean.TermAdmission.StringWitnessListBelowReduction.consRhsAt (.param 0)) _ _
  unfold VLean.TermAdmission.StringWitnessListBelowReduction.consRhsAt
    VLean.TermAdmission.StringWitnessListBelowReduction.rhsHeader consRhsAt
  unfold StringListMatch.T StringListMatch.Ls StringListMatch.Lc StringListMatch.nilE StringListMatch.consE
  unfold VLean.Core.Families.Example.ListStringSlots.T VLean.Core.Families.Example.ListStringSlots.F
    VLean.Core.Families.Example.ListStringSlots.nilAt VLean.Core.Families.Example.ListStringSlots.consAt
    VLean.Core.Families.Example.ListStringSlots.N VLean.Core.Families.Example.ListStringSlots.C apps
  rhsLevels

theorem valueLevels : LInstS StringWitnessListBelow.value [lv,a] valueAt := by
  change LInstS (.lam ListStringSlots.T (.lam (.pi (.app ListStringSlots.F (.bvar 0)) (.sort ListStringSlots.v))
    (.lam (.app ListStringSlots.F (.bvar 1))
    (apps StringWitnessListBelow.rec [.bvar 2,.lam (.app ListStringSlots.F (.bvar 2)) StringWitnessListBelow.carrier,
      StringWitnessListBelow.baseUnit,
      .lam (.bvar 2) (.lam (.app ListStringSlots.F (.bvar 3)) (.lam StringWitnessListBelow.carrier
        (StringWitnessListBelow.pairType (.bvar 4) (.bvar 1) (.bvar 0)))),.bvar 0])))) _ _
  unfold valueAt recG unitS prodC carrierS rL StringListMatch.T StringListMatch.Ls StringListMatch.Lc
  unfold StringWitnessListBelow.rec StringWitnessListBelow.carrier StringWitnessListBelow.baseUnit
    StringWitnessListBelow.pairType StringWitnessListBelow.prod
    VLean.Core.Families.Example.ListStringSlots.T VLean.Core.Families.Example.ListStringSlots.F apps
  rhsLevels

def consArgs (lst : Bool) : List Expr := argsAt lst ++ [hd,tl]

theorem consFires {G : Context} (s : Slots G) (lst : Bool) :
    Core.Red G.1 G.2 (reduceAt lst consH) (apps (consRhsAt rL) (consArgs lst)) := by
  let row : RecursorRows.Row :=
    ⟨218,210,0,1,[rL,a],[a],argsAt lst,[],[],consH,consH,[As],[hd,tl],consBody,consRhsAt rL⟩
  apply Recursive.deriveFull
  apply Recursive.FullRow.iota
  apply Recursive.IotaStep.red_iota _ _ row
  · exact ⟨s.recKind,s.recArity.symm,spine 218 [rL,a] (argsAt lst ++ [consH]),s.recData⟩
  · exact .inl rfl
  · exact ⟨s.consKind,s.privRec,s.consPriv,s.consRhsPriv⟩
  · intro h; exact (s.consClass h).elim
  · exact spine 210 [a] [As,hd,tl]
  · exact ⟨rfl,rfl,by rw [s.recArity]; change exprLpb consBody ≤ 2; decide,s.consRec,consLevels,rfl⟩
  · left
    refine ⟨200,1,0,1,0,1,recursorType,.app (.bvar 3) (.bvar 0),formerType,lv,
      s.consOf,s.consData,s.basis.recursor,?_,s.basis.former,.pi_tail_step _ _ _ _ (.pi_tail_nil _),.lp_succ _⟩
    repeat' first | apply PiTail.pi_tail_step | exact .pi_tail_nil _
  · exact ⟨by cases lst <;> rfl,by cases lst <;> rfl⟩

theorem delta {G : Context} (s : Slots G) :
    Core.Red G.1 G.2 (.const 361 [lv,a]) valueAt :=
  baseFull (.red_delta _ _ _ _ _ _ _ rfl s.plain s.notElim s.declValue s.declType valueLevels ⟨rfl,rfl⟩)
theorem delta1 {G : Context} (s : Slots G) :
    Core.Red G.1 G.2 (.app (.const 361 [lv,a]) As) (.app valueAt As) :=
  baseFull (.red_app _ _ _ (delta s) ⟨rfl,rfl⟩)
theorem delta2 {G : Context} (s : Slots G) (lst : Bool) :
    Core.Red G.1 G.2 (apps (.const 361 [lv,a]) [As,Fm lst]) (apps valueAt [As,Fm lst]) :=
  baseFull (.red_app _ _ _ (delta1 s) (by cases lst <;> exact ⟨rfl,rfl⟩))

theorem unfoldCons {G : Context} (s : Slots G) (lst : Bool) :
    Core.Red G.1 G.2 (bel (Fm lst) consH) (reduceAt lst consH) :=
  baseFull (.red_trans _ _ _ (baseFull (.red_app _ _ _ (delta2 s lst) (by cases lst <;> exact ⟨rfl,rfl⟩)))
    (Recursive.betaChainRow (k := 2) (by cases lst <;> rfl) (by cases lst <;> rfl)) (by cases lst <;> exact ⟨rfl,rfl⟩))

theorem reduceCons {G : Context} (s : Slots G) (lst : Bool) :
    Core.Red G.1 G.2 (bel (Fm lst) consH) (prodAt lst tl) :=
  baseFull (.red_trans _ _ _ (unfoldCons s lst)
    (baseFull (.red_trans _ _ _ (consFires s lst)
      (Recursive.betaChainRow (k := 8) (by cases lst <;> rfl) (by cases lst <;> rfl)) (by cases lst <;> exact ⟨rfl,rfl⟩)))
    (by cases lst <;> exact ⟨rfl,rfl⟩))

/-- The `PProd` slots used by the first-field projection. -/
structure ProdSlots (G : Context) : Prop where
  prodTy : G.1.constType 7 2 StructuralShape.pprodFormer 0
  mkTy : G.1.constType 8 2 (StructuralShape.pprodCtor 7) 0
  univs : G.2.universeCount 7 = 2
  parent : G.2.ctorOf 8 7 0
  fields : G.2.ctorData 8 2 2 0
  ind : G.2.indData 7 2 0 1 0

def prodL (l1 l2 : Level) (x y : Expr) : Expr := apps (.const 7 [l1,l2]) [x,y]

theorem pLevels (l1 l2 m1 m : Level) (h1 : LMaxS (.succ .zero) l1 m1) (h2 : LMaxS m1 l2 m) :
    LInstS StructuralShape.pprodFormer [l1,l2] (.pi (.sort l1) (.pi (.sort l2) (.sort m))) := by
  have p0 : LInstLS (.param 0) [l1,l2] l1 :=
    .linstls_param _ _ _ (.lget_prev [l1] _ _ 0 (by simp) (.lget_last [] _ _ rfl))
  have p1 : LInstLS (.param 1) [l1,l2] l2 := .linstls_param _ _ _ (.lget_last [l1] _ _ rfl)
  have out : LInstLS (.max (.max (.succ .zero) (.param 0)) (.param 1)) [l1,l2] m :=
    .linstls_max _ _ _ _ _ _ (by decide)
      (.linstls_max _ _ _ _ _ _ (by decide) (.linstls_skip _ _ rfl) p0 h1) p1 h2
  exact .linsts_pi _ _ _ _ _ rfl (.linsts_sort _ _ _ rfl p0)
    (.linsts_pi _ _ _ _ _ rfl (.linsts_sort _ _ _ rfl p1) (.linsts_sort _ _ _ rfl out))

/-- The first `PProd.{l1,l2}` field of a closed expression whose type reduces to (or is) `PProd a b`. -/
theorem firstField {G : Context} (s : ProdSlots G) (l1 l2 m1 m : Level) (h1 : LMaxS (.succ .zero) l1 m1)
    (h2 : LMaxS m1 l2 m) (hz : m.isZero = false) {e type a b : Expr}
    (checked : Core.Check G.1 G.2 e type) (red : type = prodL l1 l2 a b ∨ Core.Red G.1 G.2 type (prodL l1 l2 a b))
    (ce : e.lbr = 0) (ca : a.lbr = 0) (cb : b.lbr = 0) :
    Core.Check G.1 G.2 (.proj 7 0 e) a := by
  let family := prodL l1 l2 a b
  have hf : Core.Infer G.1 G.2 (.const 7 [l1,l2]) (.pi (.sort l1) (.pi (.sort l2) (.sort m))) :=
    baseFull (.infer_const _ _ 0 _ _ _ rfl s.prodTy (pLevels l1 l2 m1 m h1 h2) ⟨rfl,rfl⟩)
  have ha := appInfer (Γ := G) (x := a) (B := .pi (.sort l2) (.sort m)) hf ca (by simp [Expr.lbr])
    ⟨by simp [Expr.lbr,ca],rfl⟩
  have inf : Core.Infer G.1 G.2 family (.sort m) :=
    appInfer (Γ := G) (x := b) (B := .sort m) ha cb (by simp [Expr.lbr])
      ⟨by simp [Expr.lbr,ca,cb],rfl⟩
  refine Recursive.deriveFull (.core (.check_proj _ _ _ _ ?_ ⟨ce,ca⟩))
  refine ⟨type,family,StructuralShape.pprodCtor 7,StringWitnessListBrecOn.mkShift l1 l2,8,2,0,0,[l1,l2],
    [a,b],[],[],s.univs.symm,by decide,s.parent,IotaWitness.spine 7 [l1,l2] [a,b],
    rfl,StringWitnessListBrecOn.mkShiftLevels l1 l2,checked,red,s.ind,s.fields,s.mkTy,?_,
    rfl,StructuralShape.pprodFormer,0,2,.max (.max (.succ .zero) (.param 0)) (.param 1),s.prodTy,
    .inl ⟨.pi_tail_step _ _ _ _ (.pi_tail_step _ _ _ _ (.pi_tail_nil _)),rfl⟩⟩
  apply ProjectionRows.Result.proj_result_data a (.pi b family)
  · exact ⟨_,m,inf,.inl rfl,hz⟩
  · have c₂ : (Expr.pi a (.pi (.bvar 1) (prodL l1 l2 a (.bvar 2)))).lbr ≤ 1 := by
      simp [prodL,apps,Expr.lbr,ca]
    have c₁ : arrayLbr [a] = 0 := by simp [arrayLbr,ca]
    have c₃ : arrayLbr [b] = 0 := by simp [arrayLbr,cb]
    refine .proj_cursor_param [a] b (.sort l2)
      (.pi a (.pi (.bvar 1) (prodL l1 l2 a (.bvar 2)))) _ ?_ (by simp) ?_
    · exact .proj_cursor_param [] a (.sort l1) _ _ .proj_cursor_nil (by simp)
        (plugCorrect [a] c₁ _ 0 (by change (Expr.pi (.sort l2) (.pi (.bvar 1) (.pi (.bvar 1) (prodL l1 l2 (.bvar 3) (.bvar 2))))).lbr ≤ 1; simp [prodL,apps,Expr.lbr]))
    · have h := plugCorrect [b] c₃ (.pi a (.pi (.bvar 1) (prodL l1 l2 a (.bvar 2)))) 0 c₂
      rw [show plug [b] 0 (.pi a (.pi (.bvar 1) (prodL l1 l2 a (.bvar 2)))) =
          .pi a (.pi b (prodL l1 l2 a b)) by
        have h₀ : plug [b] 0 a = a := by
          exact NatAddGo.plugClosed [b] ca 0
        have h₁ : plug [b] 2 a = a := by
          exact NatAddGo.plugClosed [b] ca 2
        simp [plug,prodL,apps,h₀,h₁]] at h
      exact h

theorem lvMax1 : LMaxS (.succ .zero) lv (.max (.succ .zero) lv) := by
  unfold lv a
  familyMaxFact
theorem lvMax2 : LMaxS (.max (.succ .zero) lv) lv (.max (.succ .zero) lv) :=
  .lmax_absorb_l _ _ _ (.inr rfl)

/-- The projection `(below at cons).1` has type `Fm tl` at the levels of `append._f` and `concat._f`. -/
theorem projChecked {G : Context} (s : Slots G) (p : ProdSlots G) (lst : Bool) :
    Core.Check G.1 G.2 (.proj 7 0 (.fvar 7 (bel (Fm lst) consH))) (.app (Fm lst) tl) :=
  firstField p lv lv _ _ lvMax1 lvMax2 rfl (baseFull (.check_fvar _ _ (by cases lst <;> exact ⟨rfl,rfl⟩)))
    (.inr (reduceCons s lst)) rfl (by cases lst <;> rfl) (by cases lst <;> rfl)

end VLean.TermAdmission.StringListBelowAt
