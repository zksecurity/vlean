/- The exported Boolean comparison only needs a dependent two-way match.
   Its branches are suspended over the exact Unit instance. -/
import Proof.TermAdmission.NatWitnessBoolOps

set_option autoImplicit false
set_option linter.unusedSimpArgs false
namespace VLean.TermAdmission.NatWitnessBoolEq
open Core Core.Admission Core.Families Core.Families.Example
open Core.Recursive (baseFull)
open Core.Families.Example.Natural (L)
open BoolWitness (choice left right)
open NatAddWitness.PUnitBlock (piAt)
open NatAddWitnessCases (fixedConst)
open NatAddWitnessCases.MatchOne (appCheckC piDefEq)
open EqualityElimination (lamCheck)

private abbrev u : Level := .param 0
private abbrev U : Expr := .const 22 []
private abbrev unit : Expr := .const 23 []
private def motiveTy (w : Level) := Expr.pi choice (.sort w)
private def m := Expr.fvar 0 (motiveTy u)
private def y := Expr.fvar 1 choice
private def lft := Expr.fvar 2 (.pi U (.app m left))
private def rgt := Expr.fvar 3 (.pi U (.app m right))
private def mt : Expr := .lam choice (.app m (.bvar 0))
def matchTypeAt (w : Level) : Expr :=
  .pi (motiveTy w) (.pi choice (.pi (.pi U (.app (.bvar 2) left))
    (.pi (.pi U (.app (.bvar 3) right)) (.app (.bvar 3) (.bvar 2)))))
def matchValue : Expr :=
  .lam (motiveTy u) (.lam choice (.lam (.pi U (.app (.bvar 2) left))
    (.lam (.pi U (.app (.bvar 3) right)) (apps (.const 157 [u])
      [.lam choice (.app (.bvar 4) (.bvar 0)),.bvar 2,.app (.bvar 1) unit,.app (.bvar 0) unit]))))
def matchName := ((ConLeche.boolName.str "Internal").str "and").str "match_1"
def matchPoint : Point := ⟨197,matchName,1,matchTypeAt u,.definition matchValue⟩

private def casesAt (w : Level) : Expr :=
  .pi (motiveTy w) (.pi choice (.pi (.app (.bvar 1) left) (.pi (.app (.bvar 2) right) (.app (.bvar 3) (.bvar 2)))))
local macro "boolEqLevels" : tactic => `(tactic|
  repeat' first
  | exact .linsts_skip _ _ rfl rfl
  | exact .lget_last [] _ _ rfl
  | apply LInstS.linsts_pi <;> try rfl
  | apply LInstS.linsts_app <;> try rfl
  | apply LInstS.linsts_sort <;> try rfl
  | apply LInstLS.linstls_param)
private theorem casesLevel : LInstS NatBoolCases.casesType [u] (casesAt u) := by
  unfold NatBoolCases.casesType BoolWitness.motiveType casesAt motiveTy
  boolEqLevels
theorem matchLevel : LInstS (matchTypeAt u) [L] (matchTypeAt L) := by
  unfold matchTypeAt motiveTy; boolEqLevels

structure MatchSlots (G : Context) : Prop where
  base : NatBoolCases.Slots G
  unitType : G.1.constType 22 0 (.sort L) 0
  unitCtor : G.1.constType 23 0 U 0
  cases : G.1.constType 157 1 NatBoolCases.casesType 0

private theorem typeB {G : Context} (s : NatBoolCases.Slots G) :
    Core.Check G.1 G.2 choice (.sort L) := NatBoolCases.BoolType G s
private theorem vB (G : Context) (i : Nat) : Core.Check G.1 G.2 (.fvar i choice) choice :=
  baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
private theorem mtForm {G : Context} (s : MatchSlots G) :
    Core.Check G.1 G.2 (motiveTy u) (.sort (.max L (.succ u))) :=
  piAt (Γ := G) (d := 4) (typeB s.base) (baseFull (.check_sort _ ⟨rfl,rfl⟩))
    (by familyImaxFact) (by decide) (by decide) rfl rfl
private theorem mAt {G : Context} {v : Expr} (t : Core.Check G.1 G.2 v choice) (c : v.lbr = 0) :
    Core.Check G.1 G.2 (.app m v) (.sort u) :=
  appCheck (Γ := G) (A := choice) (B := .sort u) (baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)) t
    c (by decide) ⟨by simp [Expr.lbr,m,motiveTy,choice,c],rfl⟩

private theorem leftForm {G : Context} (s : MatchSlots G) :
    Core.Check G.1 G.2 (.pi U (.app m left)) (.sort u) :=
  piAt (Γ := G) (d := 4) (fixedConst s.unitType rfl rfl rfl) (mAt (fixedConst s.base.low rfl rfl rfl) rfl)
    (.limax_one_l _ rfl) (by decide) (by decide) rfl rfl
private theorem rightForm {G : Context} (s : MatchSlots G) :
    Core.Check G.1 G.2 (.pi U (.app m right)) (.sort u) :=
  piAt (Γ := G) (d := 4) (fixedConst s.unitType rfl rfl rfl) (mAt (fixedConst s.base.high rfl rfl rfl) rfl)
    (.limax_one_l _ rfl) (by decide) (by decide) rfl rfl

theorem matchFormed {G : Context} (s : MatchSlots G) : ∃ k, HasSort G (matchTypeAt u) k := by
  have f₃ := piAt (Γ := G) (d := 3) (rightForm s) (mAt (vB G 1) rfl) (.limax_same _)
    (by decide) (by decide) rfl rfl
  have f₂ := piAt (Γ := G) (d := 2) (leftForm s) f₃ (.limax_same _) (by decide) (by decide) rfl rfl
  have f₁ := piAt (Γ := G) (d := 1) (typeB s.base) f₂ (.limax_one_l _ rfl) (by decide) (by decide) rfl rfl
  exact ⟨_,_,piAt (Γ := G) (d := 0) (mtForm s) f₁ (by familyImaxFact) (by decide) (by decide) rfl rfl,.inl rfl⟩

private theorem fromMt {G : Context} (x : Expr) (cl : x.lbr = 0) :
    Core.DefEq G.1 G.2 (.app mt x) (.app m x) true := by
  have a : (Expr.app mt x).lbr = 0 := by simp [Expr.lbr,mt,m,motiveTy,choice,cl]
  have b : (Expr.app m x).lbr = 0 := by simp [Expr.lbr,m,motiveTy,choice,cl]
  exact baseFull (.defeq_red _ _ _ true true false
    (Recursive.betaStepRow (by simp [Recursive.betaStep,Recursive.openOne,mt,m,motiveTy,choice]) ⟨a,b⟩)
    (fun h => nomatch h) (fun _ => rfl)
    (fun _ => .shape_other _ m [x] (.spine_app _ _ _ [] (.spine_head _ (fun _ _ h => nomatch h))) trivial)
    ⟨a,b,.inr rfl⟩)

private theorem toMt {G : Context} (x : Expr) (cl : x.lbr = 0) :
    Core.DefEq G.1 G.2 (.app m x) (.app mt x) true :=
  baseFull (.defeq_symm _ _ true true (fromMt x cl)
    ⟨by simp [Expr.lbr,m,motiveTy,choice,cl],by simp [Expr.lbr,mt,m,motiveTy,choice,cl],.inr rfl⟩)

private def body := apps (.const 157 [u]) [mt,y,.app lft unit,.app rgt unit]
private def inferred : Expr :=
  .pi (motiveTy u) (.pi choice (.pi (.pi U (.app (.bvar 2) left))
    (.pi (.pi U (.app (.bvar 3) right)) (.app (.lam choice (.app (.bvar 4) (.bvar 0))) (.bvar 2)))))

private theorem checkedBody {G : Context} (s : MatchSlots G) : Core.Check G.1 G.2 body (.app mt y) := by
  have c : Core.Check G.1 G.2 (.const 157 [u]) (casesAt u) :=
    baseFull (.check_const _ _ 0 _ _ _ rfl s.cases casesLevel ⟨rfl,rfl⟩)
  have f : Core.Check G.1 G.2 mt (motiveTy u) :=
    lamCheck (Γ := G) (d := 4) (D := choice) (b := .app m (.bvar 0)) (typeB s.base)
      (mAt (vB G 4) rfl) (by decide) ⟨rfl,rfl⟩ trivial (by decide)
  have t := appCheck (Γ := G) (A := motiveTy u) (B := _) c f rfl (by decide) ⟨rfl,rfl⟩
  have p := appCheck (Γ := G) (A := choice) (B := _) t (vB G 1) rfl (by decide) ⟨rfl,rfl⟩
  have uc := fixedConst s.unitCtor rfl rfl rfl
  have lo : Core.Check G.1 G.2 (.app lft unit) (.app m left) :=
    appCheck (Γ := G) (A := U) (B := .app m left) (baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)) uc
      rfl (by decide) ⟨rfl,rfl⟩
  have hi : Core.Check G.1 G.2 (.app rgt unit) (.app m right) :=
    appCheck (Γ := G) (A := U) (B := .app m right) (baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)) uc
      rfl (by decide) ⟨rfl,rfl⟩
  have l := appCheckC (Γ := G) (A := .app mt left) (A' := .app m left) (B := _) p lo (fun _ => toMt left rfl)
    rfl (by decide) ⟨rfl,rfl⟩
  exact appCheckC (Γ := G) (A := .app mt right) (A' := .app m right) (B := .app mt y)
    l hi (fun _ => toMt right rfl) rfl (by decide) ⟨rfl,rfl⟩

private def b₃ := Example.bind 3 0 body
private def b₂ := Example.bind 2 0 (.lam (.pi U (.app m right)) b₃)
private def b₁ := Example.bind 1 0 (.lam (.pi U (.app m left)) b₂)
private def b₀ := Example.bind 0 0 (.lam choice b₁)

local macro "bindsBool" : tactic => `(tactic|
  simp [agrees,Example.bind,mt,m,y,choice,motiveTy,left,right])

theorem matchChecked {G : Context} (s : MatchSlots G) : Core.Check G.1 G.2 matchValue inferred := by
  have f₃ := lamCheck (Γ := G) (d := 3) (D := .pi U (.app m right)) (b := b₃)
    (rightForm s) (by exact checkedBody s) (by decide) ⟨rfl,rfl⟩ (by bindsBool) (by decide)
  have f₂ := lamCheck (Γ := G) (d := 2) (D := .pi U (.app m left)) (b := b₂)
    (leftForm s) (by exact f₃) (by decide) ⟨rfl,rfl⟩ (by bindsBool) (by decide)
  have f₁ := lamCheck (Γ := G) (d := 1) (D := choice) (b := b₁)
    (typeB s.base) (by exact f₂) (by decide) ⟨rfl,rfl⟩ (by bindsBool) (by decide)
  exact lamCheck (Γ := G) (d := 0) (D := motiveTy u) (b := b₀)
    (mtForm s) (by exact f₁) (by decide) ⟨rfl,rfl⟩ (by bindsBool) (by decide)

private theorem matchConverts {G : Context} : Converts G inferred (matchTypeAt u) := by
  apply Or.inr
  apply piDefEq (d := 0) (by decide) (by decide) (by decide) (by decide) rfl rfl
  apply piDefEq (d := 1) (by decide) (by decide) (by decide) (by decide) rfl rfl
  apply piDefEq (d := 2) (by decide) (by decide) (by decide) (by decide) rfl rfl
  apply piDefEq (d := 3) (by decide) (by decide) (by decide) (by decide) rfl rfl
  exact fromMt y rfl

theorem matchStep {G : Context} {auth : Point → Prop} (s : MatchSlots G)
    (fresh : Fresh G 197) (matched : auth matchPoint) : PointStep auth G matchPoint (publishPoint G matchPoint) := by
  obtain ⟨k,formed⟩ := matchFormed s
  refine .admit fresh matched ⟨rfl,rfl,by decide⟩ k formed ?_ (fun _ h => nomatch h)
  intro body h
  obtain rfl : matchValue = body := Option.some.inj h
  exact ⟨⟨rfl,rfl,by decide⟩,_,matchChecked s,matchConverts⟩

private def hist : Reserved.History := fun i =>
  match i with
  | 15 => some ConLeche.boolName
  | 16 => some ConLeche.boolFalseName
  | 17 => some ConLeche.boolTrueName
  | 22 => some (.str .anonymous "Unit")
  | 23 => some (.str (.str .anonymous "Unit") "unit")
  | 157 => some (ConLeche.boolName.str "casesOn")
  | _ => none

theorem matchAuthenticated : Reserved.pointMatches hist matchPoint = true := by decide

private def constM := Expr.lam choice choice
private def a := Expr.fvar 0 choice
private def b := Expr.fvar 1 choice
def beqValue : Expr :=
  .lam choice (.lam choice (apps (.const 197 [L])
    [constM,.bvar 0,.lam U (.app (.const 196 []) (.bvar 2)),.lam U (.bvar 2)]))
def beqPoint : Point :=
  ⟨198,ConLeche.boolName.str "beq",0,NatWitnessBoolOps.binaryType,.definition beqValue⟩

structure BeqSlots (G : Context) : Prop where
  base : NatBoolCases.Slots G
  unitType : G.1.constType 22 0 (.sort L) 0
  matchDecl : G.1.constType 197 1 (matchTypeAt u) 0
  notDecl : G.1.constType 196 0 NatWitnessBoolOps.unaryType 0
  boolClass : G.1.natOpClass 15 = 0
  boolElim : G.1.eliminator 15 = false

private theorem fromConst {G : Context} (s : BeqSlots G) (x : Expr) (c : x.lbr = 0) :
    Core.DefEq G.1 G.2 (.app constM x) choice true := by
  have closed : (Expr.app constM x).lbr = 0 := by simp [Expr.lbr,c,constM,choice]
  exact baseFull (.defeq_red _ _ _ true true false
    (Recursive.betaStepRow (by simp [Recursive.betaStep,Recursive.openOne,constM,choice]) ⟨closed,rfl⟩)
    (fun h => nomatch h) (fun _ => rfl)
    (fun _ => .shape_const _ 15 [] [] (.spine_head _ (fun _ _ h => nomatch h)) s.boolElim
      (fun h _ => (h s.boolClass).elim) (fun _ => by decide)) ⟨closed,rfl,.inr rfl⟩)

private theorem sideConv {G : Context} (s : BeqSlots G) (x : Expr)
    (h : x = left ∨ x = right) :
    Core.DefEq G.1 G.2 (.pi U choice) (.pi U (.app constM x)) true := by
  rcases h with rfl | rfl <;>
    (apply piDefEq (d := 2) (by decide) (by decide) (by decide) (by decide) rfl rfl
     exact baseFull (.defeq_symm _ _ true true (fromConst s _ rfl) ⟨rfl,rfl,.inr rfl⟩))

private def beqBody := apps (.const 197 [L]) [constM,b,.lam U (.app (.const 196 []) a),.lam U a]

private theorem beqBodyChecked {G : Context} (s : BeqSlots G) :
    Core.Check G.1 G.2 beqBody (.app constM b) := by
  have typeU := fixedConst s.unitType rfl rfl rfl
  have na := appCheck (Γ := G) (A := choice) (B := choice)
    (fixedConst s.notDecl rfl rfl rfl) (vB G 0) rfl (by decide) ⟨rfl,rfl⟩
  have f₀ : Core.Check G.1 G.2 (.lam U (.app (.const 196 []) a)) (.pi U choice) :=
    lamCheck (Γ := G) (d := 2) (D := U) (b := .app (.const 196 []) a) (T := choice)
      typeU na (by decide) ⟨rfl,rfl⟩ (by simp [agrees,choice]) (by decide)
  have f₁ : Core.Check G.1 G.2 (.lam U a) (.pi U choice) :=
    lamCheck (Γ := G) (d := 2) (D := U) (b := a) (T := choice)
      typeU (vB G 0) (by decide) ⟨rfl,rfl⟩ (by simp [agrees,choice]) (by decide)
  have mt : Core.Check G.1 G.2 constM (motiveTy L) :=
    lamCheck (Γ := G) (d := 2) (D := choice) (b := choice) (T := .sort L)
      (typeB s.base) (typeB s.base) (by decide) ⟨rfl,rfl⟩ trivial (by decide)
  have start : Core.Check G.1 G.2 (.const 197 [L]) (matchTypeAt L) :=
    baseFull (.check_const _ _ 0 _ _ _ rfl s.matchDecl matchLevel ⟨rfl,rfl⟩)
  have c₀ := appCheck (Γ := G) (A := motiveTy L) (B := _) start mt rfl (by decide) ⟨rfl,rfl⟩
  have c₁ := appCheck (Γ := G) (A := choice) (B := _) c₀ (vB G 1) rfl (by decide) ⟨rfl,rfl⟩
  have c₂ := appCheckC (Γ := G) (A := .pi U (.app constM left)) (A' := .pi U choice) (B := _) c₁
    f₀ (fun _ => sideConv s left (.inl rfl)) rfl (by decide) ⟨rfl,rfl⟩
  exact appCheckC (Γ := G) (A := .pi U (.app constM right)) (A' := .pi U choice) (B := .app constM b)
    c₂ f₁ (fun _ => sideConv s right (.inr rfl)) rfl (by decide) ⟨rfl,rfl⟩

private def beqInferred := Expr.pi choice (.pi choice (.app constM (.bvar 0)))
private theorem beqChecked {G : Context} (s : BeqSlots G) : Core.Check G.1 G.2 beqValue beqInferred := by
  have one := lamCheck (Γ := G) (d := 1) (D := choice) (b := Example.bind 1 0 beqBody) (typeB s.base)
    (by exact beqBodyChecked s) (by decide) ⟨rfl,rfl⟩ (by simp [agrees,choice,constM,b]) (by decide)
  exact lamCheck (Γ := G) (d := 0) (D := choice) (b := Example.bind 0 0 (.lam choice (Example.bind 1 0 beqBody)))
    (typeB s.base) (by exact one) (by decide) ⟨rfl,rfl⟩ (by simp [agrees,choice,constM,b,Example.bind]) (by decide)

theorem beqStep {G : Context} {auth : Point → Prop} (s : BeqSlots G)
    (fresh : Fresh G 198) (matched : auth beqPoint) : PointStep auth G beqPoint (publishPoint G beqPoint) := by
  let t := typeB s.base
  have formed : HasSort G NatWitnessBoolOps.binaryType L :=
    ⟨_,piAt (Γ := G) (d := 0) t
      (piAt (Γ := G) (d := 1) t t (.limax_same _) (by decide) (by decide) rfl rfl)
      (.limax_same _) (by decide) (by decide) rfl rfl,.inl rfl⟩
  refine .admit fresh matched ⟨rfl,rfl,by decide⟩ L formed ?_ (fun _ h => nomatch h)
  intro body h
  obtain rfl : beqValue = body := Option.some.inj h
  refine ⟨⟨rfl,rfl,by decide⟩,_,beqChecked s,.inr ?_⟩
  apply piDefEq (d := 0) (by decide) (by decide) (by decide) (by decide) rfl rfl
  apply piDefEq (d := 1) (by decide) (by decide) (by decide) (by decide) rfl rfl
  exact fromConst s b rfl

theorem beqAuthenticated : Reserved.pointMatches
    (fun i => if i = 196 then some (ConLeche.boolName.str "not")
      else if i = 197 then some matchName else hist i) beqPoint = true := by decide

end VLean.TermAdmission.NatWitnessBoolEq
