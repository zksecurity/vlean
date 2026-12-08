/- The exported List.brecOn.go. Both minors use the equations of List.below;
   the cons minor's product universe is normalized against the motive's. -/
import Proof.TermAdmission.StringWitnessListBelowReduction

set_option autoImplicit false
set_option linter.unusedSimpArgs false
namespace VLean.TermAdmission.StringWitnessListBrecGo
open Core Core.Admission Core.Families Core.Families.Example
open Core.Recursive (baseFull)
open Core.Families.Example.ListStringSlots
open Core.Families.Example.ListStringSlots.CasesOn (m z)
open CoreSoundness.IotaWitness (spine)
open StringWitnessListBelow (w w' carrier carrier' prod baseUnit)
open StringWitnessListBrecOn (below product mkShift mkShiftLevels typeBelow stepFormed stepType f)
open StringWitnessListBelowReduction (h t nil cons residual)
open NatAddWitness.PUnitBlock (piAt)
open NatAddWitnessCases.MatchOne (appCheckC piDefEq)
open NatWitnessBitwise (piDefEq2 lamBind)
open EqualityElimination (lamCheck)

def mot := Expr.lam L (product m A (.bvar 0))
def prodAt (k : Level) (a b : Expr) := apps (.const 7 [v,k]) [a,b]
def mkAt (k : Level) (a b x y : Expr) := apps (.const 8 [v,k]) [a,b,x,y]
def unitVal := Expr.const 5 [w]
def nilBodyVal := mkAt w (.app m nil) baseUnit (apps f [nil,unitVal]) unitVal
def ih := Expr.fvar 6 (product m A t)
def consBodyVal := mkAt w' (.app m cons) (product m A t) (apps f [cons,ih]) ih
def consMinor := close false [ih,t,h] consBodyVal
def consMinorT := close true [ih,t,h] (prodAt w' (.app m cons) (product m A t))
def consMinorExpected : Expr :=
  .pi A (.pi L (.pi (.app mot (.bvar 0)) (.app mot (consAt A (.bvar 2) (.bvar 1)))))
def goCall := apps (.const 218 [w,u]) [A,mot,nilBodyVal,consMinor,z]
def inferredType := close true [f,z,m,A] (.app mot z)
def value := close false [f,z,m,A] goCall
def point : Point := ⟨362,(ConLeche.listName.str "brecOn").str "go",2,StringWitnessListBrecOn.goType,.definition value⟩

structure Slots (G : Context) : Prop where
  rows : StringWitnessListBelowReduction.Slots G
  shapes : NatAddGo.ShapeFacts G
  prodDef : G.1.isDefOrThm 7 = false
  unitTy : G.1.constType 4 1 (.sort (.param 0)) 0
  unitValTy : G.1.constType 5 1 (.const 4 [.param 0]) 0
  prodTy : G.1.constType 7 2 StructuralShape.pprodFormer 0
  mkTy : G.1.constType 8 2 (StructuralShape.pprodCtor 7) 0

private theorem typeX {G : Context} (x : Nat) :
    Core.Check G.1 G.2 (.fvar x L) L := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
private theorem typeT (G : Context) : Core.Check G.1 G.2 T (.sort (.succ l)) :=
  baseFull (.check_sort _ ⟨rfl,rfl⟩)

private theorem typeNil {G : Context} (s : Slots G) : Core.Check G.1 G.2 nil L := by
  have lu : LInstLS v [u] u := .linstls_param _ _ _ (.lget_last [] _ _ rfl)
  have f : LInstS nilDeclType [u] (.pi T (.app F (.bvar 0))) :=
    .linsts_pi _ _ _ _ _ rfl (.linsts_sort _ _ _ rfl (.linstls_succ _ _ _ lu))
      (.linsts_app _ _ _ _ _ rfl (.linsts_const _ _ _ _ rfl (.linstas_snoc [] [] _ _ _ (.linstas_nil _) lu))
        (.linsts_skip _ _ rfl rfl))
  exact appCheck (Γ := G) (A := T) (B := .app F (.bvar 0))
    (baseFull (.check_const _ _ 0 _ _ _ rfl s.rows.basis.nil f ⟨rfl,rfl⟩))
    (CasesOn.typeA G) rfl (by decide) ⟨rfl,rfl⟩
private theorem typeCons {G : Context} (s : Slots G) : Core.Check G.1 G.2 cons L := by
  have lu : LInstLS v [u] u := .linstls_param _ _ _ (.lget_last [] _ _ rfl)
  let ty := Expr.pi T (.pi (.bvar 0) (.pi (.app F (.bvar 1)) (.app F (.bvar 2))))
  have lc : LInstS consDeclType [u] ty := by
    unfold ty consDeclType T F
    repeat' first
    | exact .linsts_skip _ _ rfl rfl
    | exact lu
    | apply LInstS.linsts_pi <;> try rfl
    | apply LInstS.linsts_app <;> try rfl
    | apply LInstS.linsts_const <;> try rfl
    | apply LInstS.linsts_sort <;> try rfl
    | apply LInstLS.linstls_succ
    | refine LInstAS.linstas_snoc [] [] _ _ _ (.linstas_nil _) ?_
  have fst : Core.Check G.1 G.2 C ty :=
    baseFull (.check_const _ _ 0 _ _ _ rfl s.rows.basis.cons lc ⟨rfl,rfl⟩)
  have a := appCheck (Γ := G) (x := A) fst (CasesOn.typeA G) rfl (by decide) ⟨rfl,rfl⟩
  have ht : Core.Check G.1 G.2 h A := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
  have b := appCheck (Γ := G) (x := h) a ht rfl (by decide) ⟨rfl,rfl⟩
  exact appCheck (Γ := G) (x := t) b (typeX 5) rfl (by decide) ⟨rfl,rfl⟩

private theorem lbrProduct (a b : Expr) (ha : a.lbr = 0) (hb : b.lbr = 0) (r : Level) :
    (prodAt r a b).lbr = 0 := by simp [prodAt,apps,Expr.lbr,ha,hb]
private theorem lbrM {x : Expr} (cx : x.lbr = 0) : (Expr.app m x).lbr = 0 := by
  simp [Expr.lbr,m,motType,L,familyAt,F,A,T,cx]
private theorem lbrBelow {x : Expr} (cx : x.lbr = 0) : (below m A x).lbr = 0 := by
  simp [below,apps,Expr.lbr,m,motType,L,familyAt,F,A,T,cx]

theorem typeProd {G : Context} (s : Slots G) {x : Expr} (tx : Core.Check G.1 G.2 x L) (cx : x.lbr = 0) :
    Core.Check G.1 G.2 (product m A x) carrier' := by
  have p := appCheck (Γ := G) (A := .sort v) (B := .pi carrier carrier')
    (baseFull (.check_const _ _ 0 _ _ _ rfl s.prodTy StringWitnessListBelow.prodLevels ⟨rfl,rfl⟩))
    (CasesOn.typeM tx cx) (lbrM cx) (by decide) ⟨by simp [Expr.lbr,m,motType,L,familyAt,F,A,T,cx],rfl⟩
  exact appCheck (Γ := G) (A := carrier) (B := carrier') p (typeBelow s.rows.basis s.rows.declType tx cx)
    (lbrBelow cx) (by decide) ⟨lbrProduct _ _ (lbrM cx) (lbrBelow cx) _,rfl⟩

theorem mkTyped {G : Context} (s : Slots G) {a b x y : Expr} {r : Level}
    (sa : Core.Check G.1 G.2 a (.sort v)) (sb : Core.Check G.1 G.2 b (.sort r))
    (tx : Core.Check G.1 G.2 x a) (ty : Core.Check G.1 G.2 y b)
    (ca : a.lbr = 0) (cb : b.lbr = 0) (cx : x.lbr = 0) (cy : y.lbr = 0) :
    Core.Check G.1 G.2 (mkAt r a b x y) (prodAt r a b) := by
  have f : Core.Check G.1 G.2 (.const 8 [v,r]) (mkShift v r) :=
    baseFull (.check_const _ _ 0 _ _ _ rfl s.mkTy (mkShiftLevels v r) ⟨rfl,rfl⟩)
  have a1 := appCheck (Γ := G) (A := .sort v) (B := .pi (.sort r)
    (.pi (.bvar 1) (.pi (.bvar 1) (prodAt r (.bvar 3) (.bvar 2))))) f sa ca
    (by change 1 ≤ 1; decide) ⟨by simp [Expr.lbr,ca],by simp [plug,prodAt,apps,Expr.lbr,ca]⟩
  have n1 : Core.Check G.1 G.2 (.app (.const 8 [v,r]) a)
      (.pi (.sort r) (.pi a (.pi (.bvar 1) (prodAt r a (.bvar 2))))) := a1
  have a2 := appCheck (Γ := G) (A := .sort r) (B := .pi a (.pi (.bvar 1) (prodAt r a (.bvar 2)))) n1 sb cb
    (by simp [prodAt,apps,Expr.lbr,ca])
    ⟨by simp [Expr.lbr,ca,cb],by simp [plug,prodAt,apps,Expr.lbr,ca,cb,NatAddGo.plugClosed _ ca]⟩
  have n2 : Core.Check G.1 G.2 (apps (.const 8 [v,r]) [a,b]) (.pi a (.pi b (prodAt r a b))) := by
    simpa [plug,prodAt,apps,NatAddGo.plugClosed _ ca] using a2
  have a3 := appCheck (Γ := G) (A := a) (B := .pi b (prodAt r a b)) n2 tx cx
    (by simp [prodAt,apps,Expr.lbr,ca,cb])
    ⟨by simp [apps,Expr.lbr,ca,cb,cx],by simp [plug,prodAt,apps,Expr.lbr,ca,cb,cx,NatAddGo.plugClosed _ ca,NatAddGo.plugClosed _ cb]⟩
  have n3 : Core.Check G.1 G.2 (apps (.const 8 [v,r]) [a,b,x]) (.pi b (prodAt r a b)) := by
    simpa [plug,prodAt,apps,NatAddGo.plugClosed _ ca,NatAddGo.plugClosed _ cb] using a3
  have a4 := appCheck (Γ := G) (A := b) (B := prodAt r a b) n3 ty cy
    (by simp [prodAt,apps,Expr.lbr,ca,cb])
    ⟨by simp [apps,Expr.lbr,ca,cb,cx,cy],by simp [plug,prodAt,apps,Expr.lbr,ca,cb,cy,NatAddGo.plugClosed _ ca,NatAddGo.plugClosed _ cb]⟩
  simpa [mkAt,plug,prodAt,apps,NatAddGo.plugClosed _ ca,NatAddGo.plugClosed _ cb] using a4

private theorem motRed {G : Context} {x : Expr} (cx : x.lbr = 0) :
    Core.Red G.1 G.2 (.app mot x) (product m A x) :=
  Recursive.beta cx (a := L) (b := product m A (.bvar 0)) (by decide)
    ⟨by simp [Expr.lbr,mot,product,prod,below,apps,L,familyAt,F,A,T,m,motType,cx],
      by simp [Recursive.openOne,Expr.lbr,product,prod,below,apps,L,familyAt,F,A,T,m,motType,cx]⟩

theorem motConv {G : Context} (s : Slots G) {x : Expr} (cx : x.lbr = 0) (mode : Bool) :
    Core.DefEq G.1 G.2 (.app mot x) (product m A x) mode :=
  baseFull (.defeq_red _ _ _ mode mode false (motRed cx) (fun h => nomatch h) (fun _ => rfl)
    (fun _ => NatAddGo.shapeProd s.shapes v w _ _)
    ⟨by simp [Expr.lbr,mot,product,prod,below,apps,L,familyAt,F,A,T,m,motType,cx],
      lbrProduct _ _ (lbrM cx) (lbrBelow cx) _,by cases mode <;> simp⟩)
private theorem motRev {G : Context} (s : Slots G) {x : Expr} (cx : x.lbr = 0) :
    Core.DefEq G.1 G.2 (product m A x) (.app mot x) true :=
  baseFull (.defeq_symm _ _ true true (motConv s cx true)
    ⟨lbrProduct _ _ (lbrM cx) (lbrBelow cx) _,
      by simp [Expr.lbr,mot,product,prod,below,apps,L,familyAt,F,A,T,m,motType,cx],.inr rfl⟩)

private theorem nilBelow {G : Context} (s : Slots G) :
    Core.DefEq G.1 G.2 (below m A nil) baseUnit true :=
  baseFull (.defeq_red _ _ _ true true false (StringWitnessListBelowReduction.reduceNil s.rows)
    (fun h => nomatch h) (fun _ => rfl) (fun _ => NatAddGo.shapeUnit s.shapes w) ⟨rfl,rfl,.inr rfl⟩)

private theorem prodBelowCons {G : Context} (s : Slots G) :
    Core.DefEq G.1 G.2 (below m A cons) (product m A t) true := by
  have tail : Core.DefEq G.1 G.2 residual (below m A t) true :=
    baseFull (.defeq_symm _ _ true true (StringWitnessListBelowReduction.residualConv s.rows) ⟨rfl,rfl,.inr rfl⟩)
  have step : Core.DefEq G.1 G.2 StringWitnessListBelowReduction.product (product m A t) true :=
    baseFull (.defeq_app _ _ _ _ true true (fun h => (h rfl).elim) (fun _ => tail)
      (NatAddGo.shapeProd s.shapes v w _ _) (NatAddGo.shapeProd s.shapes v w _ _) ⟨rfl,rfl,.inr rfl⟩)
  exact baseFull (.defeq_red _ _ _ true true true (StringWitnessListBelowReduction.reduceCons s.rows)
    (fun _ => step) (fun h => nomatch h) (fun h => nomatch h) ⟨rfl,rfl,.inr rfl⟩)

private theorem typedF {G : Context} {x y T' : Expr} (cx : x.lbr = 0) (cy : y.lbr = 0)
    (tx : Core.Check G.1 G.2 x L) (ty : Core.Check G.1 G.2 y T')
    (conv : T' ≠ below m A x → Core.DefEq G.1 G.2 T' (below m A x) true) :
    Core.Check G.1 G.2 (apps f [x,y]) (.app m x) := by
  have ff : Core.Check G.1 G.2 f stepType := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
  have a := appCheck (Γ := G) (x := x) (A := L) (B := .pi (below m A (.bvar 0)) (.app m (.bvar 1)))
    ff tx cx (by decide) ⟨by simp [Expr.lbr,f,stepType,below,apps,L,familyAt,F,A,T,m,motType,cx],
      by simp [plug,Expr.lbr,below,apps,L,familyAt,F,A,T,m,motType,cx]⟩
  have r := appCheckC (Γ := G) (A := below m A x) (A' := T') (B := .app m x)
    a ty conv cy (by have hm : (Expr.app m x).lbr = 0 := lbrM cx; rw [hm]; decide)
    ⟨by simp [Expr.lbr,apps,f,stepType,below,L,familyAt,F,A,T,m,motType,cx,cy],
      by simp [plug,Expr.lbr,m,motType,L,familyAt,F,A,T,cx,cy,NatAddGo.plugClosed _ cx]⟩

  simpa [apps,NatAddGo.plugClosed _ (lbrM cx)] using r

private theorem nilChecked {G : Context} (s : Slots G) :
    Core.Check G.1 G.2 nilBodyVal (prodAt w (.app m nil) baseUnit) := by
  have lu : LInstLS (.param 0) [w] w := .linstls_param _ _ _ (.lget_last [] _ _ rfl)
  have a : Core.Check G.1 G.2 baseUnit carrier :=
    baseFull (.check_const _ _ 0 _ _ _ rfl s.unitTy StringWitnessListBelow.unitLevels ⟨rfl,rfl⟩)
  have b : Core.Check G.1 G.2 unitVal baseUnit :=
    baseFull (.check_const _ _ 0 _ _ _ rfl s.unitValTy
      (.linsts_const _ _ _ _ rfl (.linstas_snoc [] [] _ _ _ (.linstas_nil _) lu)) ⟨rfl,rfl⟩)
  have fn := typedF rfl rfl (typeNil s) b (fun _ =>
    baseFull (.defeq_symm _ _ true true (nilBelow s) ⟨rfl,rfl,.inr rfl⟩))
  exact mkTyped s (CasesOn.typeM (typeNil s) rfl) a fn b rfl rfl rfl rfl

private theorem nilConv {G : Context} (s : Slots G) :
    Core.DefEq G.1 G.2 (prodAt w (.app m nil) baseUnit) (.app mot nil) true := by
  have step : Core.DefEq G.1 G.2 (product m A nil) (prodAt w (.app m nil) baseUnit) true :=
    baseFull (.defeq_app _ _ _ _ true true (fun h => (h rfl).elim) (fun _ => nilBelow s)
      (NatAddGo.shapeProd s.shapes v w _ _) (NatAddGo.shapeProd s.shapes v w _ _) ⟨rfl,rfl,.inr rfl⟩)
  exact baseFull (.defeq_symm _ _ true true
    (baseFull (.defeq_red _ _ _ true true true (motRed (x := nil) rfl) (fun _ => step)
      (fun h => nomatch h) (fun h => nomatch h) ⟨rfl,rfl,.inr rfl⟩)) ⟨rfl,rfl,.inr rfl⟩)

private theorem consChecked {G : Context} (s : Slots G) :
    Core.Check G.1 G.2 consMinor consMinorT := by
  have ihT : Core.Check G.1 G.2 ih (product m A t) := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
  have fn := typedF rfl rfl (typeCons s) ihT (fun _ =>
    baseFull (.defeq_symm _ _ true true (prodBelowCons s) ⟨rfl,rfl,.inr rfl⟩))
  have p : Core.Check G.1 G.2 consBodyVal (prodAt w' (.app m cons) (product m A t)) :=
    mkTyped s (CasesOn.typeM (typeCons s) rfl) (typeProd s (typeX 5) rfl) fn ihT rfl rfl rfl rfl
  have a := lamBind (d := 6) (typeProd s (typeX 5) rfl) p (by decide) ⟨rfl,rfl⟩
    (by simp [agrees,prodAt,product,prod,below,apps,cons,consAt,h,t,A,T,L,familyAt,F,C,m,motType,Expr.lbr]) (by decide) rfl
  have b := lamBind (d := 5) (CasesOn.typeL s.rows.basis) a (by decide) ⟨rfl,rfl⟩
    (by simp [agrees,Example.bind,prodAt,product,prod,below,apps,cons,consAt,h,t,A,T,L,familyAt,F,C,m,motType,Expr.lbr])
    (by decide) rfl
  exact lamBind (d := 4) (CasesOn.typeA G) b (by decide) ⟨rfl,rfl⟩
    (by simp [agrees,Example.bind,prodAt,product,prod,below,apps,cons,consAt,h,t,A,T,L,familyAt,F,C,m,motType,Expr.lbr])
    (by decide) rfl

private theorem consConv {G : Context} (s : Slots G) :
    Core.DefEq G.1 G.2 consMinorT consMinorExpected true := by
  apply piDefEq (d := 4) (by decide) (by decide) (by decide) (by decide) rfl rfl
  apply piDefEq (d := 5) (by decide) (by decide) (by decide) (by decide) rfl rfl
  refine piDefEq2 (d := 6) (motRev s (x := t) rfl)
    (by decide) (by decide) (by decide) (by decide) rfl rfl ?_
  have pp : Core.DefEq G.1 G.2 (.const 7 [v,w]) (.const 7 [v,w']) true :=
    baseFull (.defeq_const 7 [v,w] [v,w'] true true (fun h => by rw [s.prodDef] at h; contradiction)
      (.lvleqa_snoc [v] [v] _ _ _
        (.lvleqa_snoc [] [] _ _ v .lvleqa_nil (.inl rfl))
        (.inr ⟨StringWitnessListBelow.normW,StringWitnessListBelow.normW'⟩))
      ⟨rfl,rfl,.inr rfl⟩)
  have pa : Core.DefEq G.1 G.2 (.app prod (.app m cons)) (.app (.const 7 [v,w']) (.app m cons)) true :=
    baseFull (.defeq_app _ _ _ _ true true (fun _ => pp) (fun h => (h rfl).elim)
      (NatAddGo.shapeConst (spine 7 [v,w] [.app m cons]) s.shapes.prodElim s.shapes.prodClass)
      (NatAddGo.shapeConst (spine 7 [v,w'] [.app m cons]) s.shapes.prodElim s.shapes.prodClass) ⟨rfl,rfl,.inr rfl⟩)
  have pe : Core.DefEq G.1 G.2 (product m A cons) (prodAt w' (.app m cons) (product m A t)) true :=
    baseFull (.defeq_app _ _ _ _ true true (fun _ => pa) (fun _ => prodBelowCons s)
      (NatAddGo.shapeProd s.shapes v w _ _) (NatAddGo.shapeProd s.shapes v w' _ _) ⟨rfl,rfl,.inr rfl⟩)
  exact baseFull (.defeq_symm _ _ true true
    (baseFull (.defeq_red _ _ _ true true true (motRed (x := cons) rfl) (fun _ => pe)
      (fun h => nomatch h) (fun h => nomatch h) ⟨rfl,rfl,.inr rfl⟩)) ⟨rfl,rfl,.inr rfl⟩)

local macro "goScope" : tactic => `(tactic|
  simp [agrees,Example.bind,close,f,stepType,goCall,mot,product,prod,below,A,T,L,z,m,motType,
    familyAt,F,apps,carrier',Expr.lbr])
local macro "goIMax" : tactic => `(tactic|
  first
  | exact .limax_same _
  | exact .limax_pos _ _ _ (by decide) (by familyMaxFact)
  | apply LIMaxS.limax_plain <;> (first | rfl | (intro h; simp_all [l,u,v,w,w']) | familyDistinctFact))

private theorem motChecked {G : Context} (s : Slots G) :
    Core.Check G.1 G.2 mot (.pi L carrier') :=
  lamCheck (Γ := G) (d := 2) (D := L) (b := product m A (.bvar 0)) (T := carrier')
    (CasesOn.typeL s.rows.basis) (typeProd s (typeX 2) rfl) (by decide) ⟨rfl,rfl⟩ (by goScope) (by decide)

private theorem checkedCall {G : Context} (s : Slots G) :
    Core.Check G.1 G.2 goCall (.app mot z) := by
  have rc : Core.Check G.1 G.2 (.const 218 [w,u]) (StringWitnessListBelow.recAt w) :=
    baseFull (.check_const _ _ 0 _ _ _ rfl s.rows.basis.recursor
      (StringWitnessListBelow.recLevelsAt _) ⟨rfl,rfl⟩)
  have a := appCheck (Γ := G) (x := A) rc (CasesOn.typeA G) rfl (by decide) ⟨rfl,rfl⟩
  have conv : Core.DefEq G.1 G.2 (.pi L carrier') (.pi L carrier) true :=
    piDefEq (d := 2) (by decide) (by decide) (by decide) (by decide) rfl rfl (StringWitnessListBelow.sortConv G)
  have b := appCheckC (Γ := G) (x := mot) a (motChecked s) (fun _ => conv) rfl (by decide) ⟨rfl,rfl⟩
  have c := appCheckC (Γ := G) (x := nilBodyVal) b (nilChecked s) (fun _ => nilConv s)
    rfl (by decide) ⟨rfl,rfl⟩
  have d := appCheckC (Γ := G) (x := consMinor) c (consChecked s) (fun _ => consConv s)
    rfl (by decide) ⟨rfl,rfl⟩
  exact appCheck (Γ := G) (x := z) d (typeX 2) rfl (by decide) ⟨rfl,rfl⟩

private theorem checked {G : Context} (s : Slots G) : Core.Check G.1 G.2 value inferredType := by
  have a := lamBind (d := 3) (stepFormed s.rows.basis s.rows.declType) (checkedCall s)
    (by decide) ⟨rfl,rfl⟩ (by goScope) (by decide) rfl
  have b := lamBind (d := 2) (CasesOn.typeL s.rows.basis) a
    (by decide) ⟨rfl,rfl⟩ (by goScope) (by decide) rfl
  have c := lamBind (d := 1) (CasesOn.typeMot s.rows.basis) b
    (by decide) ⟨rfl,rfl⟩ (by goScope) (by decide) rfl
  exact lamBind (d := 0) (typeT G) c (by decide) ⟨rfl,rfl⟩ (by goScope) (by decide) rfl

private theorem formed {G : Context} (s : Slots G) : ∃ k, HasSort G StringWitnessListBrecOn.goType k := by
  have a := piAt (Γ := G) (d := 3) (stepFormed s.rows.basis s.rows.declType) (typeProd s (typeX 2) rfl)
    (by goIMax) (by decide) (by decide) rfl rfl
  have b := piAt (Γ := G) (d := 2) (CasesOn.typeL s.rows.basis) a
    (by goIMax) (by decide) (by decide) rfl rfl
  have c := piAt (Γ := G) (d := 1) (CasesOn.typeMot s.rows.basis) b
    (by goIMax) (by decide) (by decide) rfl rfl
  exact ⟨_,_,piAt (Γ := G) (d := 0) (typeT G) c (by goIMax) (by decide) (by decide) rfl rfl,.inl rfl⟩

private theorem converts {G : Context} (s : Slots G) : Converts G inferredType StringWitnessListBrecOn.goType := by
  refine .inr ?_
  apply piDefEq (d := 0) (by decide) (by decide) (by decide) (by decide) rfl rfl
  apply piDefEq (d := 1) (by decide) (by decide) (by decide) (by decide) rfl rfl
  apply piDefEq (d := 2) (by decide) (by decide) (by decide) (by decide) rfl rfl
  exact piDefEq (d := 3) (by decide) (by decide) (by decide) (by decide) rfl rfl (motConv s (x := z) rfl true)

theorem step {G : Context} {auth : Point → Prop} (s : Slots G) (fresh : Fresh G 362)
    (authentic : auth point) : PointStep auth G point (publishPoint G point) := by
  obtain ⟨k,formed⟩ := formed s
  refine .admit fresh authentic ⟨rfl,rfl,by decide⟩ k formed ?_ (fun _ h => nomatch h)
  intro w h
  obtain rfl := Option.some.inj h
  exact ⟨⟨rfl,rfl,by decide⟩,_,checked s,converts s⟩

private def names : Reserved.History := fun
  | 4 => some (.str .anonymous "PUnit")
  | 5 => some (.str (.str .anonymous "PUnit") "unit")
  | 7 => some (.str .anonymous "PProd")
  | 8 => some (.str (.str .anonymous "PProd") "mk")
  | 200 => some ConLeche.listName
  | 209 => some ConLeche.listNilName
  | 210 => some ConLeche.listConsName
  | 218 => some (ConLeche.listName.str "rec")
  | 361 => some (ConLeche.listName.str "below")
  | _ => none

theorem exactRecord : Reserved.pointMatches names point = true := by decide

end VLean.TermAdmission.StringWitnessListBrecGo
