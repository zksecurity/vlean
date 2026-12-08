/- `List.map._f` at slot 398 and `List.map` at slot 400. The helper is
`fun α β f xs b => instDecidableEqList.match_1 α (fun xs => below xs → List β) xs (fun _ b => []) (fun h t b => f h :: b.1) b`
where `b` is the `List.below` package of the motive `fun _ => List β` at the levels `[S b, a]`; `List.map` is
`List.brecOn` of that helper. The projection of the package at a cons is derived from the actual unfolding. -/
import Proof.TermAdmission.StringWitnessListMapBelow
import Proof.TermAdmission.StringWitnessListMatchPlain
import Proof.TermAdmission.StringWitnessListBrecOn

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace VLean.TermAdmission.StringListMap
open Core Core.Admission Core.Families Core.Families.Example CoreSoundness
open Core.Recursive (baseFull)
open VLean.TermAdmission.StringListMatch (a lv Ls Lc nilE consE Slots tA tL tNil tCons)
open VLean.TermAdmission.StringListMatch renaming T → Ts, A → As
open VLean.TermAdmission.StringListMapBelow (bL vL wL B Lb Fm bel)
open VLean.TermAdmission.NatBeqMatch (Un UU UnitSlots checkUn checkUU)
open NatAddWitness.PProdBlock (piAt)
open NatAddWitnessCases.MatchOne (piDefEq appCheckC)
open NatWitnessBitwise (lamBind)

def nilB : Expr := .app (.const 209 [bL]) B
def consB (h t : Expr) : Expr := apps (.const 210 [bL]) [B,h,t]

/-- The motive of the matcher: `fun xs => below xs → List β`. -/
def Mf : Expr := .lam (Ls As) (.pi (bel (.bvar 0)) (Lb B))

def fvf : Expr := .fvar 2 (.pi As B)
def xf : Expr := .fvar 3 (Ls As)
def bf : Expr := .fvar 4 (bel xf)

def alt1F : Expr := .lam Un (.lam (bel (nilE As)) nilB)
def alt2F : Expr :=
  .lam As (.lam (Ls As) (.lam (bel (consE As (.bvar 1) (.bvar 0)))
    (consB (.app fvf (.bvar 2)) (.proj 7 0 (.bvar 0)))))

def mconst : Expr := .const 401 [a,wL]
def mapBody : Expr := apps mconst [As,Mf,xf,alt1F,alt2F,bf]

def mapFType : Expr := close true [bf,xf,fvf,B,As] (Lb B)
def mapFValue : Expr := close false [bf,xf,fvf,B,As] mapBody
def mapFName : ConLeche.Name := ((ConLeche.Name.str .anonymous "List").str "map").str "_f"
def mapFPoint : Point := ⟨398,mapFName,2,mapFType,.definition mapFValue⟩

def reference : Reserved.History := fun
  | 7 => some (.str .anonymous "PProd")
  | 22 => some (.str .anonymous "Unit")
  | 23 => some ((ConLeche.Name.str .anonymous "Unit").str "unit")
  | 200 => some ConLeche.listName
  | 209 => some ConLeche.listNilName
  | 210 => some ConLeche.listConsName
  | 361 => some (ConLeche.listName.str "below")
  | 401 => some ((ConLeche.Name.str .anonymous "instDecidableEqList").str "match_1")
  | _ => none

theorem mapFMatched : Reserved.pointMatches reference mapFPoint = true := by decide

/-! ## `List.map` -/

def xa : Expr := .fvar 3 (Ls As)
def fcall : Expr := apps (.const 398 [a,bL]) [As,B,fvf]
def mapBodyTop : Expr := apps (.const 364 [vL,a]) [As,Fm,xa,fcall]
def mapType : Expr := close true [xa,fvf,B,As] (Lb B)
def mapValue : Expr := close false [xa,fvf,B,As] mapBodyTop
def mapName : ConLeche.Name := (ConLeche.Name.str .anonymous "List").str "map"
def mapPoint : Point := ⟨400,mapName,2,mapType,.definition mapValue⟩

def referenceTop : Reserved.History := fun
  | 200 => some ConLeche.listName
  | 361 => some (ConLeche.listName.str "below")
  | 364 => some (ConLeche.listName.str "brecOn")
  | 398 => some mapFName
  | _ => none

theorem mapMatched : Reserved.pointMatches referenceTop mapPoint = true := by decide

/-! ## The typing -/

local macro "mLevels" : tactic => `(tactic|
  repeat' first
  | exact .linsts_skip _ _ rfl rfl
  | exact .lget_last [] _ _ rfl
  | exact .lget_last [_] _ _ rfl
  | exact .lget_prev [_] _ _ _ (by decide) (.lget_last [] _ _ rfl)
  | apply LInstS.linsts_pi <;> try rfl
  | apply LInstS.linsts_lam <;> try rfl
  | apply LInstS.linsts_app <;> try rfl
  | apply LInstS.linsts_const <;> try rfl
  | apply LInstS.linsts_sort <;> try rfl
  | refine LInstAS.linstas_snoc [_] [_] _ _ _ ?_ ?_
  | refine LInstAS.linstas_snoc [_,_] [_,_] _ _ _ ?_ ?_
  | refine LInstAS.linstas_snoc [] [] _ _ _ (.linstas_nil _) ?_
  | apply LInstLS.linstls_succ
  | exact .linstls_skip _ _ rfl
  | apply LInstLS.linstls_param)

def matchTypeAt : Expr :=
  .pi Ts (.pi (.pi (Ls (.bvar 0)) (.sort wL)) (.pi (Ls (.bvar 1))
    (.pi (.pi Un (.app (.bvar 2) (nilE (.bvar 3))))
      (.pi (.pi (.bvar 3) (.pi (Ls (.bvar 4)) (.app (.bvar 4) (consE (.bvar 5) (.bvar 1) (.bvar 0)))))
        (.app (.bvar 3) (.bvar 2))))))

theorem matchLevels : LInstS StringListPlain.matchType [a,wL] matchTypeAt := by
  unfold StringListPlain.matchType matchTypeAt
  mLevels

def belowTyAt : Expr :=
  .pi Ts (.pi (.pi (Ls (.bvar 0)) (.sort vL)) (.pi (Ls (.bvar 1)) (.sort wL)))

theorem belowLevels : LInstS StringWitnessListBelow.declaredType [vL,a] belowTyAt := by
  have idW : LInstLS StringWitnessListBelow.w [vL,a] wL :=
    .linstls_max _ _ _ _ _ _ (by decide) (.linstls_succ _ _ _ (.linstls_param _ _ _ (.lget_last [_] _ _ rfl)))
      (.linstls_param _ _ _ (.lget_prev [_] _ _ 0 (by decide) (.lget_last [] _ _ rfl)))
      (by unfold wL vL bL a; familyMaxFact)
  unfold StringWitnessListBelow.declaredType StringWitnessListBelow.carrier belowTyAt
  repeat' first
  | exact idW
  | exact .linsts_skip _ _ rfl rfl
  | exact .lget_last [] _ _ rfl
  | exact .lget_last [_] _ _ rfl
  | exact .lget_prev [_] _ _ _ (by decide) (.lget_last [] _ _ rfl)
  | apply LInstS.linsts_pi <;> try rfl
  | apply LInstS.linsts_app <;> try rfl
  | apply LInstS.linsts_const <;> try rfl
  | apply LInstS.linsts_sort <;> try rfl
  | refine LInstAS.linstas_snoc [_] [_] _ _ _ ?_ ?_
  | refine LInstAS.linstas_snoc [] [] _ _ _ (.linstas_nil _) ?_
  | apply LInstLS.linstls_succ
  | apply LInstLS.linstls_param

variable {G : Context}

/-- What `List.map._f` reads. -/
structure FunSlots (G : Context) : Prop where
  plain : StringListPlain.PlainSlots G
  matchC : G.1.constType 401 2 StringListPlain.matchType 0
  red : StringWitnessListBelowReduction.Slots G
  prod : StringListBelowAt.ProdSlots G
  listClass : G.1.natOpClass 200 = 0
  listElim : G.1.eliminator 200 = false

theorem FunSlots.base {s : Context} (p : FunSlots s) : Slots s := p.plain.base

theorem tB : Core.Check G.1 G.2 B (.sort vL) := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)

theorem tLb (s : Slots G) : Core.Check G.1 G.2 (Lb B) (.sort vL) :=
  appCheck (Γ := G) (A := .sort vL) (B := .sort vL)
    (baseFull (.check_const _ _ 0 _ _ _ rfl s.former (by mLevels) ⟨rfl,rfl⟩)) tB (by decide) (by decide)
    ⟨by decide,rfl⟩

theorem tNilB (s : Slots G) : Core.Check G.1 G.2 nilB (Lb B) :=
  appCheck (Γ := G) (A := .sort vL) (B := .app (.const 200 [bL]) (.bvar 0))
    (baseFull (.check_const _ _ 0 _ _ _ rfl s.nil (by mLevels) ⟨rfl,rfl⟩)) tB (by decide) (by decide)
    ⟨by decide,by decide⟩

def consTyB : Expr := .pi (.sort vL) (.pi (.bvar 0) (.pi (.app (.const 200 [bL]) (.bvar 1)) (.app (.const 200 [bL]) (.bvar 2))))

theorem tFm (s : Slots G) : Core.Check G.1 G.2 Fm (.pi (Ls As) (.sort vL)) :=
  lamBind (d := 5) (tL s) (tLb s) (by decide) ⟨by decide,by decide⟩ trivial (by decide) rfl

theorem tBel (s : FunSlots G) {x : Expr} (cx : Core.Check G.1 G.2 x (Ls As)) (lx : x.lbr = 0) :
    Core.Check G.1 G.2 (bel x) (.sort wL) := by
  have c0 : Core.Check G.1 G.2 (.const 361 [vL,a]) belowTyAt :=
    baseFull (.check_const 361 2 0 [vL,a] _ _ rfl s.red.declType belowLevels ⟨rfl,rfl⟩)
  have c1 := appCheck (Γ := G) (A := Ts) c0 tA rfl (by decide) ⟨by decide,by decide⟩
  have c2 := appCheck (Γ := G) (A := .pi (Ls As) (.sort vL)) c1 (tFm s.base) rfl (by decide) ⟨by decide,by decide⟩
  exact appCheck (Γ := G) (A := Ls As) c2 cx lx (by decide)
    ⟨by simp [Expr.lbr,apps,Example.plug,Ls,Lc,As,Ts,lv,a,Fm,Lb,B,bL,vL,lx],by simp [Example.plug,Expr.lbr,lv,a]⟩

theorem tMf (s : FunSlots G) : Core.Check G.1 G.2 Mf (.pi (Ls As) (.sort wL)) := by
  have x5 : Core.Check G.1 G.2 (.fvar 5 (Ls As)) (Ls As) := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
  have body : Core.Check G.1 G.2 (.pi (bel (.fvar 5 (Ls As))) (Lb B)) (.sort wL) :=
    piCheck (Γ := G) (A := bel (.fvar 5 (Ls As))) (B := Lb B) (tBel s x5 (by decide)) (tLb s.base) (w := wL)
      (.limax_pos _ _ _ (by decide) (.lmax_absorb_l _ _ _ (.inr rfl))) rfl
  exact lamBind (d := 5) (tL s.base) body (by decide) ⟨by decide,by decide⟩ (by simp [agrees,Example.bind,Example.plug,close,As,Ts,lv,a,Ls,Lc,B,Lb,bL,vL,wL,bel,Fm,Mf,xf,bf,fvf,alt1F,alt2F,mapBody,mconst,nilE,consE,nilB,consB,Un,UU,apps,Expr.lbr]) (by decide) rfl

theorem redMf {x : Expr} (lx : x.lbr = 0) :
    Core.Red G.1 G.2 (.app Mf x) (.pi (bel x) (Lb B)) := by
  have h := Recursive.beta (s := G.1) (ds := G.2) lx (a := Ls As) (b := .pi (bel (.bvar 0)) (Lb B))
    (by simp [Expr.lbr,bel,apps,Ls,Lc,As,Ts,lv,a,Lb,B,bL,vL,Fm])
    ⟨by simp [Expr.lbr,Mf,bel,apps,Ls,Lc,As,Ts,lv,a,Lb,B,bL,vL,Fm,lx],by simp [Recursive.openOne,Expr.lbr,bel,apps,Ls,Lc,As,Ts,lv,a,Lb,B,bL,vL,Fm,lx]⟩
  simpa [Recursive.openOne,bel,apps,Ls,Lc,As,Ts,lv,a,Lb,B,bL,vL,Fm,Mf] using h

theorem defMfSymm {x : Expr} (lx : x.lbr = 0) :
    Core.DefEq G.1 G.2 (.pi (bel x) (Lb B)) (.app Mf x) true :=
  baseFull (.defeq_symm _ _ true true
    (baseFull (.defeq_red _ _ _ true true false (redMf lx) (fun h => nomatch h) (fun _ => rfl)
      (fun _ => .shape_other _ _ [] (.spine_head _ (fun _ _ h => nomatch h)) trivial)
      ⟨by simp [Expr.lbr,Mf,bel,apps,Ls,Lc,As,Ts,lv,a,Lb,B,bL,vL,Fm,lx],by simp [Expr.lbr,bel,apps,Lb,B,bL,vL,Fm,Ls,Lc,As,Ts,lv,a,lx],.inr rfl⟩))
    ⟨by simp [Expr.lbr,bel,apps,Lb,B,bL,vL,Fm,Ls,Lc,As,Ts,lv,a,lx],by simp [Expr.lbr,Mf,bel,apps,Ls,Lc,As,Ts,lv,a,Lb,B,bL,vL,Fm,lx],.inr rfl⟩)

theorem redFm {x : Expr} (lx : x.lbr = 0) : Core.Red G.1 G.2 (.app Fm x) (Lb B) := by
  have h := Recursive.beta (s := G.1) (ds := G.2) lx (a := Ls As) (b := Lb B)
    (by simp [Expr.lbr,Lb,B,bL,vL])
    ⟨by simp [Expr.lbr,Fm,Ls,Lc,As,Ts,lv,a,Lb,B,bL,vL,lx],by simp [Recursive.openOne,Expr.lbr,Lb,B,bL,vL]⟩
  simpa [Recursive.openOne,Fm,Ls,Lc,As,Ts,lv,a,Lb,B,bL,vL] using h

theorem defFm (c : G.1.natOpClass 200 = 0) (e : G.1.eliminator 200 = false) {x : Expr} (lx : x.lbr = 0) : Core.DefEq G.1 G.2 (.app Fm x) (Lb B) true :=
  baseFull (.defeq_red _ _ _ true true false (redFm lx) (fun h => nomatch h) (fun _ => rfl)
    (fun _ => .shape_const _ 200 [bL] [B] (IotaWitness.spine 200 [bL] [B]) e
      (fun h => (h c).elim) (fun h => by rw [c] at h; cases h))
    ⟨by simp [Expr.lbr,Fm,Ls,Lc,As,Ts,lv,a,Lb,B,bL,vL,lx],by simp [Expr.lbr,Lb,B,bL,vL],.inr rfl⟩)

theorem defFmSymm (c : G.1.natOpClass 200 = 0) (e : G.1.eliminator 200 = false) {x : Expr} (lx : x.lbr = 0) : Core.DefEq G.1 G.2 (Lb B) (.app Fm x) true :=
  baseFull (.defeq_symm _ _ true true (defFm c e lx)
    ⟨by simp [Expr.lbr,Lb,B,bL,vL],by simp [Expr.lbr,Fm,Ls,Lc,As,Ts,lv,a,Lb,B,bL,vL,lx],.inr rfl⟩)

theorem alt1C (s : FunSlots G) :
    Core.Check G.1 G.2 alt1F (.pi Un (.pi (bel (nilE As)) (Lb B))) := by
  have inner := lamBind (d := 6) (tBel s (tNil s.base) (by decide)) (tNilB s.base) (by decide) ⟨by decide,by decide⟩
    (by simp [agrees,Lb,nilB,B,bL,vL,Ls,Lc,As,Ts,lv,a]) (by decide) rfl
  exact lamBind (d := 5) (checkUn s.plain.unit) inner (by decide) ⟨by decide,by decide⟩ (by simp [agrees,Example.bind,Example.plug,close,As,Ts,lv,a,Ls,Lc,B,Lb,bL,vL,wL,bel,Fm,Mf,xf,bf,fvf,alt1F,alt2F,mapBody,mconst,nilE,consE,nilB,consB,Un,UU,apps,Expr.lbr]) (by decide) rfl

theorem appCheckR {f x A A' B T : Expr} (fn : Core.Check G.1 G.2 f T) (hr : Core.Red G.1 G.2 T (.pi A B))
    (arg : Core.Check G.1 G.2 x A') (conv : A' ≠ A → Core.DefEq G.1 G.2 A' A true) (bx : x.lbr = 0) (bb : B.lbr ≤ 1)
    (cl : closedPair (.app f x) (plug [x] 0 B)) : Core.Check G.1 G.2 (.app f x) (plug [x] 0 B) :=
  baseFull (.check_app _ _ _ _ _ _ _ fn (.inr hr) arg conv (plugCorrect _ (by simp [arrayLbr,bx]) _ _ bb) cl)

theorem alt2C (s : FunSlots G) :
    Core.Check G.1 G.2 alt2F
      (.pi As (.pi (Ls As) (.pi (bel (consE As (.bvar 1) (.bvar 0))) (Lb B)))) := by
  have a5 : Core.Check G.1 G.2 (.fvar 5 As) As := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
  have s6 : Core.Check G.1 G.2 (.fvar 6 (Ls As)) (Ls As) := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
  have fc : Core.Check G.1 G.2 fvf (.pi As B) := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
  have fh := appCheck (Γ := G) (A := As) (B := B) fc a5 rfl (by decide) ⟨by decide,by decide⟩
  have pj := StringListMapBelow.projChecked s.red s.prod
  have c0 : Core.Check G.1 G.2 (.const 210 [bL]) consTyB :=
    baseFull (.check_const _ _ 0 _ _ _ rfl s.base.cons (by unfold consTyB; mLevels) ⟨rfl,rfl⟩)
  have f := appCheck (Γ := G) (A := .sort vL) c0 tB (by decide) (by decide) ⟨by decide,by decide⟩
  have g := appCheck (Γ := G) (A := B) f fh (by decide) (by decide)
    ⟨by simp [Expr.lbr,B,bL,vL,fvf],by simp [Example.plug,Expr.lbr,B,bL,vL,fvf]⟩
  have body := appCheckC (Γ := G) (A := Lb B) (A' := .app Fm StringListMapBelow.tl) g pj
    (fun _ => defFm s.listClass s.listElim (x := StringListMapBelow.tl) rfl) (by decide) (by simp [Example.plug,Expr.lbr,Lb,B,bL,vL])
    ⟨by simp [Expr.lbr,B,bL,vL,fvf,Lb],by simp [Example.plug,Expr.lbr,Lb,B,bL,vL,fvf]⟩
  have l7 := lamBind (d := 7) (tBel s (tCons s.base a5 s6 rfl rfl) (by decide)) body (by decide)
    ⟨by decide,by decide⟩ (by simp [agrees,Example.bind,Example.plug,close,As,Ts,lv,a,Ls,Lc,B,Lb,bL,vL,wL,bel,Fm,Mf,xf,bf,fvf,alt1F,alt2F,mapBody,mconst,nilE,consE,nilB,consB,Un,UU,apps,Expr.lbr]) (by decide) rfl
  have l6 := lamBind (d := 6) (tL s.base) l7 (by decide) ⟨by decide,by decide⟩ (by simp [agrees,Example.bind,Example.plug,close,As,Ts,lv,a,Ls,Lc,B,Lb,bL,vL,wL,bel,Fm,Mf,xf,bf,fvf,alt1F,alt2F,mapBody,mconst,nilE,consE,nilB,consB,Un,UU,apps,Expr.lbr]) (by decide) rfl
  exact lamBind (d := 5) tA l6 (by decide) ⟨by decide,by decide⟩ (by simp [agrees,Example.bind,Example.plug,close,As,Ts,lv,a,Ls,Lc,B,Lb,bL,vL,wL,bel,Fm,Mf,xf,bf,fvf,alt1F,alt2F,mapBody,mconst,nilE,consE,nilB,consB,Un,UU,apps,Expr.lbr]) (by decide) rfl

theorem conv1 :
    Core.DefEq G.1 G.2 (.pi Un (.pi (bel (nilE As)) (Lb B))) (.pi Un (.app Mf (nilE As))) true :=
  piDefEq (d := 5) (by decide) (by decide) (by decide) (by decide) rfl rfl
    (defMfSymm (x := nilE As) (by decide))

theorem conv2 :
    Core.DefEq G.1 G.2 (.pi As (.pi (Ls As) (.pi (bel (consE As (.bvar 1) (.bvar 0))) (Lb B))))
      (.pi As (.pi (Ls As) (.app Mf (consE As (.bvar 1) (.bvar 0))))) true :=
  piDefEq (d := 5) (by decide) (by decide) (by decide) (by decide) rfl rfl
    (piDefEq (d := 6) (by decide) (by decide) (by decide) (by decide) rfl rfl
      (defMfSymm (x := consE As (.fvar 5 As) (.fvar 6 (Ls As))) (by decide)))

theorem mapBodyC (s : FunSlots G) : Core.Check G.1 G.2 mapBody (Lb B) := by
  have mc : Core.Check G.1 G.2 mconst matchTypeAt :=
    baseFull (.check_const 401 2 0 [a,wL] _ _ rfl s.matchC matchLevels ⟨rfl,rfl⟩)
  have x3 : Core.Check G.1 G.2 xf (Ls As) := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
  have b4 : Core.Check G.1 G.2 bf (bel xf) := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
  have c1 := appCheck (Γ := G) (A := Ts) mc tA rfl (by decide) ⟨by decide,by decide⟩
  have c2 := appCheck (Γ := G) (A := .pi (Ls As) (.sort wL)) c1 (tMf s) rfl (by decide) ⟨by decide,by decide⟩
  have c3 := appCheck (Γ := G) (A := Ls As) c2 x3 rfl (by decide) ⟨by decide,by decide⟩
  have c4 := appCheckC (Γ := G) (A := .pi Un (.app Mf (nilE As)))
    (A' := .pi Un (.pi (bel (nilE As)) (Lb B))) c3 (alt1C s) (fun _ => conv1) rfl (by decide)
    ⟨by decide,by decide⟩
  have c5 := appCheckC (Γ := G)
    (A := .pi As (.pi (Ls As) (.app Mf (consE As (.bvar 1) (.bvar 0)))))
    (A' := .pi As (.pi (Ls As) (.pi (bel (consE As (.bvar 1) (.bvar 0))) (Lb B))))
    c4 (alt2C s) (fun _ => conv2) rfl (by decide) ⟨by decide,by decide⟩
  exact appCheckR (A := bel xf) (B := Lb B) c5 (redMf (x := xf) rfl) b4
    (fun h => (h rfl).elim) rfl (by decide) ⟨by decide,by decide⟩

theorem tFT (s : Slots G) : Core.Check G.1 G.2 (.pi As B) (.sort (.max lv vL)) :=
  piCheck (Γ := G) (A := As) (B := B) tA tB (w := .max lv vL)
    (.limax_pos _ _ _ (by decide) (by unfold lv vL bL a; familyMaxFact)) rfl

theorem mapFChecked (s : FunSlots G) : Core.Check G.1 G.2 mapFValue mapFType := by
  have x3 : Core.Check G.1 G.2 xf (Ls As) := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
  have v4 := lamBind (G := G) (d := 4) (tBel s x3 rfl) (mapBodyC s) (by decide) ⟨by decide,by decide⟩
    (by simp [agrees,Example.bind,Example.plug,close,As,Ts,lv,a,Ls,Lc,B,Lb,bL,vL,wL,bel,Fm,Mf,xf,bf,fvf,alt1F,alt2F,mapBody,mconst,nilE,consE,nilB,consB,Un,UU,apps,Expr.lbr]) (by decide) rfl
  have v3 := lamBind (G := G) (d := 3) (tL s.base) v4 (by decide) ⟨by decide,by decide⟩ (by simp [agrees,Example.bind,Example.plug,close,As,Ts,lv,a,Ls,Lc,B,Lb,bL,vL,wL,bel,Fm,Mf,xf,bf,fvf,alt1F,alt2F,mapBody,mconst,nilE,consE,nilB,consB,Un,UU,apps,Expr.lbr]) (by decide) rfl
  have v2 := lamBind (G := G) (d := 2) (tFT s.base) v3 (by decide) ⟨by decide,by decide⟩ (by simp [agrees,Example.bind,Example.plug,close,As,Ts,lv,a,Ls,Lc,B,Lb,bL,vL,wL,bel,Fm,Mf,xf,bf,fvf,alt1F,alt2F,mapBody,mconst,nilE,consE,nilB,consB,Un,UU,apps,Expr.lbr]) (by decide) rfl
  have v1 := lamBind (G := G) (d := 1) (baseFull (.check_sort _ ⟨rfl,rfl⟩)) v2 (by decide) ⟨by decide,by decide⟩ (by simp [agrees,Example.bind,Example.plug,close,As,Ts,lv,a,Ls,Lc,B,Lb,bL,vL,wL,bel,Fm,Mf,xf,bf,fvf,alt1F,alt2F,mapBody,mconst,nilE,consE,nilB,consB,Un,UU,apps,Expr.lbr]) (by decide) rfl
  exact lamBind (G := G) (d := 0) (baseFull (.check_sort _ ⟨rfl,rfl⟩)) v1 (by decide) ⟨by decide,by decide⟩
    (by simp [agrees,Example.bind,Example.plug,close,As,Ts,lv,a,Ls,Lc,B,Lb,bL,vL,wL,bel,Fm,Mf,xf,bf,fvf,alt1F,alt2F,mapBody,mconst,nilE,consE,nilB,consB,Un,UU,apps,Expr.lbr]) (by decide) rfl

theorem mapFFormed (s : FunSlots G) : ∃ k, HasSort G mapFType k := by
  have x3 : Core.Check G.1 G.2 xf (Ls As) := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
  have p4 := piAt (Γ := G) (d := 4) (A := bel xf) (tBel s x3 rfl) (tLb s.base) (by familyImaxFact) (by decide) (by decide) rfl rfl
  have p3 := piAt (Γ := G) (d := 3) (A := Ls As) (tL s.base) p4 (by familyImaxFact) (by decide) (by decide) rfl rfl
  have p2 := piAt (Γ := G) (d := 2) (A := .pi As B) (tFT s.base) p3 (by familyImaxFact) (by decide) (by decide) rfl rfl
  have p1 := piAt (Γ := G) (d := 1) (A := .sort vL) (baseFull (.check_sort _ ⟨rfl,rfl⟩)) p2 (by familyImaxFact) (by decide) (by decide) rfl rfl
  exact ⟨_,_,piAt (Γ := G) (d := 0) (A := Ts) (baseFull (.check_sort _ ⟨rfl,rfl⟩)) p1 (by familyImaxFact) (by decide) (by decide) rfl rfl,.inl rfl⟩

theorem mapFClosedType : Closed 2 mapFType := ⟨rfl,rfl,by decide⟩
theorem mapFClosedValue : Closed 2 mapFValue := ⟨rfl,rfl,by decide⟩

/-- `List.map._f` at slot 398. -/
theorem mapFStep {reserved : Point → Prop} (s : FunSlots G) (fresh : Fresh G 398)
    (authentic : reserved mapFPoint) : PointStep reserved G mapFPoint (publishPoint G mapFPoint) := by
  obtain ⟨k,hk⟩ := mapFFormed s
  refine .admit fresh authentic mapFClosedType k hk ?_ ?_
  · intro v h
    obtain rfl := Option.some.inj h
    exact ⟨mapFClosedValue,_,mapFChecked s,.inl rfl⟩
  · intro proof bad; cases bad

theorem mapFAfter (G : Context) : (publishPoint G mapFPoint).1.constType 398 2 mapFType 0 := .inr ⟨rfl,rfl,rfl⟩

/-! ## `List.map` -/

def motTyB : Expr := .pi (Ls As) (.sort vL)
def mB : Expr := .fvar 1 motTyB
def zB : Expr := .fvar 2 (Ls As)
def fB : Expr := .fvar 3 (.pi (Ls As) (.pi (apps (.const 361 [vL,a]) [As,mB,.bvar 0]) (.app mB (.bvar 1))))
def brecTypeAt : Expr := close true [fB,zB,mB,As] (.app mB zB)

theorem brecLevels : LInstS StringWitnessListBrecOn.brecType [vL,a] brecTypeAt := by
  unfold StringWitnessListBrecOn.brecType StringWitnessListBrecOn.target brecTypeAt
  mLevels

structure TopSlots (G : Context) : Prop where
  base : Slots G
  funC : G.1.constType 398 2 mapFType 0
  brecC : G.1.constType 364 2 StringWitnessListBrecOn.brecType 0
  listClass : G.1.natOpClass 200 = 0
  listElim : G.1.eliminator 200 = false

theorem funLevels : LInstS mapFType [a,bL] mapFType := by
  unfold mapFType
  mLevels

theorem topConv (c : G.1.natOpClass 200 = 0) (e : G.1.eliminator 200 = false) :
    Core.DefEq G.1 G.2
      (.pi (Ls As) (.pi (bel (.bvar 0)) (Lb B)))
      (.pi (Ls As) (.pi (bel (.bvar 0)) (.app Fm (.bvar 1)))) true :=
  piDefEq (d := 4) (by decide) (by decide) (by decide) (by decide) rfl rfl
    (piDefEq (d := 5) (by decide) (by decide) (by decide) (by decide) rfl rfl
      (defFmSymm c e (x := .fvar 4 (Ls As)) (by decide)))

theorem topBodyC (s : TopSlots G) : Core.Check G.1 G.2 mapBodyTop (.app Fm xa) := by
  have bc : Core.Check G.1 G.2 (.const 364 [vL,a]) brecTypeAt :=
    baseFull (.check_const 364 2 0 [vL,a] _ _ rfl s.brecC brecLevels ⟨rfl,rfl⟩)
  have xaC : Core.Check G.1 G.2 xa (Ls As) := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
  have fc0 : Core.Check G.1 G.2 (.const 398 [a,bL]) mapFType :=
    baseFull (.check_const 398 2 0 [a,bL] _ _ rfl s.funC funLevels ⟨rfl,rfl⟩)
  have fa := appCheck (Γ := G) (A := Ts) fc0 tA rfl (by decide) ⟨by decide,by decide⟩
  have fb := appCheck (Γ := G) (A := .sort vL) fa tB rfl (by decide) ⟨by decide,by decide⟩
  have ff : Core.Check G.1 G.2 fvf (.pi As B) := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
  have fcC := appCheck (Γ := G) (A := .pi As B) fb ff rfl (by decide) ⟨by decide,by decide⟩
  have c1 := appCheck (Γ := G) (A := Ts) bc tA rfl (by decide) ⟨by decide,by decide⟩
  have c2 := appCheck (Γ := G) (A := .pi (Ls As) (.sort vL)) c1 (tFm s.base) rfl (by decide) ⟨by decide,by decide⟩
  have c3 := appCheck (Γ := G) (A := Ls As) c2 xaC rfl (by decide) ⟨by decide,by decide⟩
  exact appCheckC (Γ := G)
    (A := .pi (Ls As) (.pi (bel (.bvar 0)) (.app Fm (.bvar 1))))
    (A' := .pi (Ls As) (.pi (bel (.bvar 0)) (Lb B))) c3 fcC (fun _ => topConv s.listClass s.listElim) rfl (by decide)
    ⟨by decide,by decide⟩

theorem mapChecked (s : TopSlots G) :
    ∃ inferred, Core.Check G.1 G.2 mapValue inferred ∧ Converts G inferred mapType := by
  have v3 := lamBind (G := G) (d := 3) (tL s.base) (topBodyC s) (by decide) ⟨by decide,by decide⟩
    (by simp [agrees,Example.bind,Example.plug,close,As,Ts,lv,a,Ls,Lc,B,Lb,bL,vL,wL,bel,Fm,xa,fcall,mapBodyTop,nilE,consE,nilB,consB,Un,UU,apps,Expr.lbr]) (by decide) rfl
  have v2 := lamBind (G := G) (d := 2) (tFT s.base) v3 (by decide) ⟨by decide,by decide⟩ (by simp [agrees,Example.bind,Example.plug,close,As,Ts,lv,a,Ls,Lc,B,Lb,bL,vL,wL,bel,Fm,xa,fcall,mapBodyTop,nilE,consE,nilB,consB,Un,UU,apps,Expr.lbr]) (by decide) rfl
  have v1 := lamBind (G := G) (d := 1) (baseFull (.check_sort _ ⟨rfl,rfl⟩)) v2 (by decide) ⟨by decide,by decide⟩ (by simp [agrees,Example.bind,Example.plug,close,As,Ts,lv,a,Ls,Lc,B,Lb,bL,vL,wL,bel,Fm,xa,fcall,mapBodyTop,nilE,consE,nilB,consB,Un,UU,apps,Expr.lbr]) (by decide) rfl
  have v0 := lamBind (G := G) (d := 0) (baseFull (.check_sort _ ⟨rfl,rfl⟩)) v1 (by decide) ⟨by decide,by decide⟩
    (by simp [agrees,Example.bind,Example.plug,close,As,Ts,lv,a,Ls,Lc,B,Lb,bL,vL,wL,bel,Fm,xa,fcall,mapBodyTop,nilE,consE,nilB,consB,Un,UU,apps,Expr.lbr]) (by decide) rfl
  exact ⟨_,v0,.inr (piDefEq (d := 0) (mode := false) (by decide) (by decide) (by decide) (by decide) rfl rfl
    (piDefEq (d := 1) (by decide) (by decide) (by decide) (by decide) rfl rfl
      (piDefEq (d := 2) (by decide) (by decide) (by decide) (by decide) rfl rfl
        (piDefEq (d := 3) (by decide) (by decide) (by decide) (by decide) rfl rfl
          (defFm s.listClass s.listElim (x := .fvar 3 (Ls As)) rfl)))))⟩

theorem mapFormed (s : TopSlots G) : ∃ k, HasSort G mapType k := by
  have p3 := piAt (Γ := G) (d := 3) (A := Ls As) (tL s.base) (tLb s.base) (by familyImaxFact) (by decide) (by decide) rfl rfl
  have p2 := piAt (Γ := G) (d := 2) (A := .pi As B) (tFT s.base) p3 (by familyImaxFact) (by decide) (by decide) rfl rfl
  have p1 := piAt (Γ := G) (d := 1) (A := .sort vL) (baseFull (.check_sort _ ⟨rfl,rfl⟩)) p2 (by familyImaxFact) (by decide) (by decide) rfl rfl
  exact ⟨_,_,piAt (Γ := G) (d := 0) (A := Ts) (baseFull (.check_sort _ ⟨rfl,rfl⟩)) p1 (by familyImaxFact) (by decide) (by decide) rfl rfl,.inl rfl⟩

theorem mapClosedType : Closed 2 mapType := ⟨rfl,rfl,by decide⟩
theorem mapClosedValue : Closed 2 mapValue := ⟨rfl,rfl,by decide⟩

/-- `List.map` at slot 400. -/
theorem mapStep {reserved : Point → Prop} (s : TopSlots G) (fresh : Fresh G 400)
    (authentic : reserved mapPoint) : PointStep reserved G mapPoint (publishPoint G mapPoint) := by
  obtain ⟨k,hk⟩ := mapFormed s
  obtain ⟨inferred,check,conv⟩ := mapChecked s
  refine .admit fresh authentic mapClosedType k hk ?_ ?_
  · intro v h
    obtain rfl := Option.some.inj h
    exact ⟨mapClosedValue,inferred,check,conv⟩
  · intro proof bad; cases bad

theorem mapAfter (G : Context) : (publishPoint G mapPoint).1.constType 400 2 mapType 0 := .inr ⟨rfl,rfl,rfl⟩

end VLean.TermAdmission.StringListMap
