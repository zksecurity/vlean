/- `List.append._f` at slot 366 and `List.concat._f` at slot 369, with `List.append` at 367 and `List.concat` at
370. The two helpers share their shape: `fun α xs b ys => match_1 α (motive) xs ys alt1 alt2 b` where `b` is the
`List.below` package of the motive `fun _ => Y → List α`, `alt1` handles `[]` and `alt2` conses the head onto
the recursive call read from `proj PProd 0 b`. The projection of `List.below` at a cons is a typed slot premise. -/
import Proof.TermAdmission.StringWitnessListMatch
import Proof.TermAdmission.StringWitnessListBrecOn
import Proof.TermAdmission.StringWitnessListBelowAt
import Proof.TermAdmission.NatAddWitnessGo

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace VLean.TermAdmission.StringListFun
open Core Core.Admission Core.Families Core.Families.Example CoreSoundness
open Core.Recursive (baseFull)
open VLean.TermAdmission.StringListBelowAt (bel Fm)
open VLean.TermAdmission.StringListMatch (a lv T A Ls Lc nilE consE Y)

/-- The motive of the matcher: `fun xs _ => below xs → List α`. -/
def Mf (lst : Bool) : Expr := .lam (Ls A) (.lam (Y lst A) (.pi (bel (Fm lst) (.bvar 1)) (Ls A)))

def xf : Expr := .fvar 1 (Ls A)
def bf (lst : Bool) : Expr := .fvar 2 (bel (Fm lst) xf)
def yf (lst : Bool) : Expr := .fvar 3 (Y lst A)

/-- The alternative for `[]`: the second argument, consed onto `[]` for `concat`. -/
def alt1F (lst : Bool) : Expr :=
  .lam (Y lst A) (.lam (bel (Fm lst) (nilE A)) (if lst then .bvar 1 else consE A (.bvar 1) (nilE A)))
def alt2F (lst : Bool) : Expr :=
  .lam A (.lam (Ls A) (.lam (Y lst A) (.lam (bel (Fm lst) (consE A (.bvar 2) (.bvar 1)))
    (consE A (.bvar 3) (.app (.proj 7 0 (.bvar 0)) (.bvar 1))))))

def mslot (lst : Bool) : Nat := if lst then 365 else 368
def fslot (lst : Bool) : Nat := if lst then 366 else 369
def mconst (lst : Bool) : Expr := .const (mslot lst) [a,lv]
def funBody (lst : Bool) : Expr := apps (mconst lst) [A,Mf lst,xf,yf lst,alt1F lst,alt2F lst,bf lst]

def funType (lst : Bool) : Expr := close true [yf lst,bf lst,xf,A] (Ls A)
def funValue (lst : Bool) : Expr := close false [yf lst,bf lst,xf,A] (funBody lst)
def funName (lst : Bool) : ConLeche.Name :=
  (((ConLeche.Name.str .anonymous "List").str (if lst then "append" else "concat")).str "_f")
def funPoint (lst : Bool) : Point := ⟨fslot lst,funName lst,1,funType lst,.definition (funValue lst)⟩

def reference : Reserved.History := fun
  | 7 => some (.str .anonymous "PProd")
  | 200 => some ConLeche.listName
  | 209 => some ConLeche.listNilName
  | 210 => some ConLeche.listConsName
  | 361 => some (ConLeche.listName.str "below")
  | 365 => some (((ConLeche.Name.str .anonymous "List").str "append").str "match_1")
  | 368 => some (((ConLeche.Name.str .anonymous "List").str "concat").str "match_1")
  | _ => none

theorem appendFunMatched : Reserved.pointMatches reference (funPoint true) = true := by decide
theorem concatFunMatched : Reserved.pointMatches reference (funPoint false) = true := by decide

/-! ## `List.append` and `List.concat` -/

def xa : Expr := .fvar 1 (Ls A)
def ya (lst : Bool) : Expr := .fvar 2 (Y lst A)
def fcall (lst : Bool) : Expr := .app (.const (fslot lst) [a]) A
def topBody (lst : Bool) : Expr := apps (.const 364 [lv,a]) [A,Fm lst,xa,fcall lst,ya lst]
def topType (lst : Bool) : Expr := close true [ya lst,xa,A] (Ls A)
def topValue (lst : Bool) : Expr := close false [ya lst,xa,A] (topBody lst)
def tslot (lst : Bool) : Nat := if lst then 367 else 370
def topName (lst : Bool) : ConLeche.Name :=
  ((ConLeche.Name.str .anonymous "List").str (if lst then "append" else "concat"))
def topPoint (lst : Bool) : Point := ⟨tslot lst,topName lst,1,topType lst,.definition (topValue lst)⟩

def referenceTop : Reserved.History := fun
  | 200 => some ConLeche.listName
  | 364 => some (ConLeche.listName.str "brecOn")
  | 366 => some (funName true)
  | 369 => some (funName false)
  | _ => none

theorem appendMatched : Reserved.pointMatches referenceTop (topPoint true) = true := by decide
theorem concatMatched : Reserved.pointMatches referenceTop (topPoint false) = true := by decide

/-! ## The typing -/

open VLean.TermAdmission.StringListMatch (Slots tA tL tY tNil tCons)
open NatAddWitness.PProdBlock (piAt)
open NatAddWitnessCases.MatchOne (piDefEq appCheckC)
open NatWitnessBitwise (lamBind)

/-- `List.casesOn`-style matcher type at the levels `[a, S a]`. -/
def motTyS (lst : Bool) : Expr := .pi (Ls A) (.pi (Y lst A) (.sort lv))
def moS (lst : Bool) : Expr := .fvar 1 (motTyS lst)
def ysS (lst : Bool) : Expr := .fvar 3 (Y lst A)
def alt1DomS (lst : Bool) : Expr := .pi (Y lst A) (.app (.app (moS lst) (nilE A)) (.bvar 0))
def alt1S (lst : Bool) : Expr := .fvar 4 (alt1DomS lst)
def alt2DomS (lst : Bool) : Expr :=
  .pi A (.pi (Ls A) (.pi (Y lst A) (.app (.app (moS lst) (consE A (.bvar 2) (.bvar 1))) (.bvar 0))))
def alt2S (lst : Bool) : Expr := .fvar 5 (alt2DomS lst)
def xsS : Expr := .fvar 2 (Ls A)
def matchTypeAt (lst : Bool) : Expr :=
  close true [alt2S lst,alt1S lst,ysS lst,xsS,moS lst,A] (.app (.app (moS lst) xsS) (ysS lst))

local macro "fLevels" : tactic => `(tactic|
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

theorem matchLevels (lst : Bool) : LInstS (StringListMatch.matchType lst) [a,lv] (matchTypeAt lst) := by
  cases lst <;> (unfold StringListMatch.matchType matchTypeAt; fLevels)

def belowTyAt : Expr :=
  .pi T (.pi (.pi (Ls (.bvar 0)) (.sort lv)) (.pi (Ls (.bvar 1)) (.sort lv)))

theorem belowLevels : LInstS StringWitnessListBelow.declaredType [lv,a] belowTyAt := by
  have idW : LInstLS StringWitnessListBelow.w [lv,a] lv :=
    .linstls_max _ _ _ _ _ _ (by decide) (.linstls_succ _ _ _ (.linstls_param _ _ _ (.lget_last [_] _ _ rfl)))
      (.linstls_param _ _ _ (.lget_prev [_] _ _ 0 (by decide) (.lget_last [] _ _ rfl))) (.lmax_same _)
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

/-- What the helpers read: the `List` slots, the matcher, `List.below` and the projection of the below package. -/
structure FunSlots (lst : Bool) (G : Context) : Prop where
  base : Slots G
  matchC : G.1.constType (mslot lst) 2 (StringListMatch.matchType lst) 0
  red : StringWitnessListBelowReduction.Slots G
  prod : StringListBelowAt.ProdSlots G

theorem FunSlots.belowC {lst : Bool} (s : FunSlots lst G) : G.1.constType 361 2 StringWitnessListBelow.declaredType 0 :=
  s.red.declType
theorem FunSlots.projOk {lst : Bool} (s : FunSlots lst G) : Core.Check G.1 G.2
    (.proj 7 0 (.fvar 7 (bel (Fm lst) (consE A (.fvar 4 A) (.fvar 5 (Ls A))))))
    (.app (Fm lst) (.fvar 5 (Ls A))) :=
  StringListBelowAt.projChecked s.red s.prod lst

theorem tFm (lst : Bool) (s : Slots G) :
    Core.Check G.1 G.2 (Fm lst) (.pi (Ls A) (.sort lv)) := by
  cases lst
  · have body : Core.Check G.1 G.2 (.pi (Y false A) (Ls A)) (.sort lv) :=
      piCheck (Γ := G) (A := Y false A) (B := Ls A) (tY false s) (tL s) (w := lv) (.limax_same _) rfl
    exact lamBind (d := 4) (tL s) body (by decide) ⟨by decide,by decide⟩ trivial (by decide) rfl
  · have body : Core.Check G.1 G.2 (.pi (Y true A) (Ls A)) (.sort lv) :=
      piCheck (Γ := G) (A := Y true A) (B := Ls A) (tY true s) (tL s) (w := lv) (.limax_same _) rfl
    exact lamBind (d := 4) (tL s) body (by decide) ⟨by decide,by decide⟩ trivial (by decide) rfl

theorem tBel (lst : Bool) (s : FunSlots lst G) {x : Expr} (cx : Core.Check G.1 G.2 x (Ls A)) (lx : x.lbr = 0) :
    Core.Check G.1 G.2 (bel (Fm lst) x) (.sort lv) := by
  cases lst
  · have c0 : Core.Check G.1 G.2 (.const 361 [lv,a]) belowTyAt :=
      baseFull (.check_const 361 2 0 [lv,a] _ _ rfl s.belowC belowLevels ⟨rfl,rfl⟩)
    have c1 := appCheck (Γ := G) (A := T) c0 tA rfl (by decide) ⟨by decide,by decide⟩
    have c2 := appCheck (Γ := G) (A := .pi (Ls A) (.sort lv)) c1 (tFm false s.base) rfl (by decide) ⟨by decide,by decide⟩
    exact appCheck (Γ := G) (A := Ls A) c2 cx lx (by decide) ⟨by simp [Expr.lbr,apps,Example.plug,Ls,Lc,A,T,lv,a,Fm,Y,lx],by simp [Example.plug,Expr.lbr,lv,a]⟩
  · have c0 : Core.Check G.1 G.2 (.const 361 [lv,a]) belowTyAt :=
      baseFull (.check_const 361 2 0 [lv,a] _ _ rfl s.belowC belowLevels ⟨rfl,rfl⟩)
    have c1 := appCheck (Γ := G) (A := T) c0 tA rfl (by decide) ⟨by decide,by decide⟩
    have c2 := appCheck (Γ := G) (A := .pi (Ls A) (.sort lv)) c1 (tFm true s.base) rfl (by decide) ⟨by decide,by decide⟩
    exact appCheck (Γ := G) (A := Ls A) c2 cx lx (by decide) ⟨by simp [Expr.lbr,apps,Example.plug,Ls,Lc,A,T,lv,a,Fm,Y,lx],by simp [Example.plug,Expr.lbr,lv,a]⟩
theorem tMf (lst : Bool) (s : FunSlots lst G) :
    Core.Check G.1 G.2 (Mf lst) (motTyS lst) := by
  cases lst
  · have x4 : Core.Check G.1 G.2 (.fvar 4 (Ls A)) (Ls A) := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
    have bd := tBel false s x4 (by decide)
    have body : Core.Check G.1 G.2 (.pi (bel (Fm false) (.fvar 4 (Ls A))) (Ls A)) (.sort lv) :=
      piCheck (Γ := G) (A := bel (Fm false) (.fvar 4 (Ls A))) (B := Ls A) bd (tL s.base) (w := lv) (.limax_same _) rfl
    have inner := lamBind (d := 5) (tY false s.base) body (by decide) ⟨by decide,by decide⟩ trivial (by decide) rfl
    exact lamBind (d := 4) (tL s.base) inner (by decide) ⟨by decide,by decide⟩ (by simp [agrees,Example.bind,Example.plug,close,A,T,lv,a,Ls,Lc,Y,bel,Fm,Mf,xf,bf,yf,alt1F,alt2F,nilE,consE,apps,Expr.lbr]) (by decide) rfl
  · have x4 : Core.Check G.1 G.2 (.fvar 4 (Ls A)) (Ls A) := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
    have bd := tBel true s x4 (by decide)
    have body : Core.Check G.1 G.2 (.pi (bel (Fm true) (.fvar 4 (Ls A))) (Ls A)) (.sort lv) :=
      piCheck (Γ := G) (A := bel (Fm true) (.fvar 4 (Ls A))) (B := Ls A) bd (tL s.base) (w := lv) (.limax_same _) rfl
    have inner := lamBind (d := 5) (tY true s.base) body (by decide) ⟨by decide,by decide⟩ trivial (by decide) rfl
    exact lamBind (d := 4) (tL s.base) inner (by decide) ⟨by decide,by decide⟩ (by simp [agrees,Example.bind,Example.plug,close,A,T,lv,a,Ls,Lc,Y,bel,Fm,Mf,xf,bf,yf,alt1F,alt2F,nilE,consE,apps,Expr.lbr]) (by decide) rfl

theorem redMf (lst : Bool) {x y : Expr} (lx : x.lbr = 0) (ly : y.lbr = 0) :
    Core.Red G.1 G.2 (.app (.app (Mf lst) x) y) (.pi (bel (Fm lst) x) (Ls A)) := by
  cases lst
  · have b1 : Core.Red G.1 G.2 (.app (Mf false) x) (.lam (Y false A) (.pi (bel (Fm false) x) (Ls A))) :=
      Recursive.beta lx (a := Ls A) (b := .lam (Y false A) (.pi (bel (Fm false) (.bvar 1)) (Ls A))) (by decide)
        ⟨by simp [Expr.lbr,Mf,Fm,bel,apps,Ls,Lc,A,T,lv,a,Y,lx],by simp [Recursive.openOne,Expr.lbr,Fm,bel,apps,Ls,Lc,A,T,lv,a,Y,lx]⟩
    have ox : Recursive.openOne y 0 x = x := NatAddGo.openClosed y lx 0
    have b2 : Core.Red G.1 G.2 (.app (.lam (Y false A) (.pi (bel (Fm false) x) (Ls A))) y) (.pi (bel (Fm false) x) (Ls A)) := by
      have h := Recursive.beta (s := G.1) (ds := G.2) ly (a := Y false A) (b := .pi (bel (Fm false) x) (Ls A))
        (by simp [Expr.lbr,bel,apps,Fm,Ls,Lc,A,T,lv,a,Y,lx])
        ⟨by simp [Expr.lbr,bel,apps,Fm,Ls,Lc,A,T,lv,a,Y,lx,ly],by simp [Recursive.openOne,Expr.lbr,bel,apps,Fm,Ls,Lc,A,T,lv,a,Y,lx,ly,ox]⟩
      simpa [Recursive.openOne,bel,apps,Fm,Ls,Lc,A,T,lv,a,Y,ox] using h
    exact baseFull (.red_trans _ _ _ (baseFull (.red_app _ _ y b1 ⟨by simp [Expr.lbr,Mf,Fm,bel,apps,Ls,Lc,A,T,lv,a,Y,lx,ly],by simp [Expr.lbr,bel,apps,Fm,Ls,Lc,A,T,lv,a,Y,lx,ly]⟩))
      b2 ⟨by simp [Expr.lbr,Mf,Fm,bel,apps,Ls,Lc,A,T,lv,a,Y,lx,ly],by simp [Expr.lbr,bel,apps,Fm,Ls,Lc,A,T,lv,a,Y,lx]⟩)
  · have b1 : Core.Red G.1 G.2 (.app (Mf true) x) (.lam (Y true A) (.pi (bel (Fm true) x) (Ls A))) :=
      Recursive.beta lx (a := Ls A) (b := .lam (Y true A) (.pi (bel (Fm true) (.bvar 1)) (Ls A))) (by decide)
        ⟨by simp [Expr.lbr,Mf,Fm,bel,apps,Ls,Lc,A,T,lv,a,Y,lx],by simp [Recursive.openOne,Expr.lbr,Fm,bel,apps,Ls,Lc,A,T,lv,a,Y,lx]⟩
    have ox : Recursive.openOne y 0 x = x := NatAddGo.openClosed y lx 0
    have b2 : Core.Red G.1 G.2 (.app (.lam (Y true A) (.pi (bel (Fm true) x) (Ls A))) y) (.pi (bel (Fm true) x) (Ls A)) := by
      have h := Recursive.beta (s := G.1) (ds := G.2) ly (a := Y true A) (b := .pi (bel (Fm true) x) (Ls A))
        (by simp [Expr.lbr,bel,apps,Fm,Ls,Lc,A,T,lv,a,Y,lx])
        ⟨by simp [Expr.lbr,bel,apps,Fm,Ls,Lc,A,T,lv,a,Y,lx,ly],by simp [Recursive.openOne,Expr.lbr,bel,apps,Fm,Ls,Lc,A,T,lv,a,Y,lx,ly,ox]⟩
      simpa [Recursive.openOne,bel,apps,Fm,Ls,Lc,A,T,lv,a,Y,ox] using h
    exact baseFull (.red_trans _ _ _ (baseFull (.red_app _ _ y b1 ⟨by simp [Expr.lbr,Mf,Fm,bel,apps,Ls,Lc,A,T,lv,a,Y,lx,ly],by simp [Expr.lbr,bel,apps,Fm,Ls,Lc,A,T,lv,a,Y,lx,ly]⟩))
      b2 ⟨by simp [Expr.lbr,Mf,Fm,bel,apps,Ls,Lc,A,T,lv,a,Y,lx,ly],by simp [Expr.lbr,bel,apps,Fm,Ls,Lc,A,T,lv,a,Y,lx]⟩)
theorem alt1C (lst : Bool) (s : FunSlots lst G) :
    Core.Check G.1 G.2 (alt1F lst) (.pi (Y lst A) (.pi (bel (Fm lst) (nilE A)) (Ls A))) := by
  cases lst
  · have y4 : Core.Check G.1 G.2 (.fvar 4 (Y false A)) (Y false A) := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
    have val : Core.Check G.1 G.2 (if false then (.fvar 4 (Y false A)) else consE A (.fvar 4 (Y false A)) (nilE A)) (Ls A) := by
      first
      | exact y4
      | exact tCons s.base y4 (tNil s.base) (by decide) (by decide)
    have inner := lamBind (d := 5) (tBel false s (tNil s.base) (by decide)) val (by decide) ⟨by decide,by decide⟩ (by simp [agrees,Ls,Lc,A,T,lv,a]) (by decide) rfl
    exact lamBind (d := 4) (tY false s.base) inner (by decide) ⟨by decide,by decide⟩ (by simp [agrees,Example.bind,Example.plug,close,A,T,lv,a,Ls,Lc,Y,bel,Fm,Mf,xf,bf,yf,alt1F,alt2F,nilE,consE,apps,Expr.lbr]) (by decide) rfl
  · have y4 : Core.Check G.1 G.2 (.fvar 4 (Y true A)) (Y true A) := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
    have val : Core.Check G.1 G.2 (if true then (.fvar 4 (Y true A)) else consE A (.fvar 4 (Y true A)) (nilE A)) (Ls A) := by
      first
      | exact y4
      | exact tCons s.base y4 (tNil s.base) (by decide) (by decide)
    have inner := lamBind (d := 5) (tBel true s (tNil s.base) (by decide)) val (by decide) ⟨by decide,by decide⟩ (by simp [agrees,Ls,Lc,A,T,lv,a]) (by decide) rfl
    exact lamBind (d := 4) (tY true s.base) inner (by decide) ⟨by decide,by decide⟩ (by simp [agrees,Example.bind,Example.plug,close,A,T,lv,a,Ls,Lc,Y,bel,Fm,Mf,xf,bf,yf,alt1F,alt2F,nilE,consE,apps,Expr.lbr]) (by decide) rfl

theorem appCheckR {f x A A' B T : Expr} (fn : Core.Check G.1 G.2 f T) (hr : Core.Red G.1 G.2 T (.pi A B))
    (arg : Core.Check G.1 G.2 x A') (conv : A' ≠ A → Core.DefEq G.1 G.2 A' A true) (bx : x.lbr = 0) (bb : B.lbr ≤ 1)
    (cl : closedPair (.app f x) (plug [x] 0 B)) : Core.Check G.1 G.2 (.app f x) (plug [x] 0 B) :=
  baseFull (.check_app _ _ _ _ _ _ _ fn (.inr hr) arg conv (plugCorrect _ (by simp [arrayLbr,bx]) _ _ bb) cl)

theorem redFm (lst : Bool) {x : Expr} (lx : x.lbr = 0) :
    Core.Red G.1 G.2 (.app (Fm lst) x) (.pi (Y lst A) (Ls A)) := by
  cases lst
  · have h := Recursive.beta (s := G.1) (ds := G.2) lx (a := Ls A) (b := .pi (Y false A) (Ls A)) (by simp [Expr.lbr,Ls,Lc,A,T,lv,a,Y])
      ⟨by simp [Expr.lbr,Fm,Ls,Lc,A,T,lv,a,Y,lx],by simp [Recursive.openOne,Expr.lbr,Ls,Lc,A,T,lv,a,Y]⟩
    simpa [Recursive.openOne,Fm,Ls,Lc,A,T,lv,a,Y] using h
  · have h := Recursive.beta (s := G.1) (ds := G.2) lx (a := Ls A) (b := .pi (Y true A) (Ls A)) (by simp [Expr.lbr,Ls,Lc,A,T,lv,a,Y])
      ⟨by simp [Expr.lbr,Fm,Ls,Lc,A,T,lv,a,Y,lx],by simp [Recursive.openOne,Expr.lbr,Ls,Lc,A,T,lv,a,Y]⟩
    simpa [Recursive.openOne,Fm,Ls,Lc,A,T,lv,a,Y] using h

theorem alt2C (lst : Bool) (s : FunSlots lst G) :
    Core.Check G.1 G.2 (alt2F lst)
      (.pi A (.pi (Ls A) (.pi (Y lst A) (.pi (bel (Fm lst) (consE A (.bvar 2) (.bvar 1))) (Ls A))))) := by
  cases lst
  · have a4 : Core.Check G.1 G.2 (.fvar 4 A) A := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
    have s5 : Core.Check G.1 G.2 (.fvar 5 (Ls A)) (Ls A) := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
    have y6 : Core.Check G.1 G.2 (.fvar 6 (Y false A)) (Y false A) := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
    have call := appCheckR (A := Y false A) (B := Ls A) s.projOk (redFm false (x := .fvar 5 (Ls A)) (by decide)) y6
      (fun h => (h rfl).elim) (by decide) (by decide) ⟨by decide,by decide⟩
    have body := tCons s.base a4 call (by decide) (by decide)
    have l7 := lamBind (d := 7) (tBel false s (tCons s.base a4 s5 (by decide) (by decide)) (by decide)) body (by decide)
      ⟨by decide,by decide⟩ (by simp [agrees,Ls,Lc,A,T,lv,a]) (by decide) rfl
    have l6 := lamBind (d := 6) (tY false s.base) l7 (by decide) ⟨by decide,by decide⟩ (by simp [agrees,Example.bind,Example.plug,close,A,T,lv,a,Ls,Lc,Y,bel,Fm,Mf,xf,bf,yf,alt1F,alt2F,nilE,consE,apps,Expr.lbr]) (by decide) rfl
    have l5 := lamBind (d := 5) (tL s.base) l6 (by decide) ⟨by decide,by decide⟩ (by simp [agrees,Example.bind,Example.plug,close,A,T,lv,a,Ls,Lc,Y,bel,Fm,Mf,xf,bf,yf,alt1F,alt2F,nilE,consE,apps,Expr.lbr]) (by decide) rfl
    exact lamBind (d := 4) tA l5 (by decide) ⟨by decide,by decide⟩ (by simp [agrees,Example.bind,Example.plug,close,A,T,lv,a,Ls,Lc,Y,bel,Fm,Mf,xf,bf,yf,alt1F,alt2F,nilE,consE,apps,Expr.lbr]) (by decide) rfl
  · have a4 : Core.Check G.1 G.2 (.fvar 4 A) A := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
    have s5 : Core.Check G.1 G.2 (.fvar 5 (Ls A)) (Ls A) := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
    have y6 : Core.Check G.1 G.2 (.fvar 6 (Y true A)) (Y true A) := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
    have call := appCheckR (A := Y true A) (B := Ls A) s.projOk (redFm true (x := .fvar 5 (Ls A)) (by decide)) y6
      (fun h => (h rfl).elim) (by decide) (by decide) ⟨by decide,by decide⟩
    have body := tCons s.base a4 call (by decide) (by decide)
    have l7 := lamBind (d := 7) (tBel true s (tCons s.base a4 s5 (by decide) (by decide)) (by decide)) body (by decide)
      ⟨by decide,by decide⟩ (by simp [agrees,Ls,Lc,A,T,lv,a]) (by decide) rfl
    have l6 := lamBind (d := 6) (tY true s.base) l7 (by decide) ⟨by decide,by decide⟩ (by simp [agrees,Example.bind,Example.plug,close,A,T,lv,a,Ls,Lc,Y,bel,Fm,Mf,xf,bf,yf,alt1F,alt2F,nilE,consE,apps,Expr.lbr]) (by decide) rfl
    have l5 := lamBind (d := 5) (tL s.base) l6 (by decide) ⟨by decide,by decide⟩ (by simp [agrees,Example.bind,Example.plug,close,A,T,lv,a,Ls,Lc,Y,bel,Fm,Mf,xf,bf,yf,alt1F,alt2F,nilE,consE,apps,Expr.lbr]) (by decide) rfl
    exact lamBind (d := 4) tA l5 (by decide) ⟨by decide,by decide⟩ (by simp [agrees,Example.bind,Example.plug,close,A,T,lv,a,Ls,Lc,Y,bel,Fm,Mf,xf,bf,yf,alt1F,alt2F,nilE,consE,apps,Expr.lbr]) (by decide) rfl
theorem defMf (lst : Bool) {x y : Expr} (lx : x.lbr = 0) (ly : y.lbr = 0) :
    Core.DefEq G.1 G.2 (.app (.app (Mf lst) x) y) (.pi (bel (Fm lst) x) (Ls A)) true := by
  cases lst
  · exact baseFull (.defeq_red _ _ _ true true false (redMf false lx ly) (fun h => nomatch h) (fun _ => rfl)
      (fun _ => .shape_other _ _ [] (.spine_head _ (fun _ _ h => nomatch h)) trivial)
      ⟨by simp [Expr.lbr,Mf,Fm,bel,apps,Ls,Lc,A,T,lv,a,Y,lx,ly],by simp [Expr.lbr,bel,apps,Fm,Ls,Lc,A,T,lv,a,Y,lx],.inr rfl⟩)
  · exact baseFull (.defeq_red _ _ _ true true false (redMf true lx ly) (fun h => nomatch h) (fun _ => rfl)
      (fun _ => .shape_other _ _ [] (.spine_head _ (fun _ _ h => nomatch h)) trivial)
      ⟨by simp [Expr.lbr,Mf,Fm,bel,apps,Ls,Lc,A,T,lv,a,Y,lx,ly],by simp [Expr.lbr,bel,apps,Fm,Ls,Lc,A,T,lv,a,Y,lx],.inr rfl⟩)

theorem defMfSymm (lst : Bool) {x y : Expr} (lx : x.lbr = 0) (ly : y.lbr = 0) :
    Core.DefEq G.1 G.2 (.pi (bel (Fm lst) x) (Ls A)) (.app (.app (Mf lst) x) y) true := by
  cases lst
  · exact baseFull (.defeq_symm _ _ true true (defMf false lx ly)
      ⟨by simp [Expr.lbr,bel,apps,Fm,Ls,Lc,A,T,lv,a,Y,lx],by simp [Expr.lbr,Mf,Fm,bel,apps,Ls,Lc,A,T,lv,a,Y,lx,ly],.inr rfl⟩)
  · exact baseFull (.defeq_symm _ _ true true (defMf true lx ly)
      ⟨by simp [Expr.lbr,bel,apps,Fm,Ls,Lc,A,T,lv,a,Y,lx],by simp [Expr.lbr,Mf,Fm,bel,apps,Ls,Lc,A,T,lv,a,Y,lx,ly],.inr rfl⟩)

theorem conv1 (lst : Bool) :
    Core.DefEq G.1 G.2 (.pi (Y lst A) (.pi (bel (Fm lst) (nilE A)) (Ls A)))
      (.pi (Y lst A) (.app (.app (Mf lst) (nilE A)) (.bvar 0))) true := by
  cases lst
  · exact piDefEq (d := 4) (by decide) (by decide) (by decide) (by decide) rfl rfl
      (defMfSymm false (x := nilE A) (y := .fvar 4 (Y false A)) (by decide) rfl)
  · exact piDefEq (d := 4) (by decide) (by decide) (by decide) (by decide) rfl rfl
      (defMfSymm true (x := nilE A) (y := .fvar 4 (Y true A)) (by decide) rfl)

theorem conv2 (lst : Bool) :
    Core.DefEq G.1 G.2
      (.pi A (.pi (Ls A) (.pi (Y lst A) (.pi (bel (Fm lst) (consE A (.bvar 2) (.bvar 1))) (Ls A)))))
      (.pi A (.pi (Ls A) (.pi (Y lst A) (.app (.app (Mf lst) (consE A (.bvar 2) (.bvar 1))) (.bvar 0))))) true := by
  cases lst
  · exact piDefEq (d := 4) (by decide) (by decide) (by decide) (by decide) rfl rfl
      (piDefEq (d := 5) (by decide) (by decide) (by decide) (by decide) rfl rfl
        (piDefEq (d := 6) (by decide) (by decide) (by decide) (by decide) rfl rfl
          (defMfSymm false (x := consE A (.fvar 4 A) (.fvar 5 (Ls A))) (y := .fvar 6 (Y false A)) (by decide) rfl)))
  · exact piDefEq (d := 4) (by decide) (by decide) (by decide) (by decide) rfl rfl
      (piDefEq (d := 5) (by decide) (by decide) (by decide) (by decide) rfl rfl
        (piDefEq (d := 6) (by decide) (by decide) (by decide) (by decide) rfl rfl
          (defMfSymm true (x := consE A (.fvar 4 A) (.fvar 5 (Ls A))) (y := .fvar 6 (Y true A)) (by decide) rfl)))
theorem funBodyC (lst : Bool) (s : FunSlots lst G) :
    Core.Check G.1 G.2 (funBody lst) (Ls A) := by
  cases lst
  · have mc : Core.Check G.1 G.2 (mconst false) (matchTypeAt false) :=
      baseFull (.check_const (mslot false) 2 0 [a,lv] _ _ rfl s.matchC (matchLevels false) ⟨rfl,rfl⟩)
    have x1 : Core.Check G.1 G.2 xf (Ls A) := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
    have y3 : Core.Check G.1 G.2 (yf false) (Y false A) := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
    have b2 : Core.Check G.1 G.2 (bf false) (bel (Fm false) xf) := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
    have c1 := appCheck (Γ := G) (A := T) mc tA rfl (by decide) ⟨by decide,by decide⟩
    have c2 := appCheck (Γ := G) (A := motTyS false) c1 (tMf false s) rfl (by decide) ⟨by decide,by decide⟩
    have c3 := appCheck (Γ := G) (A := Ls A) c2 x1 rfl (by decide) ⟨by decide,by decide⟩
    have c4 := appCheck (Γ := G) (A := Y false A) c3 y3 rfl (by decide) ⟨by decide,by decide⟩
    have c5 := appCheckC (Γ := G) (A := .pi (Y false A) (.app (.app (Mf false) (nilE A)) (.bvar 0)))
      (A' := .pi (Y false A) (.pi (bel (Fm false) (nilE A)) (Ls A))) c4 (alt1C false s) (fun _ => conv1 false) rfl (by decide)
      ⟨by decide,by decide⟩
    have c6 := appCheckC (Γ := G)
      (A := .pi A (.pi (Ls A) (.pi (Y false A) (.app (.app (Mf false) (consE A (.bvar 2) (.bvar 1))) (.bvar 0)))))
      (A' := .pi A (.pi (Ls A) (.pi (Y false A) (.pi (bel (Fm false) (consE A (.bvar 2) (.bvar 1))) (Ls A)))))
      c5 (alt2C false s) (fun _ => conv2 false) rfl (by decide) ⟨by decide,by decide⟩
    exact appCheckR (A := bel (Fm false) xf) (B := Ls A) c6 (redMf false (x := xf) (y := yf false) rfl rfl) b2
      (fun h => (h rfl).elim) rfl (by decide) ⟨by decide,by decide⟩
  · have mc : Core.Check G.1 G.2 (mconst true) (matchTypeAt true) :=
      baseFull (.check_const (mslot true) 2 0 [a,lv] _ _ rfl s.matchC (matchLevels true) ⟨rfl,rfl⟩)
    have x1 : Core.Check G.1 G.2 xf (Ls A) := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
    have y3 : Core.Check G.1 G.2 (yf true) (Y true A) := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
    have b2 : Core.Check G.1 G.2 (bf true) (bel (Fm true) xf) := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
    have c1 := appCheck (Γ := G) (A := T) mc tA rfl (by decide) ⟨by decide,by decide⟩
    have c2 := appCheck (Γ := G) (A := motTyS true) c1 (tMf true s) rfl (by decide) ⟨by decide,by decide⟩
    have c3 := appCheck (Γ := G) (A := Ls A) c2 x1 rfl (by decide) ⟨by decide,by decide⟩
    have c4 := appCheck (Γ := G) (A := Y true A) c3 y3 rfl (by decide) ⟨by decide,by decide⟩
    have c5 := appCheckC (Γ := G) (A := .pi (Y true A) (.app (.app (Mf true) (nilE A)) (.bvar 0)))
      (A' := .pi (Y true A) (.pi (bel (Fm true) (nilE A)) (Ls A))) c4 (alt1C true s) (fun _ => conv1 true) rfl (by decide)
      ⟨by decide,by decide⟩
    have c6 := appCheckC (Γ := G)
      (A := .pi A (.pi (Ls A) (.pi (Y true A) (.app (.app (Mf true) (consE A (.bvar 2) (.bvar 1))) (.bvar 0)))))
      (A' := .pi A (.pi (Ls A) (.pi (Y true A) (.pi (bel (Fm true) (consE A (.bvar 2) (.bvar 1))) (Ls A)))))
      c5 (alt2C true s) (fun _ => conv2 true) rfl (by decide) ⟨by decide,by decide⟩
    exact appCheckR (A := bel (Fm true) xf) (B := Ls A) c6 (redMf true (x := xf) (y := yf true) rfl rfl) b2
      (fun h => (h rfl).elim) rfl (by decide) ⟨by decide,by decide⟩

theorem funChecked (lst : Bool) (s : FunSlots lst G) :
    Core.Check G.1 G.2 (funValue lst) (funType lst) := by
  cases lst
  · have x1 : Core.Check G.1 G.2 xf (Ls A) := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
    have v3 := lamBind (G := G) (d := 3) (tY false s.base) (funBodyC false s) (by decide) ⟨by decide,by decide⟩
      (by simp [agrees,Example.bind,Example.plug,close,A,T,lv,a,Ls,Lc,Y,bel,Fm,Mf,xf,bf,yf,alt1F,alt2F,funBody,mconst,nilE,consE,apps,Expr.lbr]) (by decide) rfl
    have v2 := lamBind (G := G) (d := 2) (tBel false s x1 rfl) v3 (by decide) ⟨by decide,by decide⟩
      (by simp [agrees,Example.bind,Example.plug,close,A,T,lv,a,Ls,Lc,Y,bel,Fm,Mf,xf,bf,yf,alt1F,alt2F,funBody,mconst,nilE,consE,apps,Expr.lbr]) (by decide) rfl
    have v1 := lamBind (G := G) (d := 1) (tL s.base) v2 (by decide) ⟨by decide,by decide⟩ (by simp [agrees,Example.bind,Example.plug,close,A,T,lv,a,Ls,Lc,Y,bel,Fm,Mf,xf,bf,yf,alt1F,alt2F,funBody,mconst,nilE,consE,apps,Expr.lbr]) (by decide) rfl
    exact lamBind (G := G) (d := 0) (baseFull (.check_sort _ ⟨rfl,rfl⟩)) v1 (by decide) ⟨by decide,by decide⟩
      (by simp [agrees,Example.bind,Example.plug,close,A,T,lv,a,Ls,Lc,Y,bel,Fm,Mf,xf,bf,yf,alt1F,alt2F,funBody,mconst,nilE,consE,apps,Expr.lbr]) (by decide) rfl
  · have x1 : Core.Check G.1 G.2 xf (Ls A) := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
    have v3 := lamBind (G := G) (d := 3) (tY true s.base) (funBodyC true s) (by decide) ⟨by decide,by decide⟩
      (by simp [agrees,Example.bind,Example.plug,close,A,T,lv,a,Ls,Lc,Y,bel,Fm,Mf,xf,bf,yf,alt1F,alt2F,funBody,mconst,nilE,consE,apps,Expr.lbr]) (by decide) rfl
    have v2 := lamBind (G := G) (d := 2) (tBel true s x1 rfl) v3 (by decide) ⟨by decide,by decide⟩
      (by simp [agrees,Example.bind,Example.plug,close,A,T,lv,a,Ls,Lc,Y,bel,Fm,Mf,xf,bf,yf,alt1F,alt2F,funBody,mconst,nilE,consE,apps,Expr.lbr]) (by decide) rfl
    have v1 := lamBind (G := G) (d := 1) (tL s.base) v2 (by decide) ⟨by decide,by decide⟩ (by simp [agrees,Example.bind,Example.plug,close,A,T,lv,a,Ls,Lc,Y,bel,Fm,Mf,xf,bf,yf,alt1F,alt2F,funBody,mconst,nilE,consE,apps,Expr.lbr]) (by decide) rfl
    exact lamBind (G := G) (d := 0) (baseFull (.check_sort _ ⟨rfl,rfl⟩)) v1 (by decide) ⟨by decide,by decide⟩
      (by simp [agrees,Example.bind,Example.plug,close,A,T,lv,a,Ls,Lc,Y,bel,Fm,Mf,xf,bf,yf,alt1F,alt2F,funBody,mconst,nilE,consE,apps,Expr.lbr]) (by decide) rfl

theorem funFormed (lst : Bool) (s : FunSlots lst G) : ∃ k, HasSort G (funType lst) k := by
  cases lst
  · have x1 : Core.Check G.1 G.2 xf (Ls A) := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
    have p3 := piAt (Γ := G) (d := 3) (A := Y false A) (tY false s.base) (tL s.base) (by familyImaxFact) (by decide) (by decide) rfl rfl
    have p2 := piAt (Γ := G) (d := 2) (A := bel (Fm false) xf) (tBel false s x1 rfl) p3 (by familyImaxFact) (by decide) (by decide) rfl rfl
    have p1 := piAt (Γ := G) (d := 1) (A := Ls A) (tL s.base) p2 (by familyImaxFact) (by decide) (by decide) rfl rfl
    exact ⟨_,_,piAt (Γ := G) (d := 0) (A := T) (baseFull (.check_sort _ ⟨rfl,rfl⟩)) p1 (by familyImaxFact) (by decide) (by decide) rfl rfl,.inl rfl⟩
  · have x1 : Core.Check G.1 G.2 xf (Ls A) := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
    have p3 := piAt (Γ := G) (d := 3) (A := Y true A) (tY true s.base) (tL s.base) (by familyImaxFact) (by decide) (by decide) rfl rfl
    have p2 := piAt (Γ := G) (d := 2) (A := bel (Fm true) xf) (tBel true s x1 rfl) p3 (by familyImaxFact) (by decide) (by decide) rfl rfl
    have p1 := piAt (Γ := G) (d := 1) (A := Ls A) (tL s.base) p2 (by familyImaxFact) (by decide) (by decide) rfl rfl
    exact ⟨_,_,piAt (Γ := G) (d := 0) (A := T) (baseFull (.check_sort _ ⟨rfl,rfl⟩)) p1 (by familyImaxFact) (by decide) (by decide) rfl rfl,.inl rfl⟩

theorem funClosedType (lst : Bool) : Closed 1 (funType lst) := by
  cases lst <;> exact ⟨rfl,rfl,by decide⟩

theorem funClosedValue (lst : Bool) : Closed 1 (funValue lst) := by
  cases lst <;> exact ⟨rfl,rfl,by decide⟩

/-- `List.append._f` (`lst = true`, slot 366) and `List.concat._f` (`lst = false`, slot 369). -/
theorem funStep {reserved : Point → Prop} (lst : Bool) (s : FunSlots lst G) (fresh : Fresh G (fslot lst))
    (authentic : reserved (funPoint lst)) : PointStep reserved G (funPoint lst) (publishPoint G (funPoint lst)) := by
  obtain ⟨k,hk⟩ := funFormed lst s
  refine .admit fresh authentic (funClosedType lst) k hk ?_ ?_
  · intro v h
    obtain rfl := Option.some.inj h
    exact ⟨funClosedValue lst,_,funChecked lst s,.inl rfl⟩
  · intro proof bad; cases bad

theorem funAfter (lst : Bool) (G : Context) :
    (publishPoint G (funPoint lst)).1.constType (fslot lst) 1 (funType lst) 0 := .inr ⟨rfl,rfl,rfl⟩

/-! ## `List.append` and `List.concat` -/

def motTyB : Expr := .pi (Ls A) (.sort lv)
def mB : Expr := .fvar 1 motTyB
def zB : Expr := .fvar 2 (Ls A)
def fB : Expr := .fvar 3 (.pi (Ls A) (.pi (bel mB (.bvar 0)) (.app mB (.bvar 1))))
def brecTypeAt : Expr := close true [fB,zB,mB,A] (.app mB zB)

theorem brecLevels : LInstS StringWitnessListBrecOn.brecType [lv,a] brecTypeAt := by
  unfold StringWitnessListBrecOn.brecType StringWitnessListBrecOn.target brecTypeAt
  fLevels

structure TopSlots (lst : Bool) (G : Context) : Prop where
  base : Slots G
  funC : G.1.constType (fslot lst) 1 (funType lst) 0
  brecC : G.1.constType 364 2 StringWitnessListBrecOn.brecType 0

theorem funLevels (lst : Bool) : LInstS (funType lst) [a] (funType lst) := by
  cases lst <;> (unfold funType; fLevels)
theorem defFmSymm (lst : Bool) {x : Expr} (lx : x.lbr = 0) :
    Core.DefEq G.1 G.2 (.pi (Y lst A) (Ls A)) (.app (Fm lst) x) true := by
  cases lst
  · have fwd : Core.DefEq G.1 G.2 (.app (Fm false) x) (.pi (Y false A) (Ls A)) true :=
      baseFull (.defeq_red _ _ _ true true false (redFm false lx) (fun h => nomatch h) (fun _ => rfl)
        (fun _ => .shape_other _ _ [] (.spine_head _ (fun _ _ h => nomatch h)) trivial)
        ⟨by simp [Expr.lbr,Fm,Ls,Lc,A,T,lv,a,Y,lx],by simp [Expr.lbr,Ls,Lc,A,T,lv,a,Y],.inr rfl⟩)
    exact baseFull (.defeq_symm _ _ true true fwd
      ⟨by simp [Expr.lbr,Ls,Lc,A,T,lv,a,Y],by simp [Expr.lbr,Fm,Ls,Lc,A,T,lv,a,Y,lx],.inr rfl⟩)
  · have fwd : Core.DefEq G.1 G.2 (.app (Fm true) x) (.pi (Y true A) (Ls A)) true :=
      baseFull (.defeq_red _ _ _ true true false (redFm true lx) (fun h => nomatch h) (fun _ => rfl)
        (fun _ => .shape_other _ _ [] (.spine_head _ (fun _ _ h => nomatch h)) trivial)
        ⟨by simp [Expr.lbr,Fm,Ls,Lc,A,T,lv,a,Y,lx],by simp [Expr.lbr,Ls,Lc,A,T,lv,a,Y],.inr rfl⟩)
    exact baseFull (.defeq_symm _ _ true true fwd
      ⟨by simp [Expr.lbr,Ls,Lc,A,T,lv,a,Y],by simp [Expr.lbr,Fm,Ls,Lc,A,T,lv,a,Y,lx],.inr rfl⟩)

theorem topConv (lst : Bool) :
    Core.DefEq G.1 G.2
      (.pi (Ls A) (.pi (bel (Fm lst) (.bvar 0)) (.pi (Y lst A) (Ls A))))
      (.pi (Ls A) (.pi (bel (Fm lst) (.bvar 0)) (.app (Fm lst) (.bvar 1)))) true := by
  cases lst
  · exact piDefEq (d := 3) (by decide) (by decide) (by decide) (by decide) rfl rfl
      (piDefEq (d := 4) (by decide) (by decide) (by decide) (by decide) rfl rfl
        (defFmSymm false (x := .fvar 3 (Ls A)) (by decide)))
  · exact piDefEq (d := 3) (by decide) (by decide) (by decide) (by decide) rfl rfl
      (piDefEq (d := 4) (by decide) (by decide) (by decide) (by decide) rfl rfl
        (defFmSymm true (x := .fvar 3 (Ls A)) (by decide)))

theorem topBodyC (lst : Bool) (s : TopSlots lst G) :
    Core.Check G.1 G.2 (topBody lst) (Ls A) := by
  cases lst
  · have bc : Core.Check G.1 G.2 (.const 364 [lv,a]) brecTypeAt :=
      baseFull (.check_const 364 2 0 [lv,a] _ _ rfl s.brecC brecLevels ⟨rfl,rfl⟩)
    have xaC : Core.Check G.1 G.2 xa (Ls A) := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
    have yaC : Core.Check G.1 G.2 (ya false) (Y false A) := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
    have fc0 : Core.Check G.1 G.2 (.const (fslot false) [a]) (funType false) :=
      baseFull (.check_const (fslot false) 1 0 [a] _ _ rfl s.funC (funLevels false) ⟨rfl,rfl⟩)
    have fcC := appCheck (Γ := G) (A := T) fc0 tA rfl (by decide) ⟨by decide,by decide⟩
    have c1 := appCheck (Γ := G) (A := T) bc tA rfl (by decide) ⟨by decide,by decide⟩
    have c2 := appCheck (Γ := G) (A := .pi (Ls A) (.sort lv)) c1 (tFm false s.base) rfl (by decide) ⟨by decide,by decide⟩
    have c3 := appCheck (Γ := G) (A := Ls A) c2 xaC rfl (by decide) ⟨by decide,by decide⟩
    have c4 := appCheckC (Γ := G)
      (A := .pi (Ls A) (.pi (bel (Fm false) (.bvar 0)) (.app (Fm false) (.bvar 1))))
      (A' := .pi (Ls A) (.pi (bel (Fm false) (.bvar 0)) (.pi (Y false A) (Ls A)))) c3 fcC (fun _ => topConv false) rfl (by decide)
      ⟨by decide,by decide⟩
    exact appCheckR (A := Y false A) (B := Ls A) c4 (redFm false (x := xa) rfl) yaC (fun h => (h rfl).elim) rfl (by decide)
      ⟨by decide,by decide⟩
  · have bc : Core.Check G.1 G.2 (.const 364 [lv,a]) brecTypeAt :=
      baseFull (.check_const 364 2 0 [lv,a] _ _ rfl s.brecC brecLevels ⟨rfl,rfl⟩)
    have xaC : Core.Check G.1 G.2 xa (Ls A) := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
    have yaC : Core.Check G.1 G.2 (ya true) (Y true A) := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
    have fc0 : Core.Check G.1 G.2 (.const (fslot true) [a]) (funType true) :=
      baseFull (.check_const (fslot true) 1 0 [a] _ _ rfl s.funC (funLevels true) ⟨rfl,rfl⟩)
    have fcC := appCheck (Γ := G) (A := T) fc0 tA rfl (by decide) ⟨by decide,by decide⟩
    have c1 := appCheck (Γ := G) (A := T) bc tA rfl (by decide) ⟨by decide,by decide⟩
    have c2 := appCheck (Γ := G) (A := .pi (Ls A) (.sort lv)) c1 (tFm true s.base) rfl (by decide) ⟨by decide,by decide⟩
    have c3 := appCheck (Γ := G) (A := Ls A) c2 xaC rfl (by decide) ⟨by decide,by decide⟩
    have c4 := appCheckC (Γ := G)
      (A := .pi (Ls A) (.pi (bel (Fm true) (.bvar 0)) (.app (Fm true) (.bvar 1))))
      (A' := .pi (Ls A) (.pi (bel (Fm true) (.bvar 0)) (.pi (Y true A) (Ls A)))) c3 fcC (fun _ => topConv true) rfl (by decide)
      ⟨by decide,by decide⟩
    exact appCheckR (A := Y true A) (B := Ls A) c4 (redFm true (x := xa) rfl) yaC (fun h => (h rfl).elim) rfl (by decide)
      ⟨by decide,by decide⟩
theorem topChecked (lst : Bool) (s : TopSlots lst G) :
    Core.Check G.1 G.2 (topValue lst) (topType lst) := by
  cases lst
  · have v2 := lamBind (G := G) (d := 2) (tY false s.base) (topBodyC false s) (by decide) ⟨by decide,by decide⟩
      (by simp [agrees,Example.bind,Example.plug,close,A,T,lv,a,Ls,Lc,Y,bel,Fm,xa,ya,fcall,topBody,fslot,nilE,consE,apps,Expr.lbr]) (by decide) rfl
    have v1 := lamBind (G := G) (d := 1) (tL s.base) v2 (by decide) ⟨by decide,by decide⟩ (by simp [agrees,Example.bind,Example.plug,close,A,T,lv,a,Ls,Lc,Y,bel,Fm,xa,ya,fcall,topBody,fslot,nilE,consE,apps,Expr.lbr]) (by decide) rfl
    exact lamBind (G := G) (d := 0) (baseFull (.check_sort _ ⟨rfl,rfl⟩)) v1 (by decide) ⟨by decide,by decide⟩
      (by simp [agrees,Example.bind,Example.plug,close,A,T,lv,a,Ls,Lc,Y,bel,Fm,xa,ya,fcall,topBody,fslot,nilE,consE,apps,Expr.lbr]) (by decide) rfl
  · have v2 := lamBind (G := G) (d := 2) (tY true s.base) (topBodyC true s) (by decide) ⟨by decide,by decide⟩
      (by simp [agrees,Example.bind,Example.plug,close,A,T,lv,a,Ls,Lc,Y,bel,Fm,xa,ya,fcall,topBody,fslot,nilE,consE,apps,Expr.lbr]) (by decide) rfl
    have v1 := lamBind (G := G) (d := 1) (tL s.base) v2 (by decide) ⟨by decide,by decide⟩ (by simp [agrees,Example.bind,Example.plug,close,A,T,lv,a,Ls,Lc,Y,bel,Fm,xa,ya,fcall,topBody,fslot,nilE,consE,apps,Expr.lbr]) (by decide) rfl
    exact lamBind (G := G) (d := 0) (baseFull (.check_sort _ ⟨rfl,rfl⟩)) v1 (by decide) ⟨by decide,by decide⟩
      (by simp [agrees,Example.bind,Example.plug,close,A,T,lv,a,Ls,Lc,Y,bel,Fm,xa,ya,fcall,topBody,fslot,nilE,consE,apps,Expr.lbr]) (by decide) rfl

theorem topFormed (lst : Bool) (s : TopSlots lst G) : ∃ k, HasSort G (topType lst) k := by
  cases lst
  · have p2 := piAt (Γ := G) (d := 2) (A := Y false A) (tY false s.base) (tL s.base) (by familyImaxFact) (by decide) (by decide) rfl rfl
    have p1 := piAt (Γ := G) (d := 1) (A := Ls A) (tL s.base) p2 (by familyImaxFact) (by decide) (by decide) rfl rfl
    exact ⟨_,_,piAt (Γ := G) (d := 0) (A := T) (baseFull (.check_sort _ ⟨rfl,rfl⟩)) p1 (by familyImaxFact) (by decide) (by decide) rfl rfl,.inl rfl⟩
  · have p2 := piAt (Γ := G) (d := 2) (A := Y true A) (tY true s.base) (tL s.base) (by familyImaxFact) (by decide) (by decide) rfl rfl
    have p1 := piAt (Γ := G) (d := 1) (A := Ls A) (tL s.base) p2 (by familyImaxFact) (by decide) (by decide) rfl rfl
    exact ⟨_,_,piAt (Γ := G) (d := 0) (A := T) (baseFull (.check_sort _ ⟨rfl,rfl⟩)) p1 (by familyImaxFact) (by decide) (by decide) rfl rfl,.inl rfl⟩

theorem topClosedType (lst : Bool) : Closed 1 (topType lst) := by
  cases lst <;> exact ⟨rfl,rfl,by decide⟩

theorem topClosedValue (lst : Bool) : Closed 1 (topValue lst) := by
  cases lst <;> exact ⟨rfl,rfl,by decide⟩

/-- `List.append` (`lst = true`, slot 367) and `List.concat` (`lst = false`, slot 370). -/
theorem topStep {reserved : Point → Prop} (lst : Bool) (s : TopSlots lst G) (fresh : Fresh G (tslot lst))
    (authentic : reserved (topPoint lst)) : PointStep reserved G (topPoint lst) (publishPoint G (topPoint lst)) := by
  obtain ⟨k,hk⟩ := topFormed lst s
  refine .admit fresh authentic (topClosedType lst) k hk ?_ ?_
  · intro v h
    obtain rfl := Option.some.inj h
    exact ⟨topClosedValue lst,_,topChecked lst s,.inl rfl⟩
  · intro proof bad; cases bad

theorem topAfter (lst : Bool) (G : Context) :
    (publishPoint G (topPoint lst)).1.constType (tslot lst) 1 (topType lst) 0 := .inr ⟨rfl,rfl,rfl⟩

end VLean.TermAdmission.StringListFun
