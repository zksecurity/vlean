/- `List.append.match_1` at slot 365 and `List.concat.match_1` at slot 368. The two matchers differ only in the
domain of the second argument, a list for `append` and an element for `concat`, so one certificate over a flag
covers both. Each is a `List.casesOn` (slot 360, levels `[motive, elem]`) on the first argument with the second
as a fixed parameter of the motive. -/
import Proof.TermAdmission.StringWitnessListSlots

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace VLean.TermAdmission.StringListMatch
open Core Core.Admission Core.Families Core.Families.Example CoreSoundness
open Core.Recursive (baseFull)
open VLean.Core.Families.Example.ListStringSlots (formerType nilDeclType consDeclType)
open NatAddWitness.PProdBlock (piAt)
open NatAddWitnessCases.MatchOne (piDefEq appCheckC)
open VLean.TermAdmission.NatWitnessBitwise (lamBind)

def a : Level := .param 0
def w : Level := .param 1
def lv : Level := .succ a
def T : Expr := .sort lv
def A : Expr := .fvar 0 T
def Lc : Expr := .const 200 [a]
def Ls (x : Expr) : Expr := .app Lc x
def nilE (x : Expr) : Expr := .app (.const 209 [a]) x
def consE (x h t : Expr) : Expr := apps (.const 210 [a]) [x,h,t]
/-- The domain of the second argument: a list when `lst`, an element otherwise. -/
def Y (lst : Bool) (x : Expr) : Expr := if lst then Ls x else x

def motTy (lst : Bool) : Expr := .pi (Ls A) (.pi (Y lst A) (.sort w))
def mo (lst : Bool) : Expr := .fvar 1 (motTy lst)
def xs : Expr := .fvar 2 (Ls A)
def ys (lst : Bool) : Expr := .fvar 3 (Y lst A)
def alt1Dom (lst : Bool) : Expr := .pi (Y lst A) (.app (.app (mo lst) (nilE A)) (.bvar 0))
def alt1 (lst : Bool) : Expr := .fvar 4 (alt1Dom lst)
def alt2Dom (lst : Bool) : Expr :=
  .pi A (.pi (Ls A) (.pi (Y lst A) (.app (.app (mo lst) (consE A (.bvar 2) (.bvar 1))) (.bvar 0))))
def alt2 (lst : Bool) : Expr := .fvar 5 (alt2Dom lst)
def result (lst : Bool) : Expr := .app (.app (mo lst) xs) (ys lst)

def matchType (lst : Bool) : Expr := close true [alt2 lst,alt1 lst,ys lst,xs,mo lst,A] (result lst)

def motive' (lst : Bool) : Expr := .lam (Ls A) (.app (.app (mo lst) (.bvar 0)) (ys lst))
def nilAlt (lst : Bool) : Expr := .app (alt1 lst) (ys lst)
def consAlt (lst : Bool) : Expr := .lam A (.lam (Ls A) (apps (alt2 lst) [.bvar 1,.bvar 0,ys lst]))
def casesApp (lst : Bool) : Expr := apps (.const 360 [w,a]) [A,motive' lst,xs,nilAlt lst,consAlt lst]
def matchValue (lst : Bool) : Expr := close false [alt2 lst,alt1 lst,ys lst,xs,mo lst,A] (casesApp lst)

def slot (lst : Bool) : Nat := if lst then 365 else 368
def matchName (lst : Bool) : ConLeche.Name :=
  (((ConLeche.Name.str .anonymous "List").str (if lst then "append" else "concat")).str "match_1")
def matchPoint (lst : Bool) : Point := ⟨slot lst,matchName lst,2,matchType lst,.definition (matchValue lst)⟩

/-- The exported names of the slots the matchers read. -/
def reference : Reserved.History := fun
  | 200 => some ConLeche.listName
  | 209 => some ConLeche.listNilName
  | 210 => some ConLeche.listConsName
  | 360 => some (ConLeche.listName.str "casesOn")
  | _ => none

theorem appendMatched : Reserved.pointMatches reference (matchPoint true) = true := by decide
theorem concatMatched : Reserved.pointMatches reference (matchPoint false) = true := by decide

/-! ## The checks -/

/-- What the matchers read: the `List` former and constructors and `List.casesOn`. -/
structure Slots (G : Context) : Prop where
  former : G.1.constType 200 1 formerType 0
  nil : G.1.constType 209 1 nilDeclType 0
  cons : G.1.constType 210 1 consDeclType 0
  cases : G.1.constType 360 2 ListStringSlots.CasesOn.cTy 0

local macro "mLevels" : tactic => `(tactic|
  repeat' first
  | exact .linst_skip _ _ rfl rfl
  | exact .linsts_skip _ _ rfl rfl
  | exact .linstl_skip _ _ rfl
  | exact .linstls_skip _ _ rfl
  | exact .linsta_nil _
  | exact .linstas_nil _
  | exact .lget_last [] _ _ rfl
  | exact .lget_last [_] _ _ rfl
  | exact .lget_prev [_] _ _ _ (by decide) (.lget_last [] _ _ rfl)
  | apply LInstS.linsts_pi <;> try rfl
  | apply LInstS.linsts_lam <;> try rfl
  | apply LInstS.linsts_app <;> try rfl
  | apply LInstS.linsts_const <;> try rfl
  | apply LInstS.linsts_sort <;> try rfl
  | refine LInstAS.linstas_snoc [_] [_] _ _ _ ?_ ?_
  | refine LInstAS.linstas_snoc [] [] _ _ _ (.linstas_nil _) ?_
  | apply LInstLS.linstls_succ
  | apply LInstLS.linstls_param)

variable {G : Context}

theorem tA : Core.Check G.1 G.2 A T := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)

theorem tL (s : Slots G) : Core.Check G.1 G.2 (Ls A) (.sort lv) :=
  appCheck (Γ := G) (A := .sort lv) (B := .sort lv)
    (baseFull (.check_const _ _ 0 _ _ _ rfl s.former (by mLevels) ⟨rfl,rfl⟩)) tA (by decide) (by decide)
    ⟨by decide,rfl⟩

theorem tY (lst : Bool) (s : Slots G) : Core.Check G.1 G.2 (Y lst A) (.sort lv) := by
  cases lst
  · exact tA
  · exact tL s

theorem tNil (s : Slots G) : Core.Check G.1 G.2 (nilE A) (Ls A) :=
  appCheck (Γ := G) (A := .sort lv) (B := .app (.const 200 [a]) (.bvar 0))
    (baseFull (.check_const _ _ 0 _ _ _ rfl s.nil (by mLevels) ⟨rfl,rfl⟩)) tA (by decide) (by decide)
    ⟨by decide,by decide⟩

def consTy : Expr := .pi T (.pi (.bvar 0) (.pi (Ls (.bvar 1)) (Ls (.bvar 2))))

theorem tCons (s : Slots G) {h t : Expr} (ch : Core.Check G.1 G.2 h A) (ct : Core.Check G.1 G.2 t (Ls A))
    (lh : h.lbr = 0) (lt : t.lbr = 0) : Core.Check G.1 G.2 (consE A h t) (Ls A) := by
  have c0 : Core.Check G.1 G.2 (.const 210 [a]) consTy :=
    baseFull (.check_const _ _ 0 _ _ _ rfl s.cons (by unfold consTy T lv Ls Lc; mLevels) ⟨rfl,rfl⟩)
  have f := appCheck (Γ := G) (A := .sort lv) c0 tA (by decide) (by decide) ⟨by decide,by decide⟩
  have g := appCheck (Γ := G) (A := A) f ch lh (by decide)
    ⟨by simp [Expr.lbr,A,T,lv,a,lh],by simp [Example.plug,Expr.lbr,Ls,Lc,A,T,lv,a,lh]⟩
  exact appCheck (Γ := G) (A := Ls A) g ct lt (by simp [Example.plug,Expr.lbr,Ls,Lc,A,T,lv,a,lh])
    ⟨by simp [Expr.lbr,A,T,lv,a,Ls,Lc,lh,lt],by simp [Example.plug,Expr.lbr,Ls,Lc,A,T,lv,a,lh,lt]⟩

theorem tMot (lst : Bool) (s : Slots G) : Core.Check G.1 G.2 (motTy lst) (.sort (.max lv (.succ w))) := by
  cases lst
  · have inner := piAt (Γ := G) (d := 6) (A := Y false A) (B := .sort w) (tY false s)
      (baseFull (.check_sort _ ⟨rfl,rfl⟩)) (by familyImaxFact) (by decide) (by decide) rfl rfl
    exact piAt (Γ := G) (d := 6) (A := Ls A) (tL s) inner (by familyImaxFact) (by decide) (by decide)
      (by simp [Example.plug,Example.bind,motTy,Y,Ls,Lc,A,T,lv,a]) (by decide)
  · have inner := piAt (Γ := G) (d := 6) (A := Y true A) (B := .sort w) (tY true s)
      (baseFull (.check_sort _ ⟨rfl,rfl⟩)) (by familyImaxFact) (by decide) (by decide) rfl rfl
    exact piAt (Γ := G) (d := 6) (A := Ls A) (tL s) inner (by familyImaxFact) (by decide) (by decide)
      (by simp [Example.plug,Example.bind,motTy,Y,Ls,Lc,A,T,lv,a]) (by decide)

local macro "mSimp" : tactic => `(tactic|
  simp [Expr.lbr,Expr.fvb,Example.plug,Example.bind,mo,motTy,Y,Ls,Lc,A,T,lv,a,nilE,consE,apps,xs,ys,alt1,alt2,alt1Dom,
    alt2Dom,result,motive',nilAlt,consAlt] <;> first | assumption | (constructor <;> assumption))

theorem tM (lst : Bool) {x y : Expr} (cx : Core.Check G.1 G.2 x (Ls A)) (cy : Core.Check G.1 G.2 y (Y lst A))
    (lx : x.lbr = 0) (ly : y.lbr = 0) : Core.Check G.1 G.2 (.app (.app (mo lst) x) y) (.sort w) := by
  cases lst
  · have mc : Core.Check G.1 G.2 (mo false) (motTy false) := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
    have f1 := appCheck (Γ := G) (A := Ls A) (B := .pi (Y false A) (.sort w)) mc cx lx (by decide)
      ⟨by mSimp,by mSimp⟩
    exact appCheck (Γ := G) (A := Y false A) (B := .sort w) f1 cy ly (by decide) ⟨by mSimp,by mSimp⟩
  · have mc : Core.Check G.1 G.2 (mo true) (motTy true) := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
    have f1 := appCheck (Γ := G) (A := Ls A) (B := .pi (Y true A) (.sort w)) mc cx lx (by decide)
      ⟨by mSimp,by mSimp⟩
    exact appCheck (Γ := G) (A := Y true A) (B := .sort w) f1 cy ly (by decide) ⟨by mSimp,by mSimp⟩

theorem sort1 (lst : Bool) (s : Slots G) : Core.Check G.1 G.2 (alt1Dom lst) (.sort (.imax lv w)) := by
  cases lst
  · exact piAt (Γ := G) (d := 6) (A := Y false A) (B := .app (.app (mo false) (nilE A)) (.fvar 6 (Y false A)))
      (tY false s) (tM false (tNil s) (baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)) (by decide) rfl) (by familyImaxFact)
      (by decide) (by decide) (by mSimp) (by decide)
  · exact piAt (Γ := G) (d := 6) (A := Y true A) (B := .app (.app (mo true) (nilE A)) (.fvar 6 (Y true A)))
      (tY true s) (tM true (tNil s) (baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)) (by decide) rfl) (by familyImaxFact)
      (by decide) (by decide) (by mSimp) (by decide)


theorem sort2 (lst : Bool) (s : Slots G) :
    Core.Check G.1 G.2 (alt2Dom lst) (.sort (.imax lv (.imax lv (.imax lv w)))) := by
  cases lst
  · have ha : Core.Check G.1 G.2 (.fvar 6 A) A := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
    have hs : Core.Check G.1 G.2 (.fvar 7 (Ls A)) (Ls A) := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
    have hy : Core.Check G.1 G.2 (.fvar 8 (Y false A)) (Y false A) := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
    have body := tM false (tCons s ha hs rfl rfl) hy (by decide) rfl
    have p8 := piAt (Γ := G) (d := 8) (A := Y false A) (tY false s) body (by familyImaxFact) (by decide) (by decide) rfl rfl
    have p7 := piAt (Γ := G) (d := 7) (A := Ls A) (tL s) p8 (by familyImaxFact) (by decide) (by decide) rfl rfl
    exact piAt (Γ := G) (d := 6) (A := A) tA p7 (by familyImaxFact) (by decide) (by decide) rfl rfl
  · have ha : Core.Check G.1 G.2 (.fvar 6 A) A := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
    have hs : Core.Check G.1 G.2 (.fvar 7 (Ls A)) (Ls A) := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
    have hy : Core.Check G.1 G.2 (.fvar 8 (Y true A)) (Y true A) := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
    have body := tM true (tCons s ha hs rfl rfl) hy (by decide) rfl
    have p8 := piAt (Γ := G) (d := 8) (A := Y true A) (tY true s) body (by familyImaxFact) (by decide) (by decide) rfl rfl
    have p7 := piAt (Γ := G) (d := 7) (A := Ls A) (tL s) p8 (by familyImaxFact) (by decide) (by decide) rfl rfl
    exact piAt (Γ := G) (d := 6) (A := A) tA p7 (by familyImaxFact) (by decide) (by decide) rfl rfl


theorem formed (lst : Bool) (s : Slots G) : ∃ k, HasSort G (matchType lst) k := by
  cases lst
  · have tx : Core.Check G.1 G.2 xs (Ls A) := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
    have ty : Core.Check G.1 G.2 (ys false) (Y false A) := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
    have res := tM false tx ty rfl rfl
    have p5 := piAt (Γ := G) (d := 5) (A := alt2Dom false) (sort2 false s) res (by familyImaxFact) (by decide) (by decide) rfl rfl
    have p4 := piAt (Γ := G) (d := 4) (A := alt1Dom false) (sort1 false s) p5 (by familyImaxFact) (by decide) (by decide) rfl rfl
    have p3 := piAt (Γ := G) (d := 3) (A := Y false A) (tY false s) p4 (by familyImaxFact) (by decide) (by decide) rfl rfl
    have p2 := piAt (Γ := G) (d := 2) (A := Ls A) (tL s) p3 (by familyImaxFact) (by decide) (by decide) rfl rfl
    have p1 := piAt (Γ := G) (d := 1) (A := motTy false) (tMot false s) p2 (by familyImaxFact) (by decide) (by decide) rfl rfl
    exact ⟨_,_,piAt (Γ := G) (d := 0) (A := T) (baseFull (.check_sort _ ⟨rfl,rfl⟩)) p1 (by familyImaxFact)
      (by decide) (by decide) rfl rfl,.inl rfl⟩
  · have tx : Core.Check G.1 G.2 xs (Ls A) := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
    have ty : Core.Check G.1 G.2 (ys true) (Y true A) := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
    have res := tM true tx ty rfl rfl
    have p5 := piAt (Γ := G) (d := 5) (A := alt2Dom true) (sort2 true s) res (by familyImaxFact) (by decide) (by decide) rfl rfl
    have p4 := piAt (Γ := G) (d := 4) (A := alt1Dom true) (sort1 true s) p5 (by familyImaxFact) (by decide) (by decide) rfl rfl
    have p3 := piAt (Γ := G) (d := 3) (A := Y true A) (tY true s) p4 (by familyImaxFact) (by decide) (by decide) rfl rfl
    have p2 := piAt (Γ := G) (d := 2) (A := Ls A) (tL s) p3 (by familyImaxFact) (by decide) (by decide) rfl rfl
    have p1 := piAt (Γ := G) (d := 1) (A := motTy true) (tMot true s) p2 (by familyImaxFact) (by decide) (by decide) rfl rfl
    exact ⟨_,_,piAt (Γ := G) (d := 0) (A := T) (baseFull (.check_sort _ ⟨rfl,rfl⟩)) p1 (by familyImaxFact)
      (by decide) (by decide) rfl rfl,.inl rfl⟩

theorem redMotive (lst : Bool) {x : Expr} (lx : x.lbr = 0) :
    Core.Red G.1 G.2 (.app (motive' lst) x) (.app (.app (mo lst) x) (ys lst)) := by
  cases lst
  · exact Recursive.beta lx (a := Ls A) (b := .app (.app (mo false) (.bvar 0)) (ys false)) (by decide)
      ⟨by simp [Expr.lbr,motive',mo,motTy,Ls,Lc,A,T,lv,a,Y,ys,lx],by simp [Recursive.openOne,Expr.lbr,mo,motTy,Y,ys,lx]⟩
  · exact Recursive.beta lx (a := Ls A) (b := .app (.app (mo true) (.bvar 0)) (ys true)) (by decide)
      ⟨by simp [Expr.lbr,motive',mo,motTy,Ls,Lc,A,T,lv,a,Y,ys,lx],by simp [Recursive.openOne,Expr.lbr,mo,motTy,Y,ys,lx]⟩

theorem fromMotive (lst : Bool) {x : Expr} (lx : x.lbr = 0) :
    Core.DefEq G.1 G.2 (.app (motive' lst) x) (.app (.app (mo lst) x) (ys lst)) true := by
  cases lst
  · exact baseFull (.defeq_red _ _ _ true true false (redMotive false lx) (fun h => nomatch h) (fun _ => rfl)
      (fun _ => .shape_other _ _ [x,ys false] (.spine_app _ _ _ [x] (.spine_app _ _ _ []
        (.spine_head _ (fun _ _ h => nomatch h)))) trivial)
      ⟨by simp [Expr.lbr,motive',mo,motTy,Ls,Lc,A,T,lv,a,Y,ys,lx],by simp [Expr.lbr,mo,motTy,Y,ys,Ls,Lc,A,T,lv,a,lx],.inr rfl⟩)
  · exact baseFull (.defeq_red _ _ _ true true false (redMotive true lx) (fun h => nomatch h) (fun _ => rfl)
      (fun _ => .shape_other _ _ [x,ys true] (.spine_app _ _ _ [x] (.spine_app _ _ _ []
        (.spine_head _ (fun _ _ h => nomatch h)))) trivial)
      ⟨by simp [Expr.lbr,motive',mo,motTy,Ls,Lc,A,T,lv,a,Y,ys,lx],by simp [Expr.lbr,mo,motTy,Y,ys,Ls,Lc,A,T,lv,a,lx],.inr rfl⟩)

theorem toMotive (lst : Bool) {x : Expr} (lx : x.lbr = 0) :
    Core.DefEq G.1 G.2 (.app (.app (mo lst) x) (ys lst)) (.app (motive' lst) x) true := by
  cases lst
  · exact baseFull (.defeq_symm _ _ true true (fromMotive false lx)
      ⟨by simp [Expr.lbr,mo,motTy,Y,ys,Ls,Lc,A,T,lv,a,lx],by simp [Expr.lbr,motive',mo,motTy,Ls,Lc,A,T,lv,a,Y,ys,lx],.inr rfl⟩)
  · exact baseFull (.defeq_symm _ _ true true (fromMotive true lx)
      ⟨by simp [Expr.lbr,mo,motTy,Y,ys,Ls,Lc,A,T,lv,a,lx],by simp [Expr.lbr,motive',mo,motTy,Ls,Lc,A,T,lv,a,Y,ys,lx],.inr rfl⟩)

theorem motiveC (lst : Bool) (s : Slots G) :
    Core.Check G.1 G.2 (motive' lst) (.pi (Ls A) (.sort w)) := by
  cases lst
  · have x6 : Core.Check G.1 G.2 (.fvar 6 (Ls A)) (Ls A) := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
    have y3 : Core.Check G.1 G.2 (ys false) (Y false A) := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
    exact lamBind (d := 6) (tL s) (tM false x6 y3 (by decide) rfl) (by decide) ⟨by decide,by decide⟩ trivial (by decide) rfl
  · have x6 : Core.Check G.1 G.2 (.fvar 6 (Ls A)) (Ls A) := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
    have y3 : Core.Check G.1 G.2 (ys true) (Y true A) := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
    exact lamBind (d := 6) (tL s) (tM true x6 y3 (by decide) rfl) (by decide) ⟨by decide,by decide⟩ trivial (by decide) rfl

theorem nilC (lst : Bool) :
    Core.Check G.1 G.2 (nilAlt lst) (.app (.app (mo lst) (nilE A)) (ys lst)) := by
  cases lst
  · have f : Core.Check G.1 G.2 (alt1 false) (alt1Dom false) := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
    have y3 : Core.Check G.1 G.2 (ys false) (Y false A) := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
    exact appCheck (Γ := G) (A := Y false A) (B := .app (.app (mo false) (nilE A)) (.bvar 0)) f y3 rfl (by decide)
      ⟨by decide,by decide⟩
  · have f : Core.Check G.1 G.2 (alt1 true) (alt1Dom true) := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
    have y3 : Core.Check G.1 G.2 (ys true) (Y true A) := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
    exact appCheck (Γ := G) (A := Y true A) (B := .app (.app (mo true) (nilE A)) (.bvar 0)) f y3 rfl (by decide)
      ⟨by decide,by decide⟩

theorem consC (lst : Bool) (s : Slots G) :
    Core.Check G.1 G.2 (consAlt lst)
      (.pi A (.pi (Ls A) (.app (.app (mo lst) (consE A (.bvar 1) (.bvar 0))) (ys lst)))) := by
  cases lst
  · have f : Core.Check G.1 G.2 (alt2 false) (alt2Dom false) := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
    have a6 : Core.Check G.1 G.2 (.fvar 6 A) A := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
    have s7 : Core.Check G.1 G.2 (.fvar 7 (Ls A)) (Ls A) := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
    have y3 : Core.Check G.1 G.2 (ys false) (Y false A) := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
    have g1 := appCheck (Γ := G) (A := A) f a6 rfl (by decide) ⟨by decide,by decide⟩
    have g2 := appCheck (Γ := G) (A := Ls A) g1 s7 rfl (by decide) ⟨by decide,by decide⟩
    have g3 := appCheck (Γ := G) (A := Y false A) g2 y3 rfl (by decide) ⟨by decide,by decide⟩
    have l7 := lamBind (d := 7) (tL s) g3 (by decide) ⟨by decide,by decide⟩ (by simp [agrees,Example.bind,Example.plug,close,A,T,lv,a,Ls,Lc,Y,mo,motTy,xs,ys,alt1,alt2,alt1Dom,alt2Dom,motive',nilAlt,consAlt,casesApp,result,nilE,consE,apps,Expr.lbr]) (by decide) rfl
    exact lamBind (d := 6) tA l7 (by decide) ⟨by decide,by decide⟩ (by simp [agrees,Example.bind,Example.plug,close,A,T,lv,a,Ls,Lc,Y,mo,motTy,xs,ys,alt1,alt2,alt1Dom,alt2Dom,motive',nilAlt,consAlt,casesApp,result,nilE,consE,apps,Expr.lbr]) (by decide) rfl
  · have f : Core.Check G.1 G.2 (alt2 true) (alt2Dom true) := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
    have a6 : Core.Check G.1 G.2 (.fvar 6 A) A := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
    have s7 : Core.Check G.1 G.2 (.fvar 7 (Ls A)) (Ls A) := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
    have y3 : Core.Check G.1 G.2 (ys true) (Y true A) := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
    have g1 := appCheck (Γ := G) (A := A) f a6 rfl (by decide) ⟨by decide,by decide⟩
    have g2 := appCheck (Γ := G) (A := Ls A) g1 s7 rfl (by decide) ⟨by decide,by decide⟩
    have g3 := appCheck (Γ := G) (A := Y true A) g2 y3 rfl (by decide) ⟨by decide,by decide⟩
    have l7 := lamBind (d := 7) (tL s) g3 (by decide) ⟨by decide,by decide⟩ (by simp [agrees,Example.bind,Example.plug,close,A,T,lv,a,Ls,Lc,Y,mo,motTy,xs,ys,alt1,alt2,alt1Dom,alt2Dom,motive',nilAlt,consAlt,casesApp,result,nilE,consE,apps,Expr.lbr]) (by decide) rfl
    exact lamBind (d := 6) tA l7 (by decide) ⟨by decide,by decide⟩ (by simp [agrees,Example.bind,Example.plug,close,A,T,lv,a,Ls,Lc,Y,mo,motTy,xs,ys,alt1,alt2,alt1Dom,alt2Dom,motive',nilAlt,consAlt,casesApp,result,nilE,consE,apps,Expr.lbr]) (by decide) rfl

theorem consConv (lst : Bool) :
    Core.DefEq G.1 G.2 (.pi A (.pi (Ls A) (.app (.app (mo lst) (consE A (.bvar 1) (.bvar 0))) (ys lst))))
      (.pi A (.pi (Ls A) (.app (motive' lst) (consE A (.bvar 1) (.bvar 0))))) true := by
  cases lst
  · exact piDefEq (d := 6) (by decide) (by decide) (by decide) (by decide) rfl rfl
      (piDefEq (d := 7) (by decide) (by decide) (by decide) (by decide) rfl rfl
        (toMotive false (x := consE A (.fvar 6 A) (.fvar 7 (Ls A))) rfl))
  · exact piDefEq (d := 6) (by decide) (by decide) (by decide) (by decide) rfl rfl
      (piDefEq (d := 7) (by decide) (by decide) (by decide) (by decide) rfl rfl
        (toMotive true (x := consE A (.fvar 6 A) (.fvar 7 (Ls A))) rfl))

/-- `List.casesOn`'s type at the levels `[motive, elem] = [w, a]`. -/
def motTyC : Expr := .pi (Ls A) (.sort w)
def mC : Expr := .fvar 1 motTyC
def zC : Expr := .fvar 2 (Ls A)
def nnC : Expr := .fvar 3 (.app mC (nilE A))
def hhC : Expr := .fvar 5 A
def ttC : Expr := .fvar 6 (Ls A)
def cDomC : Expr := close true [ttC,hhC] (.app mC (consE A hhC ttC))
def ccC : Expr := .fvar 4 cDomC
def cTyAt : Expr := close true [ccC,nnC,zC,mC,A] (.app mC zC)

theorem casesLevels : LInstS ListStringSlots.CasesOn.cTy [w,a] cTyAt := by
  unfold ListStringSlots.CasesOn.cTy cTyAt
  mLevels

theorem casesBody (lst : Bool) (s : Slots G) :
    Core.Check G.1 G.2 (casesApp lst) (.app (motive' lst) xs) := by
  cases lst
  · have c0 : Core.Check G.1 G.2 (.const 360 [w,a]) cTyAt :=
      baseFull (.check_const 360 2 0 [w,a] _ _ rfl s.cases casesLevels ⟨rfl,rfl⟩)
    have c1 := appCheck (Γ := G) (A := T) c0 tA rfl (by decide) ⟨by decide,by decide⟩
    have c2 := appCheck (Γ := G) (A := .pi (Ls A) (.sort w)) c1 (motiveC false s) rfl (by decide) ⟨by decide,by decide⟩
    have xc : Core.Check G.1 G.2 xs (Ls A) := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
    have c3 := appCheck (Γ := G) (A := Ls A) c2 xc rfl (by decide) ⟨by decide,by decide⟩
    have c4 := appCheckC (Γ := G) (A := .app (motive' false) (nilE A)) (A' := .app (.app (mo false) (nilE A)) (ys false)) c3
      (nilC false) (fun _ => toMotive false (x := nilE A) (by decide)) rfl (by decide) ⟨by decide,by decide⟩
    exact appCheckC (Γ := G)
      (A := .pi A (.pi (Ls A) (.app (motive' false) (consE A (.bvar 1) (.bvar 0)))))
      (A' := .pi A (.pi (Ls A) (.app (.app (mo false) (consE A (.bvar 1) (.bvar 0))) (ys false)))) c4 (consC false s)
      (fun _ => consConv false) rfl (by decide) ⟨by decide,by decide⟩
  · have c0 : Core.Check G.1 G.2 (.const 360 [w,a]) cTyAt :=
      baseFull (.check_const 360 2 0 [w,a] _ _ rfl s.cases casesLevels ⟨rfl,rfl⟩)
    have c1 := appCheck (Γ := G) (A := T) c0 tA rfl (by decide) ⟨by decide,by decide⟩
    have c2 := appCheck (Γ := G) (A := .pi (Ls A) (.sort w)) c1 (motiveC true s) rfl (by decide) ⟨by decide,by decide⟩
    have xc : Core.Check G.1 G.2 xs (Ls A) := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
    have c3 := appCheck (Γ := G) (A := Ls A) c2 xc rfl (by decide) ⟨by decide,by decide⟩
    have c4 := appCheckC (Γ := G) (A := .app (motive' true) (nilE A)) (A' := .app (.app (mo true) (nilE A)) (ys true)) c3
      (nilC true) (fun _ => toMotive true (x := nilE A) (by decide)) rfl (by decide) ⟨by decide,by decide⟩
    exact appCheckC (Γ := G)
      (A := .pi A (.pi (Ls A) (.app (motive' true) (consE A (.bvar 1) (.bvar 0)))))
      (A' := .pi A (.pi (Ls A) (.app (.app (mo true) (consE A (.bvar 1) (.bvar 0))) (ys true)))) c4 (consC true s)
      (fun _ => consConv true) rfl (by decide) ⟨by decide,by decide⟩

theorem matchChecked (lst : Bool) (s : Slots G) :
    ∃ inferred, Core.Check G.1 G.2 (matchValue lst) inferred ∧ Converts G inferred (matchType lst) := by
  cases lst
  · have v5 := lamBind (G := G) (d := 5) (sort2 false s) (casesBody false s) (by decide) ⟨by decide,by decide⟩ (by simp [agrees,Example.bind,Example.plug,close,A,T,lv,a,Ls,Lc,Y,mo,motTy,xs,ys,alt1,alt2,alt1Dom,alt2Dom,motive',nilAlt,consAlt,casesApp,result,nilE,consE,apps,Expr.lbr]) (by decide) rfl
    have v4 := lamBind (G := G) (d := 4) (sort1 false s) v5 (by decide) ⟨by decide,by decide⟩ (by simp [agrees,Example.bind,Example.plug,close,A,T,lv,a,Ls,Lc,Y,mo,motTy,xs,ys,alt1,alt2,alt1Dom,alt2Dom,motive',nilAlt,consAlt,casesApp,result,nilE,consE,apps,Expr.lbr]) (by decide) rfl
    have v3 := lamBind (G := G) (d := 3) (tY false s) v4 (by decide) ⟨by decide,by decide⟩ (by simp [agrees,Example.bind,Example.plug,close,A,T,lv,a,Ls,Lc,Y,mo,motTy,xs,ys,alt1,alt2,alt1Dom,alt2Dom,motive',nilAlt,consAlt,casesApp,result,nilE,consE,apps,Expr.lbr]) (by decide) rfl
    have v2 := lamBind (G := G) (d := 2) (tL s) v3 (by decide) ⟨by decide,by decide⟩ (by simp [agrees,Example.bind,Example.plug,close,A,T,lv,a,Ls,Lc,Y,mo,motTy,xs,ys,alt1,alt2,alt1Dom,alt2Dom,motive',nilAlt,consAlt,casesApp,result,nilE,consE,apps,Expr.lbr]) (by decide) rfl
    have v1 := lamBind (G := G) (d := 1) (tMot false s) v2 (by decide) ⟨by decide,by decide⟩ (by simp [agrees,Example.bind,Example.plug,close,A,T,lv,a,Ls,Lc,Y,mo,motTy,xs,ys,alt1,alt2,alt1Dom,alt2Dom,motive',nilAlt,consAlt,casesApp,result,nilE,consE,apps,Expr.lbr]) (by decide) rfl
    have v0 := lamBind (G := G) (d := 0) (baseFull (.check_sort _ ⟨rfl,rfl⟩)) v1 (by decide) ⟨by decide,by decide⟩ (by simp [agrees,Example.bind,Example.plug,close,A,T,lv,a,Ls,Lc,Y,mo,motTy,xs,ys,alt1,alt2,alt1Dom,alt2Dom,motive',nilAlt,consAlt,casesApp,result,nilE,consE,apps,Expr.lbr])
      (by decide) rfl
    exact ⟨_,v0,.inr (piDefEq (d := 0) (mode := false) (by decide) (by decide) (by decide) (by decide) rfl rfl
      (piDefEq (d := 1) (by decide) (by decide) (by decide) (by decide) rfl rfl
        (piDefEq (d := 2) (by decide) (by decide) (by decide) (by decide) rfl rfl
          (piDefEq (d := 3) (by decide) (by decide) (by decide) (by decide) rfl rfl
            (piDefEq (d := 4) (by decide) (by decide) (by decide) (by decide) rfl rfl
              (piDefEq (d := 5) (by decide) (by decide) (by decide) (by decide) rfl rfl
                (fromMotive false (x := xs) rfl)))))))⟩
  · have v5 := lamBind (G := G) (d := 5) (sort2 true s) (casesBody true s) (by decide) ⟨by decide,by decide⟩ (by simp [agrees,Example.bind,Example.plug,close,A,T,lv,a,Ls,Lc,Y,mo,motTy,xs,ys,alt1,alt2,alt1Dom,alt2Dom,motive',nilAlt,consAlt,casesApp,result,nilE,consE,apps,Expr.lbr]) (by decide) rfl
    have v4 := lamBind (G := G) (d := 4) (sort1 true s) v5 (by decide) ⟨by decide,by decide⟩ (by simp [agrees,Example.bind,Example.plug,close,A,T,lv,a,Ls,Lc,Y,mo,motTy,xs,ys,alt1,alt2,alt1Dom,alt2Dom,motive',nilAlt,consAlt,casesApp,result,nilE,consE,apps,Expr.lbr]) (by decide) rfl
    have v3 := lamBind (G := G) (d := 3) (tY true s) v4 (by decide) ⟨by decide,by decide⟩ (by simp [agrees,Example.bind,Example.plug,close,A,T,lv,a,Ls,Lc,Y,mo,motTy,xs,ys,alt1,alt2,alt1Dom,alt2Dom,motive',nilAlt,consAlt,casesApp,result,nilE,consE,apps,Expr.lbr]) (by decide) rfl
    have v2 := lamBind (G := G) (d := 2) (tL s) v3 (by decide) ⟨by decide,by decide⟩ (by simp [agrees,Example.bind,Example.plug,close,A,T,lv,a,Ls,Lc,Y,mo,motTy,xs,ys,alt1,alt2,alt1Dom,alt2Dom,motive',nilAlt,consAlt,casesApp,result,nilE,consE,apps,Expr.lbr]) (by decide) rfl
    have v1 := lamBind (G := G) (d := 1) (tMot true s) v2 (by decide) ⟨by decide,by decide⟩ (by simp [agrees,Example.bind,Example.plug,close,A,T,lv,a,Ls,Lc,Y,mo,motTy,xs,ys,alt1,alt2,alt1Dom,alt2Dom,motive',nilAlt,consAlt,casesApp,result,nilE,consE,apps,Expr.lbr]) (by decide) rfl
    have v0 := lamBind (G := G) (d := 0) (baseFull (.check_sort _ ⟨rfl,rfl⟩)) v1 (by decide) ⟨by decide,by decide⟩ (by simp [agrees,Example.bind,Example.plug,close,A,T,lv,a,Ls,Lc,Y,mo,motTy,xs,ys,alt1,alt2,alt1Dom,alt2Dom,motive',nilAlt,consAlt,casesApp,result,nilE,consE,apps,Expr.lbr])
      (by decide) rfl
    exact ⟨_,v0,.inr (piDefEq (d := 0) (mode := false) (by decide) (by decide) (by decide) (by decide) rfl rfl
      (piDefEq (d := 1) (by decide) (by decide) (by decide) (by decide) rfl rfl
        (piDefEq (d := 2) (by decide) (by decide) (by decide) (by decide) rfl rfl
          (piDefEq (d := 3) (by decide) (by decide) (by decide) (by decide) rfl rfl
            (piDefEq (d := 4) (by decide) (by decide) (by decide) (by decide) rfl rfl
              (piDefEq (d := 5) (by decide) (by decide) (by decide) (by decide) rfl rfl
                (fromMotive true (x := xs) rfl)))))))⟩

theorem matchClosedType (lst : Bool) : Closed 2 (matchType lst) := by
  cases lst <;> exact ⟨rfl,rfl,by decide⟩

theorem matchClosedValue (lst : Bool) : Closed 2 (matchValue lst) := by
  cases lst <;> exact ⟨rfl,rfl,by decide⟩

/-- `List.append.match_1` (`lst = true`, slot 365) and `List.concat.match_1` (`lst = false`, slot 368). -/
theorem matchStep {reserved : Point → Prop} (lst : Bool) (s : Slots G) (fresh : Fresh G (slot lst))
    (authentic : reserved (matchPoint lst)) :
    PointStep reserved G (matchPoint lst) (publishPoint G (matchPoint lst)) := by
  obtain ⟨k,hk⟩ := formed lst s
  obtain ⟨inferred,check,conv⟩ := matchChecked lst s
  refine .admit fresh authentic (matchClosedType lst) k hk ?_ ?_
  · intro v h
    obtain rfl := Option.some.inj h
    exact ⟨matchClosedValue lst,inferred,check,conv⟩
  · intro proof bad; cases bad

theorem matchAfter (lst : Bool) (G : Context) :
    (publishPoint G (matchPoint lst)).1.constType (slot lst) 2 (matchType lst) 0 := .inr ⟨rfl,rfl,rfl⟩

end VLean.TermAdmission.StringListMatch
