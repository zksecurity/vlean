/- `instDecidableEqList.match_1` at slot 401: one `List.casesOn` (slot 360) whose nil alternative takes a `Unit` and
whose cons alternative takes the head and tail. The motive is a plain `List α → Sort w`. -/
import Proof.TermAdmission.StringWitnessListMatch
import Proof.TermAdmission.NatBeqWitnessUnit

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace VLean.TermAdmission.StringListPlain
open Core Core.Admission Core.Families Core.Families.Example CoreSoundness
open Core.Recursive (baseFull)
open NatAddWitness.PProdBlock (piAt)
open NatAddWitnessCases.MatchOne (piDefEq appCheckC)
open VLean.TermAdmission.NatWitnessBitwise (lamBind)
open VLean.TermAdmission.StringListMatch (a w lv T A Ls Lc nilE consE xs Slots tA tL tNil tCons casesLevels cTyAt motTyC)
open VLean.TermAdmission.NatBeqMatch (Un UU UnitSlots checkUn checkUU)

def mo : Expr := .fvar 1 motTyC
def alt1Dom : Expr := .pi Un (.app mo (nilE A))
def alt1 : Expr := .fvar 3 alt1Dom
def alt2Dom : Expr := .pi A (.pi (Ls A) (.app mo (consE A (.bvar 1) (.bvar 0))))
def alt2 : Expr := .fvar 4 alt2Dom
def result : Expr := .app mo xs

def matchType : Expr := close true [alt2,alt1,xs,mo,A] result

def motive' : Expr := .lam (Ls A) (.app mo (.bvar 0))
def nilAlt : Expr := .app alt1 UU
def consAlt : Expr := .lam A (.lam (Ls A) (apps alt2 [.bvar 1,.bvar 0]))
def casesApp : Expr := apps (.const 360 [w,a]) [A,motive',xs,nilAlt,consAlt]
def matchValue : Expr := close false [alt2,alt1,xs,mo,A] casesApp

def matchName : ConLeche.Name := (ConLeche.Name.str .anonymous "instDecidableEqList").str "match_1"
def matchPoint : Point := ⟨401,matchName,2,matchType,.definition matchValue⟩

/-- The exported names of the slots the matcher reads. -/
def reference : Reserved.History := fun
  | 22 => some (.str .anonymous "Unit")
  | 23 => some ((ConLeche.Name.str .anonymous "Unit").str "unit")
  | 200 => some ConLeche.listName
  | 209 => some ConLeche.listNilName
  | 210 => some ConLeche.listConsName
  | 360 => some (ConLeche.listName.str "casesOn")
  | _ => none

theorem matchExact : Reserved.pointMatches reference matchPoint = true := by decide

structure PlainSlots (G : Context) : Prop where
  base : Slots G
  unit : UnitSlots G

variable {G : Context}

theorem tMot (s : Slots G) : Core.Check G.1 G.2 motTyC (.sort (.max lv (.succ w))) :=
  piAt (Γ := G) (d := 5) (A := Ls A) (B := .sort w) (tL s) (baseFull (.check_sort _ ⟨rfl,rfl⟩))
    (by familyImaxFact) (by decide) (by decide) rfl (by decide)

theorem tM {x : Expr} (cx : Core.Check G.1 G.2 x (Ls A)) (lx : x.lbr = 0) :
    Core.Check G.1 G.2 (.app mo x) (.sort w) :=
  appCheck (Γ := G) (A := Ls A) (B := .sort w) (baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)) cx lx (by decide)
    ⟨by simp [Expr.lbr,mo,motTyC,Ls,Lc,A,T,lv,a,lx],rfl⟩

theorem sort1 (p : PlainSlots G) : Core.Check G.1 G.2 alt1Dom (.sort w) :=
  piAt (Γ := G) (d := 5) (A := Un) (B := .app mo (nilE A)) (checkUn p.unit) (tM (tNil p.base) (by decide))
    (by familyImaxFact) (by decide) (by decide) rfl (by decide)

theorem sort2 (s : Slots G) :
    Core.Check G.1 G.2 alt2Dom (.sort (.imax lv (.imax lv w))) := by
  have ha : Core.Check G.1 G.2 (.fvar 5 A) A := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
  have hs : Core.Check G.1 G.2 (.fvar 6 (Ls A)) (Ls A) := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
  have body := tM (tCons s ha hs rfl rfl) (by decide)
  have p6 := piAt (Γ := G) (d := 6) (A := Ls A) (tL s) body (by familyImaxFact) (by decide) (by decide) rfl rfl
  exact piAt (Γ := G) (d := 5) (A := A) tA p6 (by familyImaxFact) (by decide) (by decide) rfl rfl

theorem formed (p : PlainSlots G) : ∃ k, HasSort G matchType k := by
  have tx : Core.Check G.1 G.2 xs (Ls A) := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
  have res := tM tx rfl
  have p4 := piAt (Γ := G) (d := 4) (A := alt2Dom) (sort2 p.base) res (by familyImaxFact) (by decide) (by decide) rfl rfl
  have p3 := piAt (Γ := G) (d := 3) (A := alt1Dom) (sort1 p) p4 (by familyImaxFact) (by decide) (by decide) rfl rfl
  have p2 := piAt (Γ := G) (d := 2) (A := Ls A) (tL p.base) p3 (by familyImaxFact) (by decide) (by decide) rfl rfl
  have p1 := piAt (Γ := G) (d := 1) (A := motTyC) (tMot p.base) p2 (by familyImaxFact) (by decide) (by decide) rfl rfl
  exact ⟨_,_,piAt (Γ := G) (d := 0) (A := T) (baseFull (.check_sort _ ⟨rfl,rfl⟩)) p1 (by familyImaxFact)
    (by decide) (by decide) rfl rfl,.inl rfl⟩

theorem redMotive {x : Expr} (lx : x.lbr = 0) :
    Core.Red G.1 G.2 (.app motive' x) (.app mo x) :=
  Recursive.beta lx (a := Ls A) (b := .app mo (.bvar 0)) (by decide)
    ⟨by simp [Expr.lbr,motive',mo,motTyC,Ls,Lc,A,T,lv,a,lx],by simp [Recursive.openOne,Expr.lbr,mo,motTyC,lx]⟩

theorem fromMotive {x : Expr} (lx : x.lbr = 0) :
    Core.DefEq G.1 G.2 (.app motive' x) (.app mo x) true :=
  baseFull (.defeq_red _ _ _ true true false (redMotive lx) (fun h => nomatch h) (fun _ => rfl)
    (fun _ => .shape_other _ _ [x] (.spine_app _ _ _ [] (.spine_head _ (fun _ _ h => nomatch h))) trivial)
    ⟨by simp [Expr.lbr,motive',mo,motTyC,Ls,Lc,A,T,lv,a,lx],by simp [Expr.lbr,mo,motTyC,Ls,Lc,A,T,lv,a,lx],.inr rfl⟩)

theorem toMotive {x : Expr} (lx : x.lbr = 0) :
    Core.DefEq G.1 G.2 (.app mo x) (.app motive' x) true :=
  baseFull (.defeq_symm _ _ true true (fromMotive lx)
    ⟨by simp [Expr.lbr,mo,motTyC,Ls,Lc,A,T,lv,a,lx],by simp [Expr.lbr,motive',mo,motTyC,Ls,Lc,A,T,lv,a,lx],.inr rfl⟩)

theorem motiveC (s : Slots G) : Core.Check G.1 G.2 motive' (.pi (Ls A) (.sort w)) := by
  have x5 : Core.Check G.1 G.2 (.fvar 5 (Ls A)) (Ls A) := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
  exact lamBind (d := 5) (tL s) (tM x5 (by decide)) (by decide) ⟨by decide,by decide⟩ trivial (by decide) rfl

theorem nilC (p : PlainSlots G) : Core.Check G.1 G.2 nilAlt (.app mo (nilE A)) := by
  have f : Core.Check G.1 G.2 alt1 alt1Dom := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
  exact appCheck (Γ := G) (A := Un) (B := .app mo (nilE A)) f (checkUU p.unit) rfl (by decide)
    ⟨by decide,by decide⟩

theorem consC (s : Slots G) :
    Core.Check G.1 G.2 consAlt (.pi A (.pi (Ls A) (.app mo (consE A (.bvar 1) (.bvar 0))))) := by
  have f : Core.Check G.1 G.2 alt2 alt2Dom := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
  have a5 : Core.Check G.1 G.2 (.fvar 5 A) A := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
  have s6 : Core.Check G.1 G.2 (.fvar 6 (Ls A)) (Ls A) := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
  have g1 := appCheck (Γ := G) (A := A) f a5 rfl (by decide) ⟨by decide,by decide⟩
  have g2 := appCheck (Γ := G) (A := Ls A) g1 s6 rfl (by decide) ⟨by decide,by decide⟩
  have l6 := lamBind (d := 6) (tL s) g2 (by decide) ⟨by decide,by decide⟩ (by simp [agrees,Example.bind,Example.plug,close,A,T,lv,a,Ls,Lc,mo,motTyC,xs,alt1,alt2,alt1Dom,alt2Dom,motive',nilAlt,consAlt,casesApp,result,nilE,consE,apps,Expr.lbr,Un,UU]) (by decide) rfl
  exact lamBind (d := 5) tA l6 (by decide) ⟨by decide,by decide⟩ (by simp [agrees,Example.bind,Example.plug,close,A,T,lv,a,Ls,Lc,mo,motTyC,xs,alt1,alt2,alt1Dom,alt2Dom,motive',nilAlt,consAlt,casesApp,result,nilE,consE,apps,Expr.lbr,Un,UU]) (by decide) rfl

theorem consConv :
    Core.DefEq G.1 G.2 (.pi A (.pi (Ls A) (.app mo (consE A (.bvar 1) (.bvar 0)))))
      (.pi A (.pi (Ls A) (.app motive' (consE A (.bvar 1) (.bvar 0))))) true :=
  piDefEq (d := 5) (by decide) (by decide) (by decide) (by decide) rfl rfl
    (piDefEq (d := 6) (by decide) (by decide) (by decide) (by decide) rfl rfl
      (toMotive (x := consE A (.fvar 5 A) (.fvar 6 (Ls A))) rfl))

theorem casesBody (p : PlainSlots G) : Core.Check G.1 G.2 casesApp (.app motive' xs) := by
  have c0 : Core.Check G.1 G.2 (.const 360 [w,a]) cTyAt :=
    baseFull (.check_const 360 2 0 [w,a] _ _ rfl p.base.cases casesLevels ⟨rfl,rfl⟩)
  have c1 := appCheck (Γ := G) (A := T) c0 tA rfl (by decide) ⟨by decide,by decide⟩
  have c2 := appCheck (Γ := G) (A := .pi (Ls A) (.sort w)) c1 (motiveC p.base) rfl (by decide) ⟨by decide,by decide⟩
  have xc : Core.Check G.1 G.2 xs (Ls A) := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
  have c3 := appCheck (Γ := G) (A := Ls A) c2 xc rfl (by decide) ⟨by decide,by decide⟩
  have c4 := appCheckC (Γ := G) (A := .app motive' (nilE A)) (A' := .app mo (nilE A)) c3
    (nilC p) (fun _ => toMotive (x := nilE A) (by decide)) rfl (by decide) ⟨by decide,by decide⟩
  exact appCheckC (Γ := G)
    (A := .pi A (.pi (Ls A) (.app motive' (consE A (.bvar 1) (.bvar 0)))))
    (A' := .pi A (.pi (Ls A) (.app mo (consE A (.bvar 1) (.bvar 0))))) c4 (consC p.base)
    (fun _ => consConv) rfl (by decide) ⟨by decide,by decide⟩

theorem matchChecked (p : PlainSlots G) :
    ∃ inferred, Core.Check G.1 G.2 matchValue inferred ∧ Converts G inferred matchType := by
  have v4 := lamBind (G := G) (d := 4) (sort2 p.base) (casesBody p) (by decide) ⟨by decide,by decide⟩ (by simp [agrees,Example.bind,Example.plug,close,A,T,lv,a,Ls,Lc,mo,motTyC,xs,alt1,alt2,alt1Dom,alt2Dom,motive',nilAlt,consAlt,casesApp,result,nilE,consE,apps,Expr.lbr,Un,UU]) (by decide) rfl
  have v3 := lamBind (G := G) (d := 3) (sort1 p) v4 (by decide) ⟨by decide,by decide⟩ (by simp [agrees,Example.bind,Example.plug,close,A,T,lv,a,Ls,Lc,mo,motTyC,xs,alt1,alt2,alt1Dom,alt2Dom,motive',nilAlt,consAlt,casesApp,result,nilE,consE,apps,Expr.lbr,Un,UU]) (by decide) rfl
  have v2 := lamBind (G := G) (d := 2) (tL p.base) v3 (by decide) ⟨by decide,by decide⟩ (by simp [agrees,Example.bind,Example.plug,close,A,T,lv,a,Ls,Lc,mo,motTyC,xs,alt1,alt2,alt1Dom,alt2Dom,motive',nilAlt,consAlt,casesApp,result,nilE,consE,apps,Expr.lbr,Un,UU]) (by decide) rfl
  have v1 := lamBind (G := G) (d := 1) (tMot p.base) v2 (by decide) ⟨by decide,by decide⟩ (by simp [agrees,Example.bind,Example.plug,close,A,T,lv,a,Ls,Lc,mo,motTyC,xs,alt1,alt2,alt1Dom,alt2Dom,motive',nilAlt,consAlt,casesApp,result,nilE,consE,apps,Expr.lbr,Un,UU]) (by decide) rfl
  have v0 := lamBind (G := G) (d := 0) (baseFull (.check_sort _ ⟨rfl,rfl⟩)) v1 (by decide) ⟨by decide,by decide⟩ (by simp [agrees,Example.bind,Example.plug,close,A,T,lv,a,Ls,Lc,mo,motTyC,xs,alt1,alt2,alt1Dom,alt2Dom,motive',nilAlt,consAlt,casesApp,result,nilE,consE,apps,Expr.lbr,Un,UU])
    (by decide) rfl
  exact ⟨_,v0,.inr (piDefEq (d := 0) (mode := false) (by decide) (by decide) (by decide) (by decide) rfl rfl
    (piDefEq (d := 1) (by decide) (by decide) (by decide) (by decide) rfl rfl
      (piDefEq (d := 2) (by decide) (by decide) (by decide) (by decide) rfl rfl
        (piDefEq (d := 3) (by decide) (by decide) (by decide) (by decide) rfl rfl
          (piDefEq (d := 4) (by decide) (by decide) (by decide) (by decide) rfl rfl
            (fromMotive (x := xs) rfl))))))⟩

theorem matchClosedType : Closed 2 matchType := ⟨rfl,rfl,by decide⟩
theorem matchClosedValue : Closed 2 matchValue := ⟨rfl,rfl,by decide⟩

/-- `instDecidableEqList.match_1` at slot 401. -/
theorem matchStep {reserved : Point → Prop} (p : PlainSlots G) (fresh : Fresh G 401)
    (authentic : reserved matchPoint) :
    PointStep reserved G matchPoint (publishPoint G matchPoint) := by
  obtain ⟨k,hk⟩ := formed p
  obtain ⟨inferred,check,conv⟩ := matchChecked p
  refine .admit fresh authentic matchClosedType k hk ?_ ?_
  · intro v h
    obtain rfl := Option.some.inj h
    exact ⟨matchClosedValue,inferred,check,conv⟩
  · intro proof bad; cases bad

theorem matchAfter (G : Context) : (publishPoint G matchPoint).1.constType 401 2 matchType 0 := .inr ⟨rfl,rfl,rfl⟩

end VLean.TermAdmission.StringListPlain
