/- Exact List.flatten and its exported bottom-up worker. -/
import Proof.TermAdmission.StringWitnessFlattenMatch
import Proof.TermAdmission.StringWitnessListFun

set_option autoImplicit false
set_option linter.unusedSimpArgs false
namespace VLean.TermAdmission.StringWitnessFlatten
open Core Core.Admission Core.Families Core.Families.Example
open Core.Recursive (baseFull)
open NatAddWitness.PUnitBlock (piAt)
open NatAddWitnessCases (fixedConst)
open NatAddWitnessCases.MatchOne (appCheckC piDefEq)
open NatWitnessBitwise (lamBind)
open StringListFun (appCheckR)
open StringListMatch (a lv T A Ls Lc nilE consE)
open StringWitnessFlattenMatch (Y LL un tA tT tList tNil tCons)
open StringWitnessFlattenBelow (bel Fm hd tl consH)

def box (x : Expr) := bel Fm x
def Mf : Expr := .lam LL (.pi (box (.bvar 0)) Y)
def nalt : Expr := .lam un (.lam (box (nilE Y)) (nilE A))
def append (h t : Expr) := apps (.const 367 [a]) [A,h,t]
def calt : Expr := .lam Y (.lam LL (.lam (box (consE Y (.bvar 1) (.bvar 0)))
  (append (.bvar 2) (.proj 7 0 (.bvar 0)))))
def x := Expr.fvar 1 LL
def pkg := Expr.fvar 2 (box x)
def hval := apps (.const 393 [a,lv]) [A,Mf,x,nalt,calt,pkg]
def helperType : Expr := close true [pkg,x,A] Y
def helperValue : Expr := close false [pkg,x,A] hval
def name : ConLeche.Name := ConLeche.listName.str "flatten"
def helperName := name.str "_f"
def helper : Point := ⟨394,helperName,1,helperType,.definition helperValue⟩
def topType : Expr := close true [x,A] Y
def topBody := apps (.const 364 [lv,a]) [Y,Fm,x,.app (.const 394 [a]) A]
def topValue : Expr := close false [x,A] topBody
def topPoint : Point := ⟨395,name,1,topType,.definition topValue⟩

structure Slots (G : Context) : Prop where
  basis : StringWitnessFlattenMatch.Slots G
  red : StringWitnessListBelowReduction.Slots G
  prod : StringListBelowAt.ProdSlots G
  matcher : G.1.constType 393 2 StringWitnessFlattenMatch.type 0
  listElim : G.1.eliminator 200 = false
  listClass : G.1.natOpClass 200 = 0
  append : G.1.constType 367 1 (StringListFun.topType true) 0

structure TopSlots (G : Context) : Prop where
  basis : StringWitnessFlattenMatch.Slots G
  brec : G.1.constType 364 2 StringWitnessListBrecOn.brecType 0
  helper : G.1.constType 394 1 helperType 0
  listElim : G.1.eliminator 200 = false
  listClass : G.1.natOpClass 200 = 0

local macro "lvls" : tactic => `(tactic|
  (repeat' first
  | exact .linsts_skip _ _ rfl rfl
  | exact .lget_last [] _ _ rfl
  | exact .lget_last [_] _ _ rfl
  | exact .lget_prev [_] _ _ _ (by decide) (.lget_last [] _ _ rfl)
  | apply LInstS.linsts_pi <;> try rfl
  | apply LInstS.linsts_const <;> try rfl
  | apply LInstS.linsts_sort <;> try rfl
  | apply LInstS.linsts_app <;> try rfl
  | apply LInstS.linsts_lam <;> try rfl
  | refine LInstAS.linstas_snoc [] [] _ _ _ (.linstas_nil _) ?_
  | refine LInstAS.linstas_snoc [_] [_] _ _ _ ?_ ?_
  | apply LInstLS.linstls_succ
  | refine LInstLS.linstls_max _ _ _ _ _ _ (by decide) ?_ ?_ (.lmax_same _)
  | apply LInstLS.linstls_param))
local macro "ap" "(" f:term "," a:term ")" : term => `(appCheck $f $a rfl (by decide) ⟨rfl,rfl⟩)
local macro "tvar" : term => `(baseFull (.check_fvar _ _ ⟨rfl,rfl⟩))
local macro "pclose" "(" d:term "," a:term "," b:term "," lev:term ")" : term => `(
  piAt (d := $d) $a $b $lev (by decide) (by decide) rfl (by decide))
local macro "lclose" "(" d:term "," a:term "," b:term ")" : term => `(
  lamBind (d := $d) $a $b (by decide) ⟨rfl,rfl⟩
    (by first | exact trivial | simp [agrees,Example.bind,Example.plug,Expr.lbr,
      A,a,lv,T,Ls,Lc,Y,LL,un,Mf,box,bel,Fm,StringWitnessFlattenBelow.As,x,pkg,hd,tl,consH,
      nilE,consE,apps]) (by decide) rfl)

private theorem sortUp : LIMaxS (.succ lv) lv (.succ lv) :=
  .limax_pos _ _ _ rfl (.lmax_offset _ _ a 2 1
    (.loffset_succ _ _ _ (.loffset_succ _ _ _ (.loffset_base _ (by intro w h; cases h))))
    (.loffset_succ _ _ _ (.loffset_base _ (by intro w h; cases h))))

section
variable {G : Context}

theorem tY (s : StringWitnessFlattenMatch.Slots G) : Core.Check G.1 G.2 Y T := tList s tA rfl
theorem tLL (s : StringWitnessFlattenMatch.Slots G) : Core.Check G.1 G.2 LL T := tList s (tY s) rfl
theorem tFm (s : StringWitnessFlattenMatch.Slots G) : Core.Check G.1 G.2 Fm (.pi LL T) :=
  lclose(1,tLL s,tY s)

theorem tBox (s : Slots G) {z : Expr} (cz : Core.Check G.1 G.2 z LL) (cl : z.lbr = 0) :
    Core.Check G.1 G.2 (box z) T := by
  have c : Core.Check G.1 G.2 (.const 361 [lv,a]) StringListFun.belowTyAt :=
    baseFull (.check_const _ _ 0 _ _ _ rfl s.red.declType StringListFun.belowLevels ⟨rfl,rfl⟩)
  exact appCheck (Γ := G) (B := T) (ap(ap(c,tY s.basis),tFm s.basis)) cz cl (by decide)
    ⟨by simp [Expr.lbr,T,cl,Fm,Ls,Lc,Y,LL,A,StringWitnessFlattenBelow.As],rfl⟩

private theorem typeMf (s : Slots G) :
    Core.Check G.1 G.2 Mf (.pi LL T) := by
  have xf : Core.Check G.1 G.2 x LL := tvar
  have q := piCheck (Γ := G) (B := Y) (tBox s xf rfl) (tY s.basis) (.limax_same _) rfl
  exact lclose(1,tLL s.basis,q)

theorem helperFormed (s : Slots G) : HasSort G helperType (.succ lv) := by
  have xf : Core.Check G.1 G.2 x LL := tvar
  exact ⟨_,pclose(0,tT,pclose(1,tLL s.basis,pclose(2,tBox s xf rfl,tY s.basis,.limax_same _),.limax_same _),sortUp),.inl rfl⟩

private theorem redMf (z : Expr) (zc : z.lbr = 0) : Core.Red G.1 G.2 (.app Mf z) (.pi (box z) Y) :=
  Recursive.beta zc (a := LL) (b := .pi (box (.bvar 0)) Y) (by decide)
    ⟨by simp [Expr.lbr,Mf,box,bel,Fm,LL,Y,Ls,Lc,A,T,apps,StringWitnessFlattenBelow.As,zc],
      by simp [Recursive.openOne,Expr.lbr,box,bel,Fm,LL,Y,Ls,Lc,A,T,apps,StringWitnessFlattenBelow.As,zc]⟩

private theorem toMf (z : Expr) (zc : z.lbr = 0) : Core.DefEq G.1 G.2 (.pi (box z) Y) (.app Mf z) true := by
  have a : (Expr.app Mf z).lbr = 0 := by
    simp [Expr.lbr,Mf,box,bel,Fm,LL,Y,Ls,Lc,A,T,apps,StringWitnessFlattenBelow.As,zc]
  have b : (Expr.pi (box z) Y).lbr = 0 := by
    simp [Expr.lbr,box,bel,Fm,LL,Y,Ls,Lc,A,T,apps,StringWitnessFlattenBelow.As,zc]
  exact baseFull (.defeq_symm _ _ true true
    (baseFull (.defeq_red _ _ _ true true false (redMf z zc) (fun h => nomatch h) (fun _ => rfl)
      (fun _ => .shape_other _ _ [] (.spine_head _ (fun _ _ h => nomatch h)) trivial)
      ⟨a,b,.inr rfl⟩)) ⟨b,a,.inr rfl⟩)

private theorem fromFm {z : Expr} (el : G.1.eliminator 200 = false) (cl : G.1.natOpClass 200 = 0) (zc : z.lbr = 0) :
    Core.DefEq G.1 G.2 (.app Fm z) Y true := by
  have red : Core.Red G.1 G.2 (.app Fm z) Y :=
    Recursive.beta zc (a := LL) (b := Y) (by decide)
      ⟨by simp [Expr.lbr,Fm,LL,Y,Ls,Lc,A,T,StringWitnessFlattenBelow.As,zc],rfl⟩
  have h : Shape G.1 Y := .shape_const _ 200 [a] [A] (CoreSoundness.IotaWitness.spine 200 [a] [A]) el
    (fun no _ => (no cl).elim) (fun h => by rw [cl] at h; contradiction)
  exact baseFull (.defeq_red _ _ _ true true false red (fun q => nomatch q) (fun _ => rfl) (fun _ => h)
    ⟨by simp [Expr.lbr,Fm,LL,Y,Ls,Lc,A,T,StringWitnessFlattenBelow.As,zc],rfl,.inr rfl⟩)

private theorem fmSymm {z : Expr} (el : G.1.eliminator 200 = false) (cl : G.1.natOpClass 200 = 0) (zc : z.lbr = 0) :
    Core.DefEq G.1 G.2 Y (.app Fm z) true :=
  baseFull (.defeq_symm _ _ true true (fromFm el cl zc)
    ⟨rfl,by simp [Expr.lbr,Fm,LL,Y,Ls,Lc,A,T,StringWitnessFlattenBelow.As,zc],.inr rfl⟩)

private def nt := Expr.pi un (.pi (box (nilE Y)) Y)
private def ct := Expr.pi Y (.pi LL (.pi (box (consE Y (.bvar 1) (.bvar 0))) Y))
private theorem typedNil (s : Slots G) : Core.Check G.1 G.2 nalt nt := by
  exact lclose(3,fixedConst s.basis.unit rfl rfl rfl,lclose(4,tBox s (tNil s.basis (tY s.basis) rfl) rfl,
    tNil s.basis tA rfl))

private theorem typedCons (s : Slots G) : Core.Check G.1 G.2 calt ct := by
  have th : Core.Check G.1 G.2 hd Y := tvar
  have tt : Core.Check G.1 G.2 tl LL := tvar
  have tc : Core.Check G.1 G.2 consH LL := tCons s.basis (tY s.basis) th tt rfl rfl rfl
  have op : Core.Check G.1 G.2 (.const 367 [a]) (StringListFun.topType true) :=
    baseFull (.check_const _ _ 0 _ _ _ rfl s.append (by
      change LInstS (.pi (.sort (.succ a)) (.pi (Ls (.bvar 0)) (.pi (Ls (.bvar 1)) (Ls (.bvar 2))))) _ _
      unfold Ls Lc
      lvls) ⟨rfl,rfl⟩)
  have f := StringWitnessFlattenBelow.projChecked s.red s.prod
  have call := appCheckC (Γ := G) (A := Y) (B := Y) (ap(ap(op,tA),th)) f
    (fun _ => fromFm s.listElim s.listClass (z := tl) rfl) rfl (by decide) ⟨rfl,rfl⟩
  exact lclose(4,tY s.basis,lclose(5,tLL s.basis,lclose(7,tBox s tc rfl,call)))

private def matchAt (w a : Level) : Expr :=
  let li := Expr.const 200 [a]
  let nil := Expr.const 209 [a]
  let cons := Expr.const 210 [a]
  .pi (.sort (.succ a)) (.pi (.pi (.app li (.app li (.bvar 0))) (.sort w))
    (.pi (.app li (.app li (.bvar 1))) (.pi (.pi un (.app (.bvar 2) (.app nil (.app li (.bvar 3)))))
      (.pi (.pi (.app li (.bvar 3)) (.pi (.app li (.app li (.bvar 4)))
        (.app (.bvar 4) (apps cons [.app li (.bvar 5),.bvar 1,.bvar 0]))))
        (.app (.bvar 3) (.bvar 2))))))

private theorem matchLevels :
    LInstS StringWitnessFlattenMatch.type [a,lv] (matchAt lv a) := by
  change LInstS (matchAt (.param 1) (.param 0)) _ _
  unfold matchAt un apps
  lvls

theorem helperChecked (s : Slots G) : Core.Check G.1 G.2 helperValue helperType := by
  have mt : Core.Check G.1 G.2 (.const 393 [a,lv]) (matchAt lv a) :=
    baseFull (.check_const _ _ 0 _ _ _ rfl s.matcher matchLevels ⟨rfl,rfl⟩)
  have xf : Core.Check G.1 G.2 x LL := tvar
  have pf : Core.Check G.1 G.2 pkg (box x) := tvar
  have c0 : Core.DefEq G.1 G.2 nt (.pi un (.app Mf (nilE Y))) true :=
    piDefEq (d := 3) (by decide) (by decide) (by decide) (by decide) rfl rfl (toMf (nilE Y) rfl)
  have c1 : Core.DefEq G.1 G.2 ct (.pi Y (.pi LL (.app Mf (consE Y (.bvar 1) (.bvar 0))))) true :=
    piDefEq (d := 4) (by decide) (by decide) (by decide) (by decide) rfl rfl
      (piDefEq (d := 5) (by decide) (by decide) (by decide) (by decide) rfl rfl (toMf consH rfl))
  have p := ap(ap(ap(mt,tA),typeMf s),xf)
  have p₀ := appCheckC (Γ := G) p (typedNil s) (fun _ => c0) rfl (by decide) ⟨rfl,rfl⟩
  have p₁ := appCheckC (Γ := G) p₀ (typedCons s) (fun _ => c1) rfl (by decide) ⟨rfl,rfl⟩
  have q : Core.Check G.1 G.2 hval Y :=
    appCheckR (A := box x) (B := Y) p₁ (redMf x rfl) pf (fun q => (q rfl).elim) rfl (by decide) ⟨rfl,rfl⟩
  exact lclose(0,tT,lclose(1,tLL s.basis,lclose(2,tBox s xf rfl,q)))

theorem topFormed (s : TopSlots G) : HasSort G topType (.succ lv) :=
  ⟨_,pclose(0,tT,pclose(1,tLL s.basis,tY s.basis,.limax_same _),sortUp),.inl rfl⟩

theorem topChecked (s : TopSlots G) : ∃ t, Core.Check G.1 G.2 topValue t ∧ Converts G t topType := by
  have recCheck : Core.Check G.1 G.2 (.const 364 [lv,a]) StringListFun.brecTypeAt :=
    baseFull (.check_const _ _ 0 _ _ _ rfl s.brec StringListFun.brecLevels ⟨rfl,rfl⟩)
  have fn : Core.Check G.1 G.2 (.const 394 [a]) helperType :=
    baseFull (.check_const _ _ 0 _ _ _ rfl s.helper (by
      change LInstS (.pi T (.pi (Ls (Ls (.bvar 0))) (.pi
        (apps (.const 361 [lv,a]) [Ls (.bvar 1),.lam (Ls (Ls (.bvar 1))) (Ls (.bvar 2)),.bvar 0])
        (Ls (.bvar 2))))) _ _
      unfold T Ls Lc apps
      lvls) ⟨rfl,rfl⟩)
  have cv : Core.DefEq G.1 G.2
      (.pi LL (.pi (box (.bvar 0)) Y)) (.pi LL (.pi (box (.bvar 0)) (.app Fm (.bvar 1)))) true :=
    piDefEq (d := 1) (by decide) (by decide) (by decide) (by decide) rfl rfl
      (piDefEq (d := 2) (by decide) (by decide) (by decide) (by decide) rfl rfl
        (fmSymm s.listElim s.listClass (z := x) rfl))
  have xf : Core.Check G.1 G.2 x LL := tvar
  have pre := ap(ap(ap(recCheck,tY s.basis),tFm s.basis),xf)
  have body : Core.Check G.1 G.2 topBody (.app Fm x) :=
    appCheckC (Γ := G) (B := .app Fm x) pre (ap(fn,tA)) (fun _ => cv) rfl (by decide) ⟨rfl,rfl⟩
  have val := lclose(0,tT,lclose(1,tLL s.basis,body))
  exact ⟨_,val,.inr (piDefEq (d := 0) (mode := false) (by decide) (by decide) (by decide) (by decide) rfl rfl
    (piDefEq (d := 1) (by decide) (by decide) (by decide) (by decide) rfl rfl
      (fromFm s.listElim s.listClass (z := x) rfl)))⟩

theorem helperStep {auth : Point → Prop} (s : Slots G) (fresh : Fresh G 394) (matched : auth helper) :
    PointStep auth G helper (publishPoint G helper) := by
  refine .admit fresh matched ⟨rfl,rfl,by decide⟩ (.succ lv) (helperFormed s) ?_ (fun _ q => nomatch q)
  intro body h
  have eq : helperValue = body := Option.some.inj h
  subst body
  exact ⟨⟨rfl,rfl,by decide⟩,helperType,helperChecked s,.inl rfl⟩

theorem topStep {auth : Point → Prop} (s : TopSlots G) (fresh : Fresh G 395) (matched : auth topPoint) :
    PointStep auth G topPoint (publishPoint G topPoint) := by
  refine .admit fresh matched ⟨rfl,rfl,by decide⟩ (.succ lv) (topFormed s) ?_ (fun _ q => nomatch q)
  intro body h
  have eq : topValue = body := Option.some.inj h
  subst body
  obtain ⟨q,ck,conv⟩ := topChecked s
  exact ⟨⟨rfl,rfl,by decide⟩,q,ck,conv⟩

end
private def ref : Reserved.History := fun
  | 7 => some (.str .anonymous "PProd")
  | 22 => some (.str .anonymous "Unit")
  | 200 => some ConLeche.listName
  | 209 => some ConLeche.listNilName
  | 210 => some ConLeche.listConsName
  | 361 => some (ConLeche.listName.str "below")
  | 364 => some (ConLeche.listName.str "brecOn")
  | 367 => some (ConLeche.listName.str "append")
  | 393 => some StringWitnessFlattenMatch.name
  | 394 => some helperName
  | _ => none

theorem matched : Reserved.pointMatches ref helper = true ∧ Reserved.pointMatches ref topPoint = true := by decide
end VLean.TermAdmission.StringWitnessFlatten
