/- Exact List.toByteArray fold and its exported bottom-up worker. -/
import Proof.TermAdmission.StringWitnessByteBelow
import Proof.TermAdmission.StringWitnessListFun

set_option autoImplicit false
set_option linter.unusedSimpArgs false
namespace VLean.TermAdmission.StringWitnessByteLoop
open Core Core.Admission Core.Families Core.Families.Example
open Core.Recursive (baseFull)
open Core.Families.Example.Natural (L)
open NatAddWitness.PUnitBlock (piAt)
open NatAddWitnessCases (fixedConst)
open NatAddWitnessCases.MatchOne (appCheckC piDefEq)
open NatWitnessBitwise (lamBind)
open StringListFun (appCheckR)
open StringWitnessByteBelow (bel Fm hd tl consH)
open StringWitnessArrayEmpty (BA)
open StringWitnessUtf8Char (B LB nil cons)
open StringWitnessByteLoopMatch (tB tBA tLB tNil owner minor0 minor1)

private abbrev TL : Expr := .sort L
def box (x : Expr) := bel Fm x
def Mf : Expr := .lam LB (.lam BA (.pi (box (.bvar 1)) BA))
def alt0 : Expr := .lam BA (.lam (box nil) (.bvar 1))
def next (a h : Expr) := apps (.const 386 []) [a,h]
def alt1 : Expr := .lam B (.lam LB (.lam BA (.lam (box (cons (.bvar 2) (.bvar 1)))
  (.app (.proj 7 0 (.bvar 0)) (next (.bvar 1) (.bvar 3))))))
def helperType : Expr := .pi LB (.pi (box (.bvar 0)) (.pi BA BA))
def helperValue : Expr := .lam LB (.lam (box (.bvar 0)) (.lam BA
  (apps (.const 389 [L]) [Mf,.bvar 2,.bvar 0,alt0,alt1,.bvar 1])))
def helperName : ConLeche.Name := (owner.str "loop").str "_f"
def helper : Point := ⟨390,helperName,0,helperType,.definition helperValue⟩
def loopType : Expr := .pi LB (.pi BA BA)
def loopValue : Expr := .lam LB (.lam BA (apps (.const 364 [L,.zero]) [B,Fm,.bvar 1,.const 390 [],.bvar 0]))
def loopName : ConLeche.Name := owner.str "loop"
def loopPoint : Point := ⟨391,loopName,0,loopType,.definition loopValue⟩
def topType : Expr := .pi LB BA
def topValue : Expr := .lam LB (apps (.const 391 []) [.bvar 0,.const 388 []])
def topPoint : Point := ⟨392,owner,0,topType,.definition topValue⟩

structure Slots (G : Context) : Prop where
  basis : StringWitnessByteLoopMatch.Slots G
  red : StringWitnessListBelowReduction.Slots G
  product : StringListBelowAt.ProdSlots G
  matcher : G.1.constType 389 1 (StringWitnessByteLoopMatch.type (.param 0)) 0
  insert : G.1.constType 386 0 StringWitnessBytePush.type 0

private def x := Expr.fvar 0 LB
private def pack := Expr.fvar 1 (box x)
private def y := Expr.fvar 2 BA
private def acc := Expr.fvar 6 BA

local macro "lv" : tactic => `(tactic|
  (repeat' first
  | exact .linsts_skip _ _ rfl rfl
  | exact .lget_last [] _ _ rfl
  | exact .lget_last [_] _ _ rfl
  | exact .lget_prev [_] _ _ _ (by decide) (.lget_last [] _ _ rfl)
  | apply LInstS.linsts_pi <;> try rfl
  | apply LInstS.linsts_const <;> try rfl
  | apply LInstS.linsts_sort <;> try rfl
  | apply LInstS.linsts_app <;> try rfl
  | refine LInstAS.linstas_snoc [] [] _ _ _ (.linstas_nil _) ?_
  | refine LInstAS.linstas_snoc [_] [_] _ _ _ ?_ ?_
  | apply LInstLS.linstls_succ
  | apply LInstLS.linstls_param))
local macro "ap" "(" f:term "," a:term ")" : term => `(appCheck $f $a rfl (by decide) ⟨rfl,rfl⟩)
local macro "tvar" : term => `(baseFull (.check_fvar _ _ ⟨rfl,rfl⟩))
local macro "pclose" "(" d:term "," a:term "," b:term ")" : term => `(
  piAt (d := $d) $a $b (.limax_same _) (by decide) (by decide) rfl (by decide))
local macro "lclose" "(" d:term "," a:term "," b:term ")" : term => `(
  lamBind (d := $d) $a $b (by decide) ⟨rfl,rfl⟩
    (by first | exact trivial | simp [agrees,Example.bind,Example.plug,Expr.lbr,
      BA,B,LB,box,Fm,bel,StringWitnessByteBelow.a,StringWitnessByteBelow.lv,
      StringWitnessByteBelow.As,StringWitnessByteBelow.Ls,x,y,acc,hd,tl,consH,
      minor0,minor1,Mf,cons,nil,apps,StringWitnessByteBelow.consE]) (by decide) rfl)

section
variable {G : Context}

theorem tFm (s : StringWitnessByteLoopMatch.Slots G) :
    Core.Check G.1 G.2 Fm (.pi LB TL) := by
  have p := piCheck (Γ := G) (A := BA) (B := BA) (tBA s) (tBA s) (.limax_same _) rfl
  exact lclose(0,tLB s,p)

def belowType (m a : Level) : Expr :=
  .pi (.sort (.succ a)) (.pi (.pi (.app (.const 200 [a]) (.bvar 0)) (.sort m))
    (.pi (.app (.const 200 [a]) (.bvar 1)) (.sort (.max (.succ a) m))))
private def belowTypeAt : Expr :=
  .pi TL (.pi (.pi (.app (.const 200 [.zero]) (.bvar 0)) TL)
    (.pi (.app (.const 200 [.zero]) (.bvar 1)) TL))
private theorem belowLevels : LInstS StringWitnessListBelow.declaredType [L,.zero] belowTypeAt := by
  change LInstS (belowType (.param 0) (.param 1)) _ _
  unfold belowType belowTypeAt
  repeat' first
  | exact .linsts_skip _ _ rfl rfl
  | exact .lget_last [L] _ _ rfl
  | exact .lget_prev [L] _ _ _ (by decide) (.lget_last [] _ _ rfl)
  | apply LInstS.linsts_pi <;> try rfl
  | apply LInstS.linsts_const <;> try rfl
  | apply LInstS.linsts_sort <;> try rfl
  | apply LInstS.linsts_app <;> try rfl
  | refine LInstAS.linstas_snoc [] [] _ _ _ (.linstas_nil _) ?_
  | apply LInstLS.linstls_succ
  | refine LInstLS.linstls_max _ _ _ _ _ _ (by decide) ?_ ?_ (.lmax_same _)
  | apply LInstLS.linstls_param

theorem typeBox (s : Slots G) {z : Expr} (cz : Core.Check G.1 G.2 z LB) (cl : z.lbr = 0) :
    Core.Check G.1 G.2 (box z) TL := by
  have c : Core.Check G.1 G.2 (.const 361 [L,.zero]) belowTypeAt :=
    baseFull (.check_const _ _ 0 _ _ _ rfl s.red.declType belowLevels ⟨rfl,rfl⟩)
  exact appCheck (Γ := G) (B := TL) (ap(ap(c,tB s.basis),tFm s.basis)) cz cl (by decide)
    ⟨by simp [Expr.lbr,cl,BA,B,LB,Fm,StringWitnessByteBelow.Ls,StringWitnessByteBelow.As,StringWitnessByteBelow.a],rfl⟩

private theorem typeMf (s : Slots G) : Core.Check G.1 G.2 Mf (StringWitnessByteLoopMatch.motType L) := by
  have f : Core.Check G.1 G.2 x LB := tvar
  have p := piCheck (Γ := G) (B := BA) (typeBox s f rfl) (tBA s.basis) (.limax_same _) rfl
  exact lclose(0,tLB s.basis,lclose(1,tBA s.basis,p))

theorem redFm {x : Expr} (lx : x.lbr = 0) :
    Core.Red G.1 G.2 (.app Fm x) (.pi BA BA) :=
  Recursive.beta lx (a := LB) (b := .pi BA BA) (by decide)
    ⟨by simp [Expr.lbr,Fm,LB,B,BA,StringWitnessByteBelow.Ls,StringWitnessByteBelow.As,
      StringWitnessByteBelow.a,lx],rfl⟩

private theorem redMf (x y : Expr) (lx : x.lbr = 0) (ly : y.lbr = 0) :
    Core.Red G.1 G.2 (apps Mf [x,y]) (.pi (box x) BA) := by
  have ox := NatAddGo.openClosed y lx 0
  have b1 : Core.Red G.1 G.2 (.app Mf x) (.lam BA (.pi (box x) BA)) :=
    Recursive.beta lx (a := LB) (b := .lam BA (.pi (box (.bvar 1)) BA)) (by decide)
      ⟨by simp [Expr.lbr,Mf,Fm,box,bel,LB,B,BA,apps,StringWitnessByteBelow.Ls,
          StringWitnessByteBelow.As,StringWitnessByteBelow.a,lx],
        by simp [Recursive.openOne,Expr.lbr,box,bel,Fm,LB,B,BA,apps,StringWitnessByteBelow.Ls,
          StringWitnessByteBelow.As,StringWitnessByteBelow.a,lx]⟩
  have b2 : Core.Red G.1 G.2 (.app (.lam BA (.pi (box x) BA)) y) (.pi (box x) BA) := by
    have h := Recursive.beta (s := G.1) (ds := G.2) ly (a := BA) (b := .pi (box x) BA)
      (by simp [Expr.lbr,box,bel,Fm,LB,B,BA,apps,StringWitnessByteBelow.Ls,
        StringWitnessByteBelow.As,StringWitnessByteBelow.a,lx])
      ⟨by simp [Expr.lbr,box,bel,Fm,LB,B,BA,apps,StringWitnessByteBelow.Ls,
          StringWitnessByteBelow.As,StringWitnessByteBelow.a,lx,ly],
        by simp [Recursive.openOne,Expr.lbr,box,bel,Fm,LB,B,BA,apps,StringWitnessByteBelow.Ls,
          StringWitnessByteBelow.As,StringWitnessByteBelow.a,lx,ly,ox]⟩
    simpa [Recursive.openOne,box,bel,Fm,LB,B,BA,apps,StringWitnessByteBelow.Ls,
      StringWitnessByteBelow.As,StringWitnessByteBelow.a,ox] using h
  exact baseFull (.red_trans _ _ _ (baseFull (.red_app _ _ y b1
    ⟨by simp [Expr.lbr,Mf,box,bel,Fm,LB,B,BA,apps,StringWitnessByteBelow.Ls,
        StringWitnessByteBelow.As,StringWitnessByteBelow.a,lx,ly],
      by simp [Expr.lbr,box,bel,Fm,LB,B,BA,apps,StringWitnessByteBelow.Ls,
        StringWitnessByteBelow.As,StringWitnessByteBelow.a,lx,ly]⟩))
    b2 ⟨by simp [Expr.lbr,Mf,box,bel,Fm,LB,B,BA,apps,StringWitnessByteBelow.Ls,
        StringWitnessByteBelow.As,StringWitnessByteBelow.a,lx,ly],
      by simp [Expr.lbr,box,bel,Fm,LB,B,BA,apps,StringWitnessByteBelow.Ls,
        StringWitnessByteBelow.As,StringWitnessByteBelow.a,lx]⟩)

private theorem symmPi {e a b : Expr} (r : Core.Red G.1 G.2 e (.pi a b))
    (ce : e.lbr = 0) (cp : (Expr.pi a b).lbr = 0) : Core.DefEq G.1 G.2 (.pi a b) e true :=
  baseFull (.defeq_symm _ _ true true
    (baseFull (.defeq_red _ _ _ true true false r (fun h => nomatch h) (fun _ => rfl)
      (fun _ => .shape_other _ _ [] (.spine_head _ (fun _ _ h => nomatch h)) trivial)
      ⟨ce,cp,.inr rfl⟩)) ⟨cp,ce,.inr rfl⟩)

private theorem toMf {x y : Expr} (lx : x.lbr = 0) (ly : y.lbr = 0) :
    Core.DefEq G.1 G.2 (.pi (box x) BA) (apps Mf [x,y]) true :=
  symmPi (redMf x y lx ly)
    (by simp [Expr.lbr,Mf,box,bel,Fm,LB,B,BA,apps,StringWitnessByteBelow.Ls,
      StringWitnessByteBelow.As,StringWitnessByteBelow.a,lx,ly])
    (by simp [Expr.lbr,box,bel,Fm,LB,B,BA,apps,StringWitnessByteBelow.Ls,
      StringWitnessByteBelow.As,StringWitnessByteBelow.a,lx])

private def t0 := Expr.pi BA (.pi (box nil) BA)
private def t1 := Expr.pi B (.pi LB (.pi BA (.pi (box (cons (.bvar 2) (.bvar 1))) BA)))

theorem typed0 (s : Slots G) : Core.Check G.1 G.2 alt0 t0 := by
  have f : Core.Check G.1 G.2 (.fvar 3 BA) BA := tvar
  exact lclose(3,tBA s.basis,lclose(4,typeBox s (tNil s.basis) rfl,f))

theorem typed1 (s : Slots G) : Core.Check G.1 G.2 alt1 t1 := by
  have hdTy : Core.Check G.1 G.2 hd B := tvar
  have tlTy : Core.Check G.1 G.2 tl LB := tvar
  have ta : Core.Check G.1 G.2 acc BA := tvar
  have h : Core.Check G.1 G.2 consH LB := by
    apply StringWitnessByteLoopMatch.tConsAt s.basis hdTy tlTy rfl rfl
  have call := ap(ap(fixedConst s.insert rfl rfl rfl,ta),hdTy)
  have st := StringWitnessByteBelow.projChecked s.red s.product
  have val := appCheckR (A := BA) (B := BA) st (redFm (x := tl) rfl) call
    (fun q => (q rfl).elim) rfl (by decide) ⟨rfl,rfl⟩
  exact lclose(4,tB s.basis,lclose(5,tLB s.basis,lclose(6,tBA s.basis,lclose(7,typeBox s h rfl,val))))

theorem helperFormed (s : Slots G) : HasSort G helperType L := by
  have f : Core.Check G.1 G.2 x LB := tvar
  have r := piCheck (Γ := G) (A := BA) (B := BA) (tBA s.basis) (tBA s.basis) (.limax_same _) rfl
  exact ⟨_,pclose(0,tLB s.basis,pclose(1,typeBox s f rfl,r)),.inl rfl⟩

theorem helperChecked (s : Slots G) : Core.Check G.1 G.2 helperValue helperType := by
  have c : Core.Check G.1 G.2 (.const 389 [L]) (StringWitnessByteLoopMatch.type L) :=
    baseFull (.check_const _ _ 0 _ _ _ rfl s.matcher (by
      unfold StringWitnessByteLoopMatch.type StringWitnessByteLoopMatch.motType minor0 minor1 cons nil LB B BA apps
      lv) ⟨rfl,rfl⟩)
  have tx : Core.Check G.1 G.2 x LB := tvar
  have ty : Core.Check G.1 G.2 y BA := tvar
  have tp : Core.Check G.1 G.2 pack (box x) := tvar
  have cv₀ : Core.DefEq G.1 G.2 t0 (minor0 Mf) true :=
    piDefEq (d := 3) (by decide) (by decide) (by decide) (by decide) rfl rfl (toMf (x := nil) (y := .fvar 3 BA) rfl rfl)
  have cv₁ : Core.DefEq G.1 G.2 t1 (minor1 Mf) true :=
    piDefEq (d := 4) (by decide) (by decide) (by decide) (by decide) rfl rfl
      (piDefEq (d := 5) (by decide) (by decide) (by decide) (by decide) rfl rfl
        (piDefEq (d := 6) (by decide) (by decide) (by decide) (by decide) rfl rfl
          (toMf (x := consH) (y := acc) rfl rfl)))
  have i₁ := appCheckC (Γ := G) (A := minor0 Mf) (A' := t0) (ap(ap(ap(c,typeMf s),tx),ty))
    (typed0 s) (fun _ => cv₀) rfl (by decide) ⟨rfl,rfl⟩
  have i₂ := appCheckC (Γ := G) (A := minor1 Mf) (A' := t1) i₁
    (typed1 s) (fun _ => cv₁) rfl (by decide) ⟨rfl,rfl⟩
  have r : Core.Check G.1 G.2 (apps (.const 389 [L]) [Mf,x,y,alt0,alt1,pack]) BA :=
    appCheckR (A := box x) (B := BA) i₂ (redMf x y rfl rfl) tp (fun q => (q rfl).elim)
      rfl (by decide) ⟨rfl,rfl⟩
  exact lclose(0,tLB s.basis,lclose(1,typeBox s tx rfl,lclose(2,tBA s.basis,r)))

structure LoopSlots (G : Context) : Prop where
  basis : StringWitnessByteLoopMatch.Slots G
  brec : G.1.constType 364 2 StringWitnessListBrecOn.brecType 0
  funC : G.1.constType 390 0 helperType 0

def brecTyAt (w u : Level) : Expr :=
  let li := Expr.const 200 [u]
  let bel := Expr.const 361 [w,u]
  .pi (.sort (.succ u)) (.pi (.pi (.app li (.bvar 0)) (.sort w))
    (.pi (.app li (.bvar 1)) (.pi
      (.pi (.app li (.bvar 2)) (.pi (apps bel [.bvar 3,.bvar 2,.bvar 0]) (.app (.bvar 3) (.bvar 1))))
      (.app (.bvar 2) (.bvar 1)))))

private theorem brecLevels :
    LInstS StringWitnessListBrecOn.brecType [L,.zero] (brecTyAt L .zero) := by
  change LInstS (brecTyAt (.param 0) (.param 1)) _ _
  unfold brecTyAt apps
  lv

private theorem toFm {z : Expr} (cz : z.lbr = 0) : Core.DefEq G.1 G.2 (.pi BA BA) (.app Fm z) true :=
  symmPi (redFm cz)
    (by simp [Expr.lbr,Fm,LB,B,BA,StringWitnessByteBelow.Ls,StringWitnessByteBelow.As,
      StringWitnessByteBelow.a,cz]) rfl

theorem loopFormed (s : StringWitnessByteLoopMatch.Slots G) : HasSort G loopType L :=
  ⟨_,piCheck (Γ := G) (A := LB) (B := .pi BA BA) (tLB s)
    (piCheck (Γ := G) (A := BA) (B := BA) (tBA s) (tBA s) (.limax_same _) rfl)
    (.limax_same _) rfl,.inl rfl⟩

theorem loopChecked (s : LoopSlots G) : Core.Check G.1 G.2 loopValue loopType := by
  have bt : Core.Check G.1 G.2 (.const 364 [L,.zero]) (brecTyAt L .zero) :=
    baseFull (.check_const _ _ 0 _ _ _ rfl s.brec brecLevels ⟨rfl,rfl⟩)
  have tx : Core.Check G.1 G.2 x LB := tvar
  have ty : Core.Check G.1 G.2 (.fvar 1 BA) BA := tvar
  have cv : Core.DefEq G.1 G.2 helperType
      (.pi LB (.pi (box (.bvar 0)) (.app Fm (.bvar 1)))) true :=
    piDefEq (d := 0) (by decide) (by decide) (by decide) (by decide) rfl rfl
      (piDefEq (d := 1) (by decide) (by decide) (by decide) (by decide) rfl rfl (toFm (z := x) rfl))
  have b := ap(ap(ap(bt,tB s.basis),tFm s.basis),tx)
  have out := appCheckC (Γ := G) (B := .app Fm x) b (fixedConst s.funC rfl rfl rfl)
    (fun _ => cv) rfl (by decide) ⟨rfl,rfl⟩
  have q := appCheckR (A := BA) (B := BA) out (redFm (x := x) rfl) ty
    (fun h => (h rfl).elim) rfl (by decide) ⟨rfl,rfl⟩
  exact lclose(0,tLB s.basis,lclose(1,tBA s.basis,q))

theorem topFormed (s : StringWitnessByteLoopMatch.Slots G) : HasSort G topType L :=
  ⟨_,piCheck (Γ := G) (A := LB) (B := BA) (tLB s) (tBA s) (.limax_same _) rfl,.inl rfl⟩

theorem topChecked (s : StringWitnessByteLoopMatch.Slots G)
    (loop : G.1.constType 391 0 loopType 0) (empty : G.1.constType 388 0 BA 0) :
    Core.Check G.1 G.2 topValue topType := by
  have tx : Core.Check G.1 G.2 x LB := tvar
  have out := ap(ap(fixedConst loop rfl rfl rfl,tx),fixedConst empty rfl rfl rfl)
  exact lclose(0,tLB s,out)

local macro "admitExact" "(" formed:term "," checked:term "," fresh:term "," matched:term "," value:term ")" : tactic =>
  `(tactic| (refine .admit $fresh $matched ⟨rfl,rfl,by decide⟩ L $formed ?_ (fun _ h => nomatch h)
             intro body h
             have eq : $value = body := Option.some.inj h
             subst body
             exact ⟨⟨rfl,rfl,by decide⟩,_,$checked,.inl rfl⟩))

theorem helperStep {auth : Point → Prop} (s : Slots G) (f : Fresh G 390) (h : auth helper) :
    PointStep auth G helper (publishPoint G helper) := by
  admitExact(helperFormed s,helperChecked s,f,h,helperValue)

theorem loopStep {auth : Point → Prop} (s : LoopSlots G) (f : Fresh G 391) (h : auth loopPoint) :
    PointStep auth G loopPoint (publishPoint G loopPoint) := by
  admitExact(loopFormed s.basis,loopChecked s,f,h,loopValue)

theorem topStep {auth : Point → Prop} (s : StringWitnessByteLoopMatch.Slots G)
    (loop : G.1.constType 391 0 loopType 0) (empty : G.1.constType 388 0 BA 0)
    (f : Fresh G 392) (h : auth topPoint) : PointStep auth G topPoint (publishPoint G topPoint) := by
  admitExact(topFormed s,topChecked s loop empty,f,h,topValue)

end

private def ref : Reserved.History := fun
  | 7 => some (.str .anonymous "PProd")
  | 200 => some ConLeche.listName
  | 203 => some (.str .anonymous "ByteArray")
  | 209 => some ConLeche.listNilName
  | 210 => some ConLeche.listConsName
  | 284 => some (.str .anonymous "UInt8")
  | 361 => some (ConLeche.listName.str "below")
  | 364 => some (ConLeche.listName.str "brecOn")
  | 386 => some StringWitnessBytePush.name
  | 388 => some StringWitnessArrayEmpty.byteEmptyName
  | 389 => some StringWitnessByteLoopMatch.name
  | 390 => some helperName
  | 391 => some loopName
  | _ => none

theorem matched : Reserved.pointMatches ref helper = true ∧ Reserved.pointMatches ref loopPoint = true ∧
    Reserved.pointMatches ref topPoint = true := by decide

end VLean.TermAdmission.StringWitnessByteLoop
