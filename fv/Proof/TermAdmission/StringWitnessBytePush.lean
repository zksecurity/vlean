/- Exact ByteArray.push over its exported matcher and Array.push. -/
import Proof.TermAdmission.StringWitnessByteCases
import Proof.TermAdmission.StringWitnessEncode

set_option autoImplicit false
set_option linter.unusedSimpArgs false
namespace VLean.TermAdmission.StringWitnessBytePush
open Core Core.Admission Core.Families Core.Families.Example
open Core.Recursive (baseFull)
open Core.Families.Example.Natural (L)
open NatAddWitnessCases (fixedConst)
open NatAddWitnessCases.MatchOne (appCheckC piDefEq)
open NatWitnessBitwise (lamBind)
open StringWitnessArrayEmpty (BA AT arrayFormer)
open StringWitnessUtf8Char (B)
open StringWitnessByteCases (mk tBA tB tAT mmTy altTy matchType)

private def w := Level.param 0
private abbrev TL : Expr := .sort L
def type : Expr := .pi BA (.pi B BA)
def motive : Expr := .lam BA (.lam B BA)
def branchBody (a x : Expr) := mk (apps (.const 383 [.zero]) [B,a,x])
def branch : Expr := .lam AT (.lam B (branchBody (.bvar 1) (.bvar 0)))
def value : Expr := .lam BA (.lam B (apps (.const 385 [L]) [motive,.bvar 1,.bvar 0,branch]))
def name : ConLeche.Name := (ConLeche.Name.str .anonymous "ByteArray").str "push"
def point : Point := ⟨386,name,0,type,.definition value⟩

structure Slots (G : Context) : Prop where
  basis : StringWitnessByteCases.Slots G
  matcher : G.1.constType 385 1 (matchType w) 0
  insert : G.1.constType 383 1 StringWitnessArrayPush.pushType 0
  plain : G.1.natOpClass 203 = 0
  nonelim : G.1.eliminator 203 = false

private def a := Expr.fvar 2 AT
private def x := Expr.fvar 3 B
private def b := Expr.fvar 0 BA
private def y := Expr.fvar 1 B

local macro "lv" : tactic => `(tactic|
  (repeat' first
  | exact .linsts_skip _ _ rfl rfl
  | exact .lget_last [] _ _ rfl
  | apply LInstS.linsts_pi <;> try rfl
  | apply LInstS.linsts_const <;> try rfl
  | apply LInstS.linsts_sort <;> try rfl
  | apply LInstS.linsts_app <;> try rfl
  | refine LInstAS.linstas_snoc [] [] _ _ _ (.linstas_nil _) ?_
  | apply LInstLS.linstls_succ
  | apply LInstLS.linstls_param))
local macro "ap" "(" f:term "," a:term ")" : term => `(appCheck $f $a rfl (by decide) ⟨rfl,rfl⟩)
local macro "tvar" : term => `(baseFull (.check_fvar _ _ ⟨rfl,rfl⟩))
local macro "lclose" "(" d:term "," a:term "," b:term ")" : term => `(
  lamBind (d := $d) $a $b (by decide) ⟨rfl,rfl⟩
    (by simp [agrees,Example.bind,Example.plug,BA,AT,B,Expr.lbr,mk,motive,a,b,x,y,apps]) (by decide) rfl)

theorem typeFormed {G : Context} (s : Slots G) : HasSort G type L :=
  ⟨_,piCheck (Γ := G) (A := BA) (B := .pi B BA) (tBA s.basis)
    (piCheck (Γ := G) (A := B) (B := BA) (tB s.basis) (tBA s.basis) (.limax_same _) rfl)
    (.limax_same _) rfl,.inl rfl⟩

theorem typeBranch {G : Context} (s : Slots G) : Core.Check G.1 G.2 branch (.pi AT (.pi B BA)) := by
  have tc : Core.Check G.1 G.2 (.const 383 [.zero]) (.pi TL (.pi (.app (.const 281 [.zero]) (.bvar 0))
        (.pi (.bvar 1) (.app (.const 281 [.zero]) (.bvar 2))))) :=
    baseFull (.check_const _ _ 0 _ _ _ rfl s.insert (by
      change LInstS (.pi (.sort (.succ w)) (.pi (.app (.const 281 [w]) (.bvar 0))
        (.pi (.bvar 1) (.app (.const 281 [w]) (.bvar 2))))) _ _
      lv) ⟨rfl,rfl⟩)
  have ta : Core.Check G.1 G.2 a AT := tvar
  have tx : Core.Check G.1 G.2 x B := tvar
  have typed : Core.Check G.1 G.2 (branchBody a x) BA :=
    ap(fixedConst s.basis.ctor rfl rfl rfl,ap(ap(ap(tc,tB s.basis),ta),tx))
  exact lclose(2,tAT s.basis,lclose(3,tB s.basis,typed))

private theorem typeMotive {G : Context} (s : Slots G) :
    Core.Check G.1 G.2 motive (mmTy L) :=
  lclose(0,tBA s.basis,lclose(1,tB s.basis,tBA s.basis))

private theorem shapeBA {G : Context} (s : Slots G) : Shape G.1 BA :=
  .shape_const _ 203 [] [] (.spine_head _ (fun _ _ h => nomatch h)) s.nonelim
    (fun no _ => (no s.plain).elim) (fun _ => by decide)

private theorem fromMot {G : Context} (s : Slots G) {b x : Expr} (cb : b.lbr = 0) (cx : x.lbr = 0) :
    Core.DefEq G.1 G.2 (apps motive [b,x]) BA true := by
  have red : Core.Red G.1 G.2 (apps motive [b,x]) BA :=
    NatDivMatch.redMot2 (by simp [motive,apps,BA,B,Recursive.betaChain,Recursive.betaStep,Recursive.openOne,Expr.lbr,cb,cx]) rfl
  exact baseFull (.defeq_red _ _ _ true true false red (fun h => nomatch h) (fun _ => rfl)
    (fun _ => shapeBA s) ⟨by simp [Expr.lbr,motive,apps,BA,B,cb,cx],rfl,.inr rfl⟩)

private theorem toMot {G : Context} (s : Slots G) {b x : Expr} (cb : b.lbr = 0) (cx : x.lbr = 0) :
    Core.DefEq G.1 G.2 BA (apps motive [b,x]) true :=
  baseFull (.defeq_symm _ _ true true (fromMot s cb cx)
    ⟨rfl,by simp [Expr.lbr,motive,apps,BA,B,cb,cx],.inr rfl⟩)

theorem checked {G : Context} (s : Slots G) :
    ∃ t, Core.Check G.1 G.2 value t ∧ Converts G t type := by
  have tc : Core.Check G.1 G.2 (.const 385 [L]) (matchType L) :=
    baseFull (.check_const _ _ 0 _ _ _ rfl s.matcher (by
      unfold matchType mmTy altTy mk BA AT B w apps
      lv) ⟨rfl,rfl⟩)
  have tb : Core.Check G.1 G.2 b BA := tvar
  have ty : Core.Check G.1 G.2 y B := tvar
  have conv : Core.DefEq G.1 G.2 (.pi AT (.pi B BA)) (altTy motive) true :=
    piDefEq (d := 2) (by decide) (by decide) (by decide) (by decide) rfl rfl
      (piDefEq (d := 3) (by decide) (by decide) (by decide) (by decide) rfl rfl
        (toMot s (b := mk a) (x := x) rfl rfl))
  have app : Core.Check G.1 G.2 (apps (.const 385 [L]) [motive,b,y,branch]) (apps motive [b,y]) :=
    appCheckC (Γ := G) (B := apps motive [b,y]) (ap(ap(ap(tc,typeMotive s),tb),ty)) (typeBranch s)
      (fun _ => conv) rfl (by decide) ⟨rfl,rfl⟩
  have vals := lclose(0,tBA s.basis,lclose(1,tB s.basis,app))
  exact ⟨_,vals,.inr (piDefEq (d := 0) (mode := false) (by decide) (by decide) (by decide) (by decide) rfl rfl
    (piDefEq (d := 1) (by decide) (by decide) (by decide) (by decide) rfl rfl (fromMot s (b := b) (x := y) rfl rfl)))⟩

theorem step {G : Context} {auth : Point → Prop} (s : Slots G) (f : Fresh G 386) (h : auth point) :
    PointStep auth G point (publishPoint G point) := by
  refine .admit f h ⟨rfl,rfl,by decide⟩ L (typeFormed s) ?_ (fun _ h => nomatch h)
  intro body h
  have eq : value = body := Option.some.inj h
  subst body
  obtain ⟨t,c,cv⟩ := checked s
  exact ⟨⟨rfl,rfl,by decide⟩,t,c,cv⟩

private def ref : Reserved.History := fun i =>
  let A := ConLeche.Name.str .anonymous
  match i with
  | 203 => some (A "ByteArray")
  | 281 => some (A "Array")
  | 284 => some (A "UInt8")
  | 287 => some ((A "ByteArray").str "mk")
  | 383 => some StringWitnessArrayPush.pushName
  | 385 => some StringWitnessByteCases.matchName
  | _ => none

theorem matched : Reserved.pointMatches ref point = true := by decide

end VLean.TermAdmission.StringWitnessBytePush
