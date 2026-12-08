/- Exact List.flatMap, the composition of the exported map and flatten. -/
import Proof.TermAdmission.StringWitnessEncode

set_option autoImplicit false
set_option linter.unusedSimpArgs false
namespace VLean.TermAdmission.StringWitnessFlatMap
open Core Core.Admission Core.Families Core.Families.Example
open Core.Recursive (baseFull)
open NatAddWitness.PUnitBlock (piAt)
open NatWitnessBitwise (lamBind)
open StringWitnessEncode (flatMapType)

private abbrev u : Level := .param 0
private abbrev v : Level := .param 1
private abbrev S := Level.succ
private abbrev U : Expr := .sort (S u)
private abbrev V : Expr := .sort (S v)
private def L (u : Level) (e : Expr) := Expr.app (.const 200 [u]) e
private def A := Expr.fvar 0 U
private def B := Expr.fvar 1 V
private def ftype := Expr.pi A (L v B)
private def f := Expr.fvar 2 ftype
private def as := Expr.fvar 3 (L u A)

def mapType : Expr := .pi U (.pi V (.pi (.pi (.bvar 1) (.bvar 1))
  (.pi (L u (.bvar 2)) (L v (.bvar 2)))))
def flattenType : Expr := .pi U (.pi (L u (L u (.bvar 0))) (L u (.bvar 1)))
def flattenAt : Expr := .pi V (.pi (L v (L v (.bvar 0))) (L v (.bvar 1)))
def selected (a b f xs : Expr) :=
  apps (.const 395 [v]) [b,apps (.const 400 [u,v]) [a,L v b,f,xs]]
def value : Expr := .lam U (.lam V (.lam (.pi (.bvar 1) (L v (.bvar 1)))
  (.lam (L u (.bvar 2)) (selected (.bvar 3) (.bvar 2) (.bvar 1) (.bvar 0)))))
def name : ConLeche.Name := ConLeche.listName.str "flatMap"
def point : Point := ⟨399,name,2,flatMapType,.definition value⟩

structure Slots (G : Context) : Prop where
  list : G.1.constType 200 1 ListStringSlots.formerType 0
  map : G.1.constType 400 2 mapType 0
  flatten : G.1.constType 395 1 flattenType 0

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
local macro "pclose" "(" d:term "," a:term "," b:term "," lev:term ")" : term => `(
  piAt (d := $d) $a $b $lev (by decide) (by decide) rfl (by decide))
local macro "lclose" "(" d:term "," a:term "," b:term ")" : term => `(
  lamBind (d := $d) $a $b (by decide) ⟨rfl,rfl⟩
    (by first | exact trivial | simp [agrees,Example.bind,Example.plug,Expr.lbr,
      A,B,f,as,U,V,L,ftype,apps]) (by decide) rfl)

section
variable {G : Context}

private theorem tU : Core.Check G.1 G.2 U (.sort (S (S u))) := baseFull (.check_sort _ ⟨rfl,rfl⟩)
private theorem tV : Core.Check G.1 G.2 V (.sort (S (S v))) := baseFull (.check_sort _ ⟨rfl,rfl⟩)
private theorem aSort : Core.Check G.1 G.2 A U := tvar
private theorem bSort : Core.Check G.1 G.2 B V := tvar

private theorem listUA (s : Slots G) : Core.Check G.1 G.2 (L u A) U := by
  have c : Core.Check G.1 G.2 (.const 200 [u]) (.pi U U) :=
    baseFull (.check_const _ _ 0 _ _ _ rfl s.list (by unfold ListStringSlots.formerType ListStringSlots.v; lv) ⟨rfl,rfl⟩)
  exact ap(c,aSort)

private theorem listVB (s : Slots G) : Core.Check G.1 G.2 (L v B) V := by
  have c : Core.Check G.1 G.2 (.const 200 [v]) (.pi V V) :=
    baseFull (.check_const _ _ 0 _ _ _ rfl s.list (by unfold ListStringSlots.formerType ListStringSlots.v; lv) ⟨rfl,rfl⟩)
  exact ap(c,bSort)

private abbrev W := Level.max (S u) (S v)
private abbrev VV := Level.max (S (S v)) W
private abbrev UU := Level.max (S (S u)) VV

private theorem imF : LIMaxS (S u) (S v) W := by familyImaxFact
private theorem imAbs : LIMaxS W W W := .limax_same _
private theorem imV : LIMaxS (S (S v)) W VV := by familyImaxFact
private theorem imU : LIMaxS (S (S u)) VV UU := by familyImaxFact

private theorem formF (s : Slots G) : Core.Check G.1 G.2 ftype (.sort W) :=
  piCheck (Γ := G) (A := A) (B := L v B) aSort (listVB s) imF rfl

theorem formed (s : Slots G) : HasSort G flatMapType UU := by
  have r₃ := pclose(3,listUA s,listVB s,imF)
  have r₂ := pclose(2,formF s,r₃,imAbs)
  have r₁ := pclose(1,tV,r₂,imV)
  exact ⟨_,pclose(0,tU,r₁,imU),.inl rfl⟩

theorem checked (s : Slots G) : Core.Check G.1 G.2 value flatMapType := by
  have cm : Core.Check G.1 G.2 (.const 400 [u,v]) mapType :=
    baseFull (.check_const _ _ 0 _ _ _ rfl s.map (by unfold mapType L; lv) ⟨rfl,rfl⟩)
  have cf : Core.Check G.1 G.2 (.const 395 [v]) flattenAt :=
    baseFull (.check_const _ _ 0 _ _ _ rfl s.flatten (by unfold flattenType flattenAt L; lv) ⟨rfl,rfl⟩)
  have ff : Core.Check G.1 G.2 f ftype := tvar
  have ax : Core.Check G.1 G.2 as (L u A) := tvar
  have m := ap(ap(ap(ap(cm,aSort),listVB s),ff),ax)
  have h : Core.Check G.1 G.2 (selected A B f as) (L v B) := ap(ap(cf,bSort),m)
  exact lclose(0,tU,lclose(1,tV,lclose(2,formF s,lclose(3,listUA s,h))))

theorem step {auth : Point → Prop} (s : Slots G) (fresh : Fresh G 399) (matched : auth point) :
    PointStep auth G point (publishPoint G point) := by
  refine .admit fresh matched ⟨rfl,rfl,by decide⟩ UU (formed s) ?_ (fun _ q => nomatch q)
  intro body h
  have eq : value = body := Option.some.inj h
  subst body
  exact ⟨⟨rfl,rfl,by decide⟩,flatMapType,checked s,.inl rfl⟩

end

private def ref : Reserved.History := fun
  | 200 => some ConLeche.listName
  | 395 => some (ConLeche.listName.str "flatten")
  | 400 => some (ConLeche.listName.str "map")
  | _ => none

theorem matched : Reserved.pointMatches ref point = true := by decide

end VLean.TermAdmission.StringWitnessFlatMap
