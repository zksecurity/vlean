/- Exact List.toByteArray.match_1, a List split with a fixed accumulator. -/
import Proof.TermAdmission.StringWitnessBytePush

set_option autoImplicit false
set_option linter.unusedSimpArgs false
namespace VLean.TermAdmission.StringWitnessByteLoopMatch
open Core Core.Admission Core.Families Core.Families.Example
open Core.Recursive (baseFull)
open Core.Families.Example.Natural (L)
open NatAddWitness.PUnitBlock (piAt)
open NatAddWitnessCases (fixedConst)
open NatAddWitnessCases.MatchOne (appCheckC piDefEq)
open NatWitnessBitwise (lamBind)
open StringWitnessArrayEmpty (BA)
open StringWitnessUtf8Char (B LB nil cons)

private abbrev u : Level := .param 0
private abbrev TL : Expr := .sort L
def motType (w : Level) : Expr := .pi LB (.pi BA (.sort w))
def minor0 (m : Expr) : Expr := .pi BA (apps m [nil,.bvar 0])
def minor1 (m : Expr) : Expr := .pi B (.pi LB (.pi BA (apps m [cons (.bvar 2) (.bvar 1),.bvar 0])))
def type (w : Level) : Expr := .pi (motType w) (.pi LB (.pi BA (.pi (minor0 (.bvar 3))
  (.pi (minor1 (.bvar 6)) (apps (.bvar 4) [.bvar 3,.bvar 2])))))
def value : Expr := .lam (motType u) (.lam LB (.lam BA (.lam (minor0 (.bvar 3)) (.lam (minor1 (.bvar 6))
  (apps (.const 360 [u,.zero]) [B,.lam LB (apps (.bvar 5) [.bvar 0,.bvar 3]),.bvar 3,
    .app (.bvar 1) (.bvar 2),.lam B (.lam LB (apps (.bvar 2) [.bvar 1,.bvar 0,.bvar 4]))])))))
def owner : ConLeche.Name := ConLeche.listName.str "toByteArray"
def name : ConLeche.Name := owner.str "match_1"
def point : Point := ⟨389,name,1,type u,.definition value⟩

structure Slots (G : Context) : Prop where
  bytes : G.1.constType 203 0 TL 0
  byte : G.1.constType 284 0 TL 0
  list : G.1.constType 200 1 ListStringSlots.formerType 0
  nil : G.1.constType 209 1 ListStringSlots.nilDeclType 0
  cons : G.1.constType 210 1 ListStringSlots.consDeclType 0
  cases : G.1.constType 360 2 ListStringSlots.CasesOn.cTy 0

def m := Expr.fvar 0 (motType u)
def xs := Expr.fvar 1 LB
def a := Expr.fvar 2 BA
def mn := Expr.fvar 3 (minor0 m)
def mc := Expr.fvar 4 (minor1 m)
def x := Expr.fvar 5 B
def ys := Expr.fvar 6 LB
def av := Expr.fvar 7 BA
def fmot : Expr := .lam LB (apps m [.bvar 0,a])
def fcons : Expr := .lam B (.lam LB (apps mc [.bvar 1,.bvar 0,a]))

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
  | apply LInstLS.linstls_succ
  | apply LInstLS.linstls_param))
local macro "ap" "(" f:term "," a:term ")" : term => `(appCheck $f $a rfl (by decide) ⟨rfl,rfl⟩)
local macro "vtype" : term => `(baseFull (.check_fvar _ _ ⟨rfl,rfl⟩))
local macro "pclose" "(" d:term "," a:term "," b:term "," lev:term ")" : term => `(
  piAt (d := $d) $a $b $lev (by decide) (by decide) rfl (by decide))
local macro "lclose" "(" d:term "," a:term "," b:term ")" : term => `(
  lamBind (d := $d) $a $b (by decide) ⟨rfl,rfl⟩
    (by first | exact trivial | simp [agrees,Example.bind,Example.plug,BA,B,LB,Expr.lbr,
      m,xs,a,mn,mc,x,ys,av,fmot,fcons,cons,nil,motType,minor0,minor1,apps]) (by decide) rfl)

section
variable {G : Context}

theorem tB (s : Slots G) : Core.Check G.1 G.2 B TL := fixedConst s.byte rfl rfl rfl
theorem tBA (s : Slots G) : Core.Check G.1 G.2 BA TL := fixedConst s.bytes rfl rfl rfl
theorem tLB (s : Slots G) : Core.Check G.1 G.2 LB TL := by
  have f : Core.Check G.1 G.2 (.const 200 [.zero]) (.pi TL TL) :=
    baseFull (.check_const _ _ 0 _ _ _ rfl s.list (by unfold ListStringSlots.formerType ListStringSlots.v; lv) ⟨rfl,rfl⟩)
  exact ap(f,tB s)

theorem tNil (s : Slots G) : Core.Check G.1 G.2 nil LB := by
  have f : Core.Check G.1 G.2 (.const 209 [.zero]) (.pi TL (.app (.const 200 [.zero]) (.bvar 0))) :=
    baseFull (.check_const _ _ 0 _ _ _ rfl s.nil (by unfold ListStringSlots.nilDeclType ListStringSlots.v; lv) ⟨rfl,rfl⟩)
  exact ap(f,tB s)

theorem tConsAt (s : Slots G) {h t : Expr} (tx : Core.Check G.1 G.2 h B)
    (ts : Core.Check G.1 G.2 t LB) (hx : h.lbr = 0) (ht : t.lbr = 0) :
    Core.Check G.1 G.2 (cons h t) LB := by
  let ll := Expr.const 200 [.zero]
  have f : Core.Check G.1 G.2 (.const 210 [.zero])
      (.pi TL (.pi (.bvar 0) (.pi (.app ll (.bvar 1)) (.app ll (.bvar 2))))) :=
    baseFull (.check_const _ _ 0 _ _ _ rfl s.cons (by unfold ListStringSlots.consDeclType ListStringSlots.v ll; lv) ⟨rfl,rfl⟩)
  have g : Core.Check G.1 G.2 (.app (.const 210 [.zero]) B) (.pi B (.pi LB LB)) := ap(f,tB s)
  have out := appCheck (Γ := G) (B := .pi LB LB) g tx hx (by decide)
    ⟨by simp [Expr.lbr,B,hx],rfl⟩
  exact appCheck (Γ := G) (B := LB) out ts ht (by decide) ⟨by simp [Expr.lbr,B,hx,ht],rfl⟩

theorem tCons (s : Slots G) : Core.Check G.1 G.2 (cons x ys) LB :=
  tConsAt s vtype vtype rfl rfl

private abbrev mbSort := Level.max L (.succ u)
private theorem imOne : LIMaxS L u u := .limax_one_l _ rfl

theorem tMot (s : Slots G) : Core.Check G.1 G.2 (motType u) (.sort mbSort) := by
  have ts : Core.Check G.1 G.2 (.sort u) (.sort (.succ u)) := baseFull (.check_sort _ ⟨rfl,rfl⟩)
  have p := piCheck (Γ := G) (A := BA) (B := .sort u) (tBA s) ts (by familyImaxFact : LIMaxS L (.succ u) mbSort) rfl
  exact piCheck (Γ := G) (A := LB) (B := .pi BA (.sort u)) (tLB s) p
    (.limax_pos _ _ _ rfl (.lmax_absorb_r _ _ _ (.inl rfl))) rfl

theorem tN (s : Slots G) : Core.Check G.1 G.2 (minor0 m) (.sort u) := by
  have tm : Core.Check G.1 G.2 m (motType u) := vtype
  have tv : Core.Check G.1 G.2 (Expr.fvar 5 BA) BA := vtype
  exact pclose(5,tBA s,ap(ap(tm,tNil s),tv),imOne)

theorem tC (s : Slots G) : Core.Check G.1 G.2 (minor1 m) (.sort u) := by
  have tm : Core.Check G.1 G.2 m (motType u) := vtype
  have tv : Core.Check G.1 G.2 av BA := vtype
  exact pclose(5,tB s,pclose(6,tLB s,pclose(7,tBA s,ap(ap(tm,tCons s),tv),imOne),imOne),imOne)

theorem formed (s : Slots G) : ∃ k, HasSort G (type u) k := by
  have tm : Core.Check G.1 G.2 m (motType u) := vtype
  have ts : Core.Check G.1 G.2 xs LB := vtype
  have ta : Core.Check G.1 G.2 a BA := vtype
  have r : Core.Check G.1 G.2 (apps m [xs,a]) (.sort u) := ap(ap(tm,ts),ta)
  exact ⟨_,_,pclose(0,tMot s,pclose(1,tLB s,pclose(2,tBA s,
    pclose(3,tN s,pclose(4,tC s,r,.limax_same _),.limax_same _),imOne),imOne),
    (by familyImaxFact : LIMaxS mbSort u (.imax mbSort u))),.inl rfl⟩

theorem fromMot (z : Expr) (zc : z.lbr = 0) :
    Core.DefEq G.1 G.2 (.app fmot z) (apps m [z,a]) true := by
  have red : Core.Red G.1 G.2 (.app fmot z) (apps m [z,a]) :=
    Recursive.beta zc (a := LB) (b := apps m [.bvar 0,a]) (by decide)
      ⟨by simp [Expr.lbr,fmot,apps,LB,B,m,motType,BA,a,zc],
        by simp [Recursive.openOne,Expr.lbr,apps,m,motType,a,LB,B,BA,zc]⟩
  exact baseFull (.defeq_red _ _ _ true true false red (fun h => nomatch h) (fun _ => rfl)
    (fun _ => .shape_other _ _ [z,a] (.spine_app _ _ _ [z] (.spine_app _ _ _ []
      (.spine_head _ (fun _ _ h => nomatch h)))) trivial)
    ⟨by simp [Expr.lbr,fmot,apps,LB,B,m,motType,BA,a,zc],
      by simp [Expr.lbr,apps,m,motType,a,LB,B,BA,zc],.inr rfl⟩)

theorem toMot (z : Expr) (zc : z.lbr = 0) :
    Core.DefEq G.1 G.2 (apps m [z,a]) (.app fmot z) true :=
  baseFull (.defeq_symm _ _ true true (fromMot z zc)
    ⟨by simp [Expr.lbr,apps,m,motType,a,LB,B,BA,zc],
      by simp [Expr.lbr,fmot,apps,LB,B,m,motType,BA,a,zc],.inr rfl⟩)

private def casesTyAt (w e : Level) : Expr := .pi (.sort (.succ e)) (.pi (.pi (.app (.const 200 [e]) (.bvar 0)) (.sort w))
  (.pi (.app (.const 200 [e]) (.bvar 1))
    (.pi (.app (.bvar 1) (.app (.const 209 [e]) (.bvar 2)))
      (.pi (.pi (.bvar 3) (.pi (.app (.const 200 [e]) (.bvar 4))
        (.app (.bvar 4) (apps (.const 210 [e]) [.bvar 5,.bvar 1,.bvar 0]))))
        (.app (.bvar 3) (.bvar 2))))))

private abbrev instTy := casesTyAt u .zero

theorem checked (s : Slots G) :
    ∃ t, Core.Check G.1 G.2 value t ∧ Converts G t (type u) := by
  have tm : Core.Check G.1 G.2 m (motType u) := vtype
  have tx : Core.Check G.1 G.2 xs LB := vtype
  have ta : Core.Check G.1 G.2 a BA := vtype
  have tn : Core.Check G.1 G.2 mn (minor0 m) := vtype
  have tc : Core.Check G.1 G.2 mc (minor1 m) := vtype
  have ex : Core.Check G.1 G.2 (Expr.fvar 5 LB) LB := vtype
  have mx : Core.Check G.1 G.2 fmot (.pi LB (.sort u)) := lclose(5,tLB s,ap(ap(tm,ex),ta))
  have b₀ : Core.Check G.1 G.2 (.app mn a) (apps m [nil,a]) := ap(tn,ta)
  have th : Core.Check G.1 G.2 x B := vtype
  have tt : Core.Check G.1 G.2 ys LB := vtype
  have b₁ : Core.Check G.1 G.2 fcons (.pi B (.pi LB (apps m [cons (.bvar 1) (.bvar 0),a]))) :=
    lclose(5,tB s,lclose(6,tLB s,ap(ap(ap(tc,th),tt),ta)))
  have cv : Core.DefEq G.1 G.2 (.pi B (.pi LB (apps m [cons (.bvar 1) (.bvar 0),a])))
      (.pi B (.pi LB (.app fmot (cons (.bvar 1) (.bvar 0))))) true :=
    piDefEq (d := 5) (by decide) (by decide) (by decide) (by decide) rfl rfl
      (piDefEq (d := 6) (by decide) (by decide) (by decide) (by decide) rfl rfl (toMot (cons x ys) rfl))
  have cs : Core.Check G.1 G.2 (.const 360 [u,.zero]) instTy :=
    baseFull (.check_const _ _ 0 _ _ _ rfl s.cases (by
      change LInstS (casesTyAt (.param 0) (.param 1)) [u,.zero] instTy
      unfold casesTyAt apps
      lv) ⟨rfl,rfl⟩)
  have i := ap(ap(ap(cs,tB s),mx),tx)
  have i₁ := appCheckC (Γ := G) i b₀ (fun _ => toMot nil rfl) rfl (by decide) ⟨rfl,rfl⟩
  have out : Core.Check G.1 G.2 (apps (.const 360 [u,.zero]) [B,fmot,xs,.app mn a,fcons]) (.app fmot xs) :=
    appCheckC (Γ := G) i₁ b₁ (fun _ => cv) rfl (by decide) ⟨rfl,rfl⟩
  have fin := lclose(0,tMot s,lclose(1,tLB s,lclose(2,tBA s,lclose(3,tN s,lclose(4,tC s,out)))))
  refine ⟨_,fin,.inr ?_⟩
  exact piDefEq (d := 0) (mode := false) (by decide) (by decide) (by decide) (by decide) rfl rfl
    (piDefEq (d := 1) (by decide) (by decide) (by decide) (by decide) rfl rfl
      (piDefEq (d := 2) (by decide) (by decide) (by decide) (by decide) rfl rfl
        (piDefEq (d := 3) (by decide) (by decide) (by decide) (by decide) rfl rfl
          (piDefEq (d := 4) (by decide) (by decide) (by decide) (by decide) rfl rfl (fromMot xs rfl)))))

theorem step {auth : Point → Prop} (s : Slots G) (f : Fresh G 389) (h : auth point) :
    PointStep auth G point (publishPoint G point) := by
  obtain ⟨k,formedProof⟩ := formed s
  refine .admit f h ⟨rfl,rfl,by decide⟩ k formedProof ?_ (fun _ q => nomatch q)
  intro body h
  have eq : value = body := Option.some.inj h
  subst body
  obtain ⟨t,ck,conv⟩ := checked s
  exact ⟨⟨rfl,rfl,by decide⟩,t,ck,conv⟩

end

private def ref : Reserved.History := fun
  | 200 => some ConLeche.listName
  | 203 => some (.str .anonymous "ByteArray")
  | 209 => some ConLeche.listNilName
  | 210 => some ConLeche.listConsName
  | 284 => some (.str .anonymous "UInt8")
  | 360 => some (ConLeche.listName.str "casesOn")
  | _ => none

theorem matched : Reserved.pointMatches ref point = true := by decide

end VLean.TermAdmission.StringWitnessByteLoopMatch
