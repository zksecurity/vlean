/- Exact List.flatten.match_1, a unit-thunked List case split on List α. -/
import Proof.TermAdmission.StringWitnessFlattenBelow

set_option autoImplicit false
set_option linter.unusedSimpArgs false
namespace VLean.TermAdmission.StringWitnessFlattenMatch
open Core Core.Admission Core.Families Core.Families.Example
open Core.Recursive (baseFull)
open NatAddWitness.PUnitBlock (piAt)
open NatAddWitnessCases (fixedConst)
open NatAddWitnessCases.MatchOne (appCheckC piDefEq)
open NatWitnessBitwise (lamBind)
open StringListMatch (a w lv T A Ls Lc nilE consE)

def Y := Ls A
def LL := Ls Y
def un : Expr := .const 22 []
def unVal : Expr := .const 23 []
def mt := Expr.pi LL (.sort w)
def m := Expr.fvar 1 mt
def x := Expr.fvar 2 LL
def nt := Expr.pi un (.app m (nilE Y))
def kt := Expr.pi Y (.pi LL (.app m (consE Y (.bvar 1) (.bvar 0))))
def n := Expr.fvar 3 nt
def k := Expr.fvar 4 kt
def h := Expr.fvar 5 Y
def t := Expr.fvar 6 LL
def actualMot := Expr.lam LL (.app m (.bvar 0))
def actualAlt := Expr.lam Y (.lam LL (apps k [.bvar 1,.bvar 0]))
def body := apps (.const 360 [w,a]) [Y,actualMot,x,.app n unVal,actualAlt]
def type := close true [k,n,x,m,A] (.app m x)
def value := close false [k,n,x,m,A] body
def name : ConLeche.Name := (ConLeche.listName.str "flatten").str "match_1"
def point : Point := ⟨393,name,2,type,.definition value⟩

structure Slots (G : Context) : Prop where
  basis : StringListMatch.Slots G
  unit : G.1.constType 22 0 (.sort (.succ .zero)) 0
  unitVal : G.1.constType 23 0 un 0

private abbrev One := Level.succ .zero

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
  | refine LInstAS.linstas_snoc [] [] _ _ _ (.linstas_nil _) ?_
  | apply LInstLS.linstls_succ
  | apply LInstLS.linstls_param))
local macro "ap" "(" f:term "," a:term ")" : term => `(appCheck $f $a rfl (by decide) ⟨rfl,rfl⟩)
local macro "tvar" : term => `(baseFull (.check_fvar _ _ ⟨rfl,rfl⟩))
local macro "pclose" "(" d:term "," a:term "," b:term "," lev:term ")" : term => `(
  piAt (d := $d) $a $b $lev (by decide) (by decide) rfl (by decide))
local macro "lclose" "(" d:term "," a:term "," b:term ")" : term => `(
  lamBind (d := $d) $a $b (by decide) ⟨rfl,rfl⟩
    (by first | exact trivial | simp [agrees,Example.bind,Example.plug,Expr.lbr,
      A,a,w,lv,T,Ls,Lc,Y,LL,un,mt,m,x,nt,kt,n,k,h,t,actualMot,actualAlt,nilE,consE,apps]) (by decide) rfl)

section
variable {G : Context}
theorem tA : Core.Check G.1 G.2 A T := tvar
theorem tT : Core.Check G.1 G.2 T (.sort (.succ lv)) := baseFull (.check_sort _ ⟨rfl,rfl⟩)

theorem tList (s : Slots G) {z : Expr} (cz : Core.Check G.1 G.2 z T) (cl : z.lbr = 0) :
    Core.Check G.1 G.2 (Ls z) T := by
  have c : Core.Check G.1 G.2 Lc (.pi T T) :=
    baseFull (.check_const _ _ 0 _ _ _ rfl s.basis.former (by unfold ListStringSlots.formerType ListStringSlots.v T lv; lvls) ⟨rfl,rfl⟩)
  exact appCheck (Γ := G) (B := T) c cz cl (by decide) ⟨by simp [Expr.lbr,Lc,cl],rfl⟩

theorem tNil (s : Slots G) {z : Expr} (cz : Core.Check G.1 G.2 z T) (cl : z.lbr = 0) :
    Core.Check G.1 G.2 (nilE z) (Ls z) := by
  have c : Core.Check G.1 G.2 (.const 209 [a]) (.pi T (Ls (.bvar 0))) :=
    baseFull (.check_const _ _ 0 _ _ _ rfl s.basis.nil (by
      unfold ListStringSlots.nilDeclType ListStringSlots.v T lv Ls Lc
      lvls) ⟨rfl,rfl⟩)
  exact appCheck (Γ := G) (B := Ls (.bvar 0)) c cz cl (by decide)
    ⟨by simp [Expr.lbr,cl],by simp [Expr.lbr,Ls,Lc,Example.plug,cl]⟩

theorem tCons (s : Slots G) {z h t : Expr} (cz : Core.Check G.1 G.2 z T)
    (ch : Core.Check G.1 G.2 h z) (ct : Core.Check G.1 G.2 t (Ls z))
    (zl : z.lbr = 0) (hl : h.lbr = 0) (tl : t.lbr = 0) :
    Core.Check G.1 G.2 (consE z h t) (Ls z) := by
  have c : Core.Check G.1 G.2 (.const 210 [a]) (.pi T (.pi (.bvar 0)
      (.pi (Ls (.bvar 1)) (Ls (.bvar 2))))) :=
    baseFull (.check_const _ _ 0 _ _ _ rfl s.basis.cons (by
      unfold ListStringSlots.consDeclType ListStringSlots.v T lv Ls Lc
      lvls) ⟨rfl,rfl⟩)
  have f₁ : Core.Check G.1 G.2 (.app (.const 210 [a]) z) (.pi z (.pi (Ls z) (Ls z))) :=
    appCheck (Γ := G) (B := .pi (.bvar 0) (.pi (Ls (.bvar 1)) (Ls (.bvar 2)))) c cz zl
      (by decide) ⟨by simp [Expr.lbr,zl],by simp [Expr.lbr,Ls,Lc,Example.plug,zl]⟩
  have c₀ : plug [h] 0 (.pi (Ls z) (Ls z)) = .pi (Ls z) (Ls z) :=
    NatDivMatch.plugSelf [h] _ 0 (by simp [Expr.lbr,Ls,Lc,zl])
  have f₂ : Core.Check G.1 G.2 (.app (.app (.const 210 [a]) z) h) (.pi (Ls z) (Ls z)) := by
    rw [← c₀]
    exact appCheck (Γ := G) (B := .pi (Ls z) (Ls z)) f₁ ch hl (by simp [Expr.lbr,Ls,Lc,zl])
      ⟨by simp [Expr.lbr,zl,hl],by rw [c₀]; simp [Expr.lbr,Ls,Lc,zl]⟩
  have c₁ : plug [t] 0 (Ls z) = Ls z :=
    NatDivMatch.plugSelf [t] _ 0 (by simp [Expr.lbr,Ls,Lc,zl])
  rw [← c₁]
  exact appCheck (Γ := G) (B := Ls z) f₂ ct tl (by simp [Expr.lbr,Ls,Lc,zl])
    ⟨by simp [Expr.lbr,zl,hl,tl,consE,apps],by rw [c₁]; simp [Expr.lbr,Ls,Lc,zl]⟩

private abbrev IM := Level.imax lv w
private abbrev MN := Level.max lv (.succ w)
private abbrev KK := Level.imax lv IM

theorem tM (s : Slots G) : Core.Check G.1 G.2 mt (.sort MN) :=
  piCheck (Γ := G) (A := LL) (B := .sort w) (tList s (tList s tA rfl) rfl)
    (baseFull (.check_sort _ ⟨rfl,rfl⟩)) (by familyImaxFact) rfl

theorem tN (s : Slots G) : Core.Check G.1 G.2 nt (.sort w) := by
  have c : Core.Check G.1 G.2 m mt := tvar
  exact piCheck (Γ := G) (A := un) (B := .app m (nilE Y))
    (fixedConst s.unit rfl rfl rfl) (ap(c,tNil s (tList s tA rfl) rfl)) (.limax_one_l _ rfl) rfl

theorem tK (s : Slots G) : Core.Check G.1 G.2 kt (.sort KK) := by
  have c : Core.Check G.1 G.2 m mt := tvar
  have th : Core.Check G.1 G.2 h Y := tvar
  have tt : Core.Check G.1 G.2 t LL := tvar
  have tr := (show Core.Check G.1 G.2 (.app m (consE Y h t)) (.sort w) from ap(c,tCons s (tList s tA rfl) th tt rfl rfl rfl))
  have p := pclose(6,tList s (tList s tA rfl) rfl,tr,(by familyImaxFact : LIMaxS lv w IM))
  exact pclose(5,tList s tA rfl,p,(by familyImaxFact : LIMaxS lv IM KK))

theorem formed (s : Slots G) : ∃ q, HasSort G type q := by
  have c : Core.Check G.1 G.2 m mt := tvar
  have t : Core.Check G.1 G.2 x LL := tvar
  have r : Core.Check G.1 G.2 (.app m x) (.sort w) := ap(c,t)
  have p₄ := pclose(4,tK s,r,(by familyImaxFact : LIMaxS KK w (.imax KK w)))
  have p₃ := pclose(3,tN s,p₄,(by familyImaxFact : LIMaxS w (.imax KK w) (.imax w (.imax KK w))))
  have p₂ := pclose(2,tList s (tList s tA rfl) rfl,p₃,
    (by familyImaxFact : LIMaxS lv (.imax w (.imax KK w)) (.imax lv (.imax w (.imax KK w)))))
  have p₁ := pclose(1,tM s,p₂,(by familyImaxFact :
    LIMaxS MN (.imax lv (.imax w (.imax KK w))) (.imax MN (.imax lv (.imax w (.imax KK w))))))
  exact ⟨_,_,pclose(0,tT,p₁,(by familyImaxFact :
    LIMaxS (.succ lv) (.imax MN (.imax lv (.imax w (.imax KK w))))
      (.imax (.succ lv) (.imax MN (.imax lv (.imax w (.imax KK w))))))),.inl rfl⟩

private theorem fromMot (z : Expr) (zc : z.lbr = 0) :
    Core.DefEq G.1 G.2 (.app actualMot z) (.app m z) true := by
  have r : Core.Red G.1 G.2 (.app actualMot z) (.app m z) :=
    Recursive.beta zc (a := LL) (b := .app m (.bvar 0)) (by decide)
      ⟨by simp [Expr.lbr,actualMot,m,mt,LL,Y,Ls,Lc,A,T,zc],by simp [Recursive.openOne,Expr.lbr,m,mt,LL,Y,Ls,Lc,A,T,zc]⟩
  exact baseFull (.defeq_red _ _ _ true true false r (fun h => nomatch h) (fun _ => rfl)
    (fun _ => .shape_other _ _ [z] (.spine_app _ _ _ [] (.spine_head _ (fun _ _ h => nomatch h))) trivial)
    ⟨by simp [Expr.lbr,actualMot,m,mt,LL,Y,Ls,Lc,A,T,zc],by simp [Expr.lbr,m,mt,LL,Y,Ls,Lc,A,T,zc],.inr rfl⟩)
private theorem toMot (z : Expr) (zc : z.lbr = 0) :
    Core.DefEq G.1 G.2 (.app m z) (.app actualMot z) true :=
  baseFull (.defeq_symm _ _ true true (fromMot z zc)
    ⟨by simp [Expr.lbr,m,mt,LL,Y,Ls,Lc,A,T,zc],by simp [Expr.lbr,actualMot,m,mt,LL,Y,Ls,Lc,A,T,zc],.inr rfl⟩)

theorem checked (s : Slots G) : ∃ q, Core.Check G.1 G.2 value q ∧ Converts G q type := by
  have cm : Core.Check G.1 G.2 m mt := tvar
  have cx : Core.Check G.1 G.2 x LL := tvar
  have cn : Core.Check G.1 G.2 n nt := tvar
  have ck : Core.Check G.1 G.2 k kt := tvar
  have h : Core.Check G.1 G.2 h Y := tvar
  have t : Core.Check G.1 G.2 t LL := tvar
  have ml : Core.Check G.1 G.2 actualMot mt := by
    have e : Core.Check G.1 G.2 (.fvar 5 LL) LL := tvar
    exact lclose(5,tList s (tList s tA rfl) rfl,ap(cm,e))
  have aa : Core.Check G.1 G.2 actualAlt kt :=
    lclose(5,tList s tA rfl,lclose(6,tList s (tList s tA rfl) rfl,ap(ap(ck,h),t)))
  have nc : Core.Check G.1 G.2 (.app n unVal) (.app m (nilE Y)) :=
    ap(cn,fixedConst s.unitVal rfl rfl rfl)
  have f : Core.Check G.1 G.2 (.const 360 [w,a]) StringListMatch.cTyAt :=
    baseFull (.check_const _ _ 0 _ _ _ rfl s.basis.cases StringListMatch.casesLevels ⟨rfl,rfl⟩)
  have d := ap(ap(ap(f,tList s tA rfl),ml),cx)
  have d₁ := appCheckC (Γ := G) d nc (fun _ => toMot (nilE Y) rfl) rfl (by decide) ⟨rfl,rfl⟩
  have cv : Core.DefEq G.1 G.2 kt (.pi Y (.pi LL (.app actualMot (consE Y (.bvar 1) (.bvar 0))))) true :=
    piDefEq (d := 5) (by decide) (by decide) (by decide) (by decide) rfl rfl
      (piDefEq (d := 6) (by decide) (by decide) (by decide) (by decide) rfl rfl
        (toMot (consE Y (.fvar 5 Y) (.fvar 6 LL)) rfl))
  have out : Core.Check G.1 G.2 body (.app actualMot x) :=
    appCheckC (Γ := G) d₁ aa (fun _ => cv) rfl (by decide) ⟨rfl,rfl⟩
  have val := lclose(0,tT,lclose(1,tM s,lclose(2,tList s (tList s tA rfl) rfl,lclose(3,tN s,lclose(4,tK s,out)))))
  refine ⟨_,val,.inr ?_⟩
  exact piDefEq (d := 0) (mode := false) (by decide) (by decide) (by decide) (by decide) rfl rfl
    (piDefEq (d := 1) (by decide) (by decide) (by decide) (by decide) rfl rfl
      (piDefEq (d := 2) (by decide) (by decide) (by decide) (by decide) rfl rfl
        (piDefEq (d := 3) (by decide) (by decide) (by decide) (by decide) rfl rfl
          (piDefEq (d := 4) (by decide) (by decide) (by decide) (by decide) rfl rfl (fromMot x rfl)))))

theorem step {auth : Point → Prop} (s : Slots G) (f : Fresh G 393) (ok : auth point) :
    PointStep auth G point (publishPoint G point) := by
  obtain ⟨set,sort⟩ := formed s
  refine .admit f ok ⟨rfl,rfl,by decide⟩ set sort ?_ (fun _ q => nomatch q)
  intro body h
  have eq : value = body := Option.some.inj h
  subst body
  obtain ⟨r,proof,conv⟩ := checked s
  exact ⟨⟨rfl,rfl,by decide⟩,r,proof,conv⟩

end
private def ref : Reserved.History := fun
  | 22 => some (.str .anonymous "Unit")
  | 23 => some (.str (.str .anonymous "Unit") "unit")
  | 200 => some ConLeche.listName
  | 209 => some ConLeche.listNilName
  | 210 => some ConLeche.listConsName
  | 360 => some (ConLeche.listName.str "casesOn")
  | _ => none

theorem matched : Reserved.pointMatches ref point = true := by decide

end VLean.TermAdmission.StringWitnessFlattenMatch
