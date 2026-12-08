/- Exact ByteArray.casesOn, followed by the two-argument matcher used by
   ByteArray.push. -/
import Proof.TermAdmission.StringWitnessArrayPush
import Proof.TermAdmission.StringWitnessListMatch

set_option autoImplicit false
set_option linter.unusedSimpArgs false
namespace VLean.TermAdmission.StringWitnessByteCases
open Core Core.Admission Core.Families Core.Families.Example
open Core.Recursive (baseFull)
open Core.Families.Example.Natural (L)
open NatAddWitness.PUnitBlock (piAt)
open NatAddWitnessCases (fixedConst)
open NatAddWitnessCases.MatchOne (appCheckC piDefEq)
open NatWitnessBitwise (lamBind)
open StringWitnessArrayEmpty (BA AT arrayFormer)
open StringWitnessUtf8Char (B)

private abbrev u : Level := .param 0
private abbrev TL : Expr := .sort L
def mk (a : Expr) := Expr.app (.const 287 []) a
def motType (w : Level) : Expr := .pi BA (.sort w)
def minorType (m : Expr) : Expr := .pi AT (.app m (mk (.bvar 0)))

def recType (w : Level) : Expr := .pi (motType w) (.pi (minorType (.bvar 1))
  (.pi BA (.app (.bvar 2) (.bvar 0))))
def casesType (w : Level) : Expr := .pi (motType w) (.pi BA
  (.pi (minorType (.bvar 2)) (.app (.bvar 2) (.bvar 1))))
def casesValue : Expr := .lam (motType u) (.lam BA (.lam (minorType (.bvar 2))
  (apps (.const 288 [u]) [.bvar 2,.lam AT (.app (.bvar 1) (.bvar 0)),.bvar 1])))
def casesName : ConLeche.Name := (ConLeche.Name.str .anonymous "ByteArray").str "casesOn"
def casesPoint : Point := ⟨384,casesName,1,casesType u,.definition casesValue⟩

def mmTy (w : Level) : Expr := .pi BA (.pi B (.sort w))
def altTy (m : Expr) : Expr := .pi AT (.pi B (apps m [mk (.bvar 1),.bvar 0]))
def matchType (w : Level) : Expr := .pi (mmTy w) (.pi BA (.pi B
  (.pi (altTy (.bvar 4)) (apps (.bvar 3) [.bvar 2,.bvar 1]))))
def matchValue : Expr := .lam (mmTy u) (.lam BA (.lam B (.lam (altTy (.bvar 4))
  (apps (.const 384 [u]) [.lam BA (apps (.bvar 4) [.bvar 0,.bvar 2]),.bvar 2,
    .lam AT (apps (.bvar 1) [.bvar 0,.bvar 2])]))))
def matchName : ConLeche.Name := ((ConLeche.Name.str .anonymous "ByteArray").str "push").str "match_1"
def matchPoint : Point := ⟨385,matchName,1,matchType u,.definition matchValue⟩

structure Slots (G : Context) : Prop where
  bytes : G.1.constType 203 0 TL 0
  byte : G.1.constType 284 0 TL 0
  array : G.1.constType 281 1 arrayFormer 0
  ctor : G.1.constType 287 0 (.pi AT BA) 0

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
local macro "vtype" : term => `(baseFull (.check_fvar _ _ ⟨rfl,rfl⟩))
local macro "pclose" "(" d:term "," a:term "," b:term "," lev:term ")" : term => `(
  piAt (d := $d) $a $b $lev (by decide) (by decide) rfl (by decide))

section
variable {G : Context}

theorem tBA (s : Slots G) : Core.Check G.1 G.2 BA TL := fixedConst s.bytes rfl rfl rfl
theorem tB (s : Slots G) : Core.Check G.1 G.2 B TL := fixedConst s.byte rfl rfl rfl
theorem tAT (s : Slots G) : Core.Check G.1 G.2 AT TL := by
  have f : Core.Check G.1 G.2 (.const 281 [.zero]) (.pi TL TL) :=
    baseFull (.check_const _ _ 0 _ _ _ rfl s.array (by unfold arrayFormer; lv) ⟨rfl,rfl⟩)
  exact ap(f,tB s)

private def m := Expr.fvar 0 (motType u)
private def b := Expr.fvar 1 BA
private def mn := Expr.fvar 2 (minorType m)
private def a := Expr.fvar 3 AT
private def c := Expr.fvar 2 B
private def mm := Expr.fvar 0 (mmTy u)
private def alt := Expr.fvar 3 (altTy mm)
private def av := Expr.fvar 4 AT

private def fixedMot : Expr := .lam BA (apps mm [.bvar 0,c])
private def fixedAlt : Expr := .lam AT (apps alt [.bvar 0,c])

local macro "lclose" "(" d:term "," a:term "," b:term ")" : term => `(
  lamBind (d := $d) $a $b (by decide) ⟨rfl,rfl⟩
    (by first | exact trivial | simp [agrees,Example.bind,Example.plug,BA,AT,B,Expr.lbr,mk,m,b,mn,a,c,mm,alt,av,motType,minorType,mmTy,altTy,fixedMot,fixedAlt,apps]) (by decide) rfl)

private theorem typeSort : Core.Check G.1 G.2 (.sort u) (.sort (.succ u)) :=
  baseFull (.check_sort _ ⟨rfl,rfl⟩)
private theorem imOne : LIMaxS L u u := .limax_one_l _ rfl
private theorem imUp : LIMaxS L (.succ u) (.max L (.succ u)) := by
  let base : LOffset u u 0 := .loffset_base _ (by intro w h; cases h)
  let zero : LOffset .zero .zero 0 := .loffset_base _ (by intro w h; cases h)
  exact .limax_pos _ _ _ rfl (.lmax_plain _ _ _ _ 1 1 (by intro h; cases h) (by intro h; cases h)
    (.loffset_succ _ _ _ zero) (.loffset_succ _ _ _ base)
    (.inl (.llt_zero _ _ 0 0 _ zero base (by intro h; cases h))) trivial trivial)

private abbrev mbSort := Level.max L (.succ u)
private abbrev mmSort := Level.max L mbSort
private theorem imMore : LIMaxS L mbSort mbSort :=
  .limax_pos _ _ _ rfl (.lmax_absorb_r _ _ _ (.inl rfl))

private theorem imMot : LIMaxS mbSort u (.imax mbSort u) := by familyImaxFact

theorem formedCases (s : Slots G) : ∃ k, HasSort G (casesType u) k := by
  have tm : Core.Check G.1 G.2 m (motType u) := vtype
  have tb : Core.Check G.1 G.2 b BA := vtype
  have ta : Core.Check G.1 G.2 a AT := vtype
  have tk := ap(fixedConst s.ctor rfl rfl rfl,ta)
  have pr : Core.Check G.1 G.2 (.app m (mk a)) (.sort u) := ap(tm,tk)
  have d : Core.Check G.1 G.2 (minorType m) (.sort u) := pclose(3,tAT s,pr,imOne)
  have r : Core.Check G.1 G.2 (.app m b) (.sort u) := ap(tm,tb)
  have p₂ := pclose(2,d,r,.limax_same _)
  have p₁ := pclose(1,tBA s,p₂,imOne)
  have dt : Core.Check G.1 G.2 (motType u) (.sort mbSort) :=
    piCheck (Γ := G) (A := BA) (B := .sort u) (tBA s) typeSort imUp rfl
  exact ⟨_,_,pclose(0,dt,p₁,imMot),.inl rfl⟩

theorem checkedCases (s : Slots G) (recur : G.1.constType 288 1 (recType u) 0) :
    Core.Check G.1 G.2 casesValue (casesType u) := by
  have dt : Core.Check G.1 G.2 (motType u) (.sort mbSort) :=
    piCheck (Γ := G) (A := BA) (B := .sort u) (tBA s) typeSort imUp rfl
  have tm : Core.Check G.1 G.2 m (motType u) := vtype
  have tb : Core.Check G.1 G.2 b BA := vtype
  have ta : Core.Check G.1 G.2 a AT := vtype
  have tn : Core.Check G.1 G.2 mn (minorType m) := vtype
  have pr : Core.Check G.1 G.2 (.app m (mk a)) (.sort u) :=
    ap(tm,ap(fixedConst s.ctor rfl rfl rfl,ta))
  have dn : Core.Check G.1 G.2 (minorType m) (.sort u) := pclose(3,tAT s,pr,imOne)
  have eta : Core.Check G.1 G.2 (.lam AT (.app mn (.bvar 0))) (minorType m) :=
    lclose(3,tAT s,ap(tn,ta))
  have recCheck : Core.Check G.1 G.2 (.const 288 [u]) (recType u) :=
    baseFull (.check_const _ _ 0 _ _ _ rfl recur (by unfold recType motType minorType mk AT BA; lv) ⟨rfl,rfl⟩)
  have val : Core.Check G.1 G.2 (apps (.const 288 [u]) [m,.lam AT (.app mn (.bvar 0)),b]) (.app m b) :=
    ap(ap(ap(recCheck,tm),eta),tb)
  have l₂ := lclose(2,dn,val)
  have l₁ := lclose(1,tBA s,l₂)
  exact lclose(0,dt,l₁)

private theorem typeMM (s : Slots G) : Core.Check G.1 G.2 (mmTy u) (.sort mbSort) := by
  have inn := piCheck (Γ := G) (A := B) (B := .sort u) (tB s) typeSort imUp rfl
  exact piCheck (Γ := G) (A := BA) (B := .pi B (.sort u)) (tBA s) inn imMore rfl

private theorem altSort (s : Slots G) : Core.Check G.1 G.2 (altTy mm) (.sort u) := by
  have tm : Core.Check G.1 G.2 mm (mmTy u) := vtype
  have ta : Core.Check G.1 G.2 av AT := vtype
  have tc : Core.Check G.1 G.2 (.fvar 5 B) B := vtype
  have h : Core.Check G.1 G.2 (apps mm [mk av,.fvar 5 B]) (.sort u) :=
    ap(ap(tm,ap(fixedConst s.ctor rfl rfl rfl,ta)),tc)
  exact pclose(4,tAT s,pclose(5,tB s,h,imOne),imOne)

theorem formedMatch (s : Slots G) : ∃ k, HasSort G (matchType u) k := by
  have tm : Core.Check G.1 G.2 mm (mmTy u) := vtype
  have tb : Core.Check G.1 G.2 b BA := vtype
  have tc : Core.Check G.1 G.2 c B := vtype
  have r : Core.Check G.1 G.2 (apps mm [b,c]) (.sort u) := ap(ap(tm,tb),tc)
  exact ⟨_,_,pclose(0,typeMM s,pclose(1,tBA s,pclose(2,tB s,pclose(3,altSort s,r,.limax_same _),imOne),imOne),
    imMot),.inl rfl⟩


private theorem fromMot (x : Expr) (xcl : x.lbr = 0) :
    Core.DefEq G.1 G.2 (.app fixedMot x) (apps mm [x,c]) true := by
  have red : Core.Red G.1 G.2 (.app fixedMot x) (apps mm [x,c]) :=
    Recursive.beta xcl (a := BA) (b := apps mm [.bvar 0,c]) (by decide)
      ⟨by simp [Expr.lbr,fixedMot,apps,BA,mm,mmTy,c,B,xcl],
        by simp [Recursive.openOne,Expr.lbr,apps,mm,mmTy,c,B,xcl]⟩
  exact baseFull (.defeq_red _ _ _ true true false red (fun h => nomatch h) (fun _ => rfl)
    (fun _ => .shape_other _ _ [x,c] (.spine_app _ _ _ [x] (.spine_app _ _ _ []
      (.spine_head _ (fun _ _ h => nomatch h)))) trivial)
    ⟨by simp [Expr.lbr,fixedMot,apps,BA,mm,mmTy,c,B,xcl],
      by simp [Expr.lbr,apps,mm,mmTy,c,B,xcl],.inr rfl⟩)

private theorem toMot (x : Expr) (xcl : x.lbr = 0) :
    Core.DefEq G.1 G.2 (apps mm [x,c]) (.app fixedMot x) true :=
  baseFull (.defeq_symm _ _ true true (fromMot x xcl)
    ⟨by simp [Expr.lbr,apps,mm,mmTy,c,B,xcl],
      by simp [Expr.lbr,fixedMot,apps,BA,mm,mmTy,c,B,xcl],.inr rfl⟩)

theorem checkedMatch (s : Slots G) (cs : G.1.constType 384 1 (casesType u) 0) :
    ∃ t, Core.Check G.1 G.2 matchValue t ∧ Converts G t (matchType u) := by
  have tm : Core.Check G.1 G.2 mm (mmTy u) := vtype
  have tb : Core.Check G.1 G.2 b BA := vtype
  have tc : Core.Check G.1 G.2 c B := vtype
  have ts : Core.Check G.1 G.2 alt (altTy mm) := vtype
  have x₅ : Core.Check G.1 G.2 (.fvar 5 BA) BA := vtype
  have tM : Core.Check G.1 G.2 fixedMot (motType u) :=
    lclose(5,tBA s,ap(ap(tm,x₅),tc))
  have x₄ : Core.Check G.1 G.2 av AT := vtype
  have tA : Core.Check G.1 G.2 fixedAlt (.pi AT (apps mm [mk (.bvar 0),c])) :=
    lclose(4,tAT s,ap(ap(ts,x₄),tc))
  have conv : Core.DefEq G.1 G.2 (.pi AT (apps mm [mk (.bvar 0),c])) (minorType fixedMot) true :=
    piDefEq (d := 4) (by decide) (by decide) (by decide) (by decide) rfl rfl (toMot (mk av) rfl)
  have cc : Core.Check G.1 G.2 (.const 384 [u]) (casesType u) :=
    baseFull (.check_const _ _ 0 _ _ _ rfl cs (by unfold casesType motType minorType mk AT BA; lv) ⟨rfl,rfl⟩)
  have step : Core.Check G.1 G.2 (apps (.const 384 [u]) [fixedMot,b,fixedAlt]) (.app fixedMot b) :=
    appCheckC (Γ := G) (B := .app fixedMot b) (ap(ap(cc,tM),tb)) tA (fun _ => conv) rfl (by decide) ⟨rfl,rfl⟩
  have mkStep := lclose(0,typeMM s,lclose(1,tBA s,lclose(2,tB s,lclose(3,altSort s,step))))
  exact ⟨_,mkStep,.inr
    (piDefEq (d := 0) (mode := false) (by decide) (by decide) (by decide) (by decide) rfl rfl
      (piDefEq (d := 1) (by decide) (by decide) (by decide) (by decide) rfl rfl
        (piDefEq (d := 2) (by decide) (by decide) (by decide) (by decide) rfl rfl
          (piDefEq (d := 3) (by decide) (by decide) (by decide) (by decide) rfl rfl
            (fromMot b rfl)))))⟩

local macro "admitExact" "(" formed:term "," checked:term "," fresh:term "," matched:term "," value:term ")" : tactic =>
  `(tactic| (obtain ⟨k,formedProof⟩ := $formed
             refine .admit $fresh $matched ⟨rfl,rfl,by decide⟩ k formedProof ?_ (fun _ h => nomatch h)
             intro body h
             have eq : $value = body := Option.some.inj h
             subst body
             exact ⟨⟨rfl,rfl,by decide⟩,_,$checked,.inl rfl⟩))

theorem casesStep {auth : Point → Prop} (s : Slots G) (r : G.1.constType 288 1 (recType u) 0)
    (f : Fresh G 384) (h : auth casesPoint) : PointStep auth G casesPoint (publishPoint G casesPoint) := by
  admitExact(formedCases s,checkedCases s r,f,h,casesValue)

theorem matchStep {auth : Point → Prop} (s : Slots G) (r : G.1.constType 384 1 (casesType u) 0)
    (f : Fresh G 385) (h : auth matchPoint) : PointStep auth G matchPoint (publishPoint G matchPoint) := by
  obtain ⟨k,formedProof⟩ := formedMatch s
  refine .admit f h ⟨rfl,rfl,by decide⟩ k formedProof ?_ (fun _ q => nomatch q)
  intro body h
  have eq : matchValue = body := Option.some.inj h
  subst body
  obtain ⟨t,ck,conv⟩ := checkedMatch s r
  exact ⟨⟨rfl,rfl,by decide⟩,t,ck,conv⟩

end

private def ref : Reserved.History := fun i =>
  let A := ConLeche.Name.str .anonymous
  match i with
  | 203 => some (A "ByteArray")
  | 281 => some (A "Array")
  | 284 => some (A "UInt8")
  | 287 => some ((A "ByteArray").str "mk")
  | 288 => some ((A "ByteArray").str "rec")
  | 384 => some casesName
  | _ => none

theorem matched : Reserved.pointMatches ref casesPoint = true ∧ Reserved.pointMatches ref matchPoint = true := by decide

end VLean.TermAdmission.StringWitnessByteCases
