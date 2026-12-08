/- Exact empty-array points in the byte-array dependency chain. -/
import Proof.TermAdmission.StringWitnessUInt8Points

set_option autoImplicit false
namespace VLean.TermAdmission.StringWitnessArrayEmpty
open Core Core.Admission Core.Families Core.Families.Example
open Core.Recursive (baseFull)
open Core.Families.Example.Natural (N L)
open NatAddWitnessCases (NatSlots checkN fixedConst)
open NatAddWitness.PUnitBlock (piAt)
open EqualityElimination (lamCheck)
open StringWitnessUtf8Char (B)
open NatWitnessOfNat (numeral)

private abbrev u : Level := .param 0
private abbrev T : Expr := .sort (.succ u)
private abbrev T' : Expr := .sort (.succ (.succ u))
private def F (w : Level) := Expr.const 281 [w]
private def La (w : Level) (a : Expr) := Expr.app (.const 200 [w]) a
private def Ay (w : Level) (a : Expr) := Expr.app (F w) a
def arrayCtor : Expr := .pi T (.pi (La u (.bvar 0)) (Ay u (.bvar 1)))
def arrayFormer : Expr := .pi T T
def BA : Expr := .const 203 []
def AT : Expr := .app (.const 281 [.zero]) B
def Z := numeral 0

def capType : Expr := .pi T (.pi N (Ay u (.bvar 1)))
def capValue : Expr := .lam T (.lam N (apps (.const 282 [u]) [.bvar 1,.app (.const 209 [u]) (.bvar 1)]))
def capName : ConLeche.Name := (ConLeche.Name.str .anonymous "Array").str "emptyWithCapacity"
def capPoint : Point := ⟨380,capName,1,capType,.definition capValue⟩

def emptyType : Expr := .pi T (Ay u (.bvar 0))
def emptyValue : Expr := .lam T (apps (.const 380 [u]) [.bvar 0,Z])
def emptyName : ConLeche.Name := (ConLeche.Name.str .anonymous "Array").str "empty"
def emptyPoint : Point := ⟨381,emptyName,1,emptyType,.definition emptyValue⟩

def byteCapType : Expr := .pi N BA
def byteCapValue : Expr := .lam N (.app (.const 287 []) (.app (.const 381 [.zero]) B))
def byteCapName : ConLeche.Name := (ConLeche.Name.str .anonymous "ByteArray").str "emptyWithCapacity"
def byteCapPoint : Point := ⟨387,byteCapName,0,byteCapType,.definition byteCapValue⟩

def byteEmptyValue : Expr := .app (.const 387 []) Z
def byteEmptyName : ConLeche.Name := (ConLeche.Name.str .anonymous "ByteArray").str "empty"
def byteEmptyPoint : Point := ⟨388,byteEmptyName,0,BA,.definition byteEmptyValue⟩

structure Slots (G : Context) : Prop where
  nat : NatSlots G
  array : G.1.constType 281 1 arrayFormer 0
  ctor : G.1.constType 282 1 arrayCtor 0
  nil : G.1.constType 209 1 ListStringSlots.nilDeclType 0
  zero : Core.Check G.1 G.2 Z N

structure ByteSlots (G : Context) : Prop where
  nat : NatSlots G
  byte : G.1.constType 284 0 (.sort L) 0
  buffer : G.1.constType 203 0 (.sort L) 0
  ctor : G.1.constType 287 0 (.pi AT BA) 0
  arrayEmpty : G.1.constType 381 1 emptyType 0
  zero : Core.Check G.1 G.2 Z N

private def a := Expr.fvar 0 T

local macro "covL" : tactic => `(tactic|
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

local macro "ap" "(" f:term "," x:term ")" : term => `(appCheck $f $x rfl (by decide) ⟨rfl,rfl⟩)
local macro "scopeProof" : tactic => `(tactic|
  simp [agrees,Example.plug,Example.bind,N,B,a,F,La,Ay,apps,Expr.lbr])

section
variable {G : Context}

private theorem sortT : Core.Check G.1 G.2 T T' := baseFull (.check_sort _ ⟨rfl,rfl⟩)
private theorem typeA : Core.Check G.1 G.2 a T := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)

theorem arrA (s : Slots G) : Core.Check G.1 G.2 (Ay u a) T := by
  have f : Core.Check G.1 G.2 (F u) arrayFormer :=
    baseFull (.check_const _ _ 0 _ _ _ rfl s.array (by unfold arrayFormer; covL) ⟨rfl,rfl⟩)
  exact ap(f,typeA)

private def capInner : Level := .max L (.succ u)
private def capOuter : Level := .max (.succ (.succ u)) capInner

private theorem offsetU : LOffset u u 0 := .loffset_base _ (by intro w h; cases h)
private theorem offset1 : LOffset L .zero 1 := .loffset_succ _ _ _ (.loffset_base _ (by intro w h; cases h))
private theorem offsetU1 : LOffset (.succ u) u 1 := .loffset_succ _ _ _ offsetU
private theorem offsetU2 : LOffset (.succ (.succ u)) u 2 := .loffset_succ _ _ _ offsetU1
private theorem ltZU : LLt .zero u :=
  .llt_zero _ _ 0 0 _ (.loffset_base _ (by intro w h; cases h)) offsetU (by intro h; cases h)

private theorem domMore : LIMaxS (.succ (.succ u)) (.succ u) (.succ (.succ u)) :=
  .limax_pos _ _ _ rfl (.lmax_offset _ _ u 2 1 offsetU2 offsetU1)

private theorem domNat : LIMaxS L (.succ u) capInner :=
  .limax_pos _ _ _ rfl (.lmax_plain _ _ _ _ 1 1 (by intro h; cases h) (by intro h; cases h) offset1 offsetU1 (.inl ltZU) trivial trivial)

private theorem domCap : LIMaxS (.succ (.succ u)) capInner capOuter := by
  let off : LOffset capInner capInner 0 := .loffset_base _ (by intro w h; cases h)
  exact .limax_pos _ _ _ rfl (.lmax_plain _ _ _ _ 2 0 (by intro h; cases h) (by intro h; cases h) offsetU2 off
    (.inr (.llt_max _ _ 0 0 _ _ _ off offsetU (.inl ⟨0,rfl⟩)))
    ⟨.inr (.llt_zero _ _ 1 2 _ offset1 offsetU2 (by intro h; cases h)),
      .inr (.llt_offset _ _ 1 2 _ offsetU1 offsetU2 (by decide))⟩ trivial)

theorem formedCap (s : Slots G) : HasSort G capType capOuter := by
  have tail : Core.Check G.1 G.2 (.pi N (Ay u a)) (.sort capInner) :=
    piCheck (Γ := G) (A := N) (B := Ay u a) (checkN s.nat) (arrA s) domNat rfl
  exact ⟨_,piAt (d := 0) (Γ := G) sortT tail domCap (by decide) (by decide) rfl (by decide),.inl rfl⟩

theorem checkedCap (s : Slots G) : Core.Check G.1 G.2 capValue capType := by
  have c : Core.Check G.1 G.2 (.const 282 [u]) arrayCtor :=
    baseFull (.check_const _ _ 0 _ _ _ rfl s.ctor (by unfold arrayCtor La Ay F; covL) ⟨rfl,rfl⟩)
  have n : Core.Check G.1 G.2 (.const 209 [u]) ListStringSlots.nilDeclType :=
    baseFull (.check_const _ _ 0 _ _ _ rfl s.nil (by unfold ListStringSlots.nilDeclType ListStringSlots.v; covL) ⟨rfl,rfl⟩)
  have c₁ := ap(c,typeA)
  have out := ap(c₁,ap(n,typeA))
  have b := lamCheck (Γ := G) (d := 1) (D := N) (b := apps (.const 282 [u]) [a,.app (.const 209 [u]) a])
    (T := Ay u a) (checkN s.nat) out (by decide) ⟨rfl,rfl⟩ (by scopeProof) (by decide)
  exact lamCheck (Γ := G) (d := 0) (T := .pi N (Ay u a)) (b := .lam N
    (apps (.const 282 [u]) [.bvar 1,.app (.const 209 [u]) (.bvar 1)])) sortT b
      (by decide) ⟨rfl,rfl⟩ (by scopeProof) (by decide)

theorem formedEmpty (s : Slots G) : HasSort G emptyType (.succ (.succ u)) :=
  ⟨_,piAt (d := 0) (Γ := G) sortT (arrA s) domMore (by decide) (by decide) rfl (by decide),.inl rfl⟩

theorem checkedEmpty (s : Slots G) (cap : G.1.constType 380 1 capType 0) :
    Core.Check G.1 G.2 emptyValue emptyType := by
  have c : Core.Check G.1 G.2 (.const 380 [u]) capType :=
    baseFull (.check_const _ _ 0 _ _ _ rfl cap (by unfold capType Ay F; covL) ⟨rfl,rfl⟩)
  have out := ap(ap(c,typeA),s.zero)
  exact lamCheck (Γ := G) (d := 0) (T := Ay u a) (b := apps (.const 380 [u]) [.bvar 0,Z])
    sortT out (by decide) ⟨rfl,rfl⟩ (by scopeProof) (by decide)

theorem formedByteCap (s : ByteSlots G) : HasSort G byteCapType L :=
  ⟨_,piCheck (Γ := G) (A := N) (B := BA) (checkN s.nat) (fixedConst s.buffer rfl rfl rfl)
    (.limax_same _) rfl,.inl rfl⟩

theorem checkedByteCap (s : ByteSlots G) : Core.Check G.1 G.2 byteCapValue byteCapType := by
  have c : Core.Check G.1 G.2 (.const 381 [.zero]) (.pi (.sort L) (Ay .zero (.bvar 0))) :=
    baseFull (.check_const _ _ 0 _ _ _ rfl s.arrayEmpty (by unfold emptyType Ay F; covL) ⟨rfl,rfl⟩)
  have a₁ := ap(c,fixedConst s.byte rfl rfl rfl)
  have h := ap(fixedConst s.ctor rfl rfl rfl,a₁)
  exact lamCheck (Γ := G) (d := 0) (D := N) (T := BA) (b := .app (.const 287 []) (.app (.const 381 [.zero]) B))
    (checkN s.nat) h (by decide) ⟨rfl,rfl⟩ (by simp [agrees,BA]) (by decide)

local macro "admitExact" "(" formed:term "," checked:term "," fresh:term "," matched:term "," value:term ")" : tactic =>
  `(tactic| (refine .admit $fresh $matched ⟨rfl,rfl,by decide⟩ _ $formed ?_ (fun _ h => nomatch h)
             intro body h
             have eq : $value = body := Option.some.inj h
             subst body
             exact ⟨⟨rfl,rfl,by decide⟩,_,$checked,.inl rfl⟩))

theorem capStep {auth : Point → Prop} (s : Slots G) (f : Fresh G 380) (h : auth capPoint) :
    PointStep auth G capPoint (publishPoint G capPoint) := by
  admitExact(formedCap s,checkedCap s,f,h,capValue)

theorem emptyStep {auth : Point → Prop} (s : Slots G) (cap : G.1.constType 380 1 capType 0)
    (f : Fresh G 381) (h : auth emptyPoint) : PointStep auth G emptyPoint (publishPoint G emptyPoint) := by
  admitExact(formedEmpty s,checkedEmpty s cap,f,h,emptyValue)

theorem byteCapStep {auth : Point → Prop} (s : ByteSlots G) (f : Fresh G 387) (h : auth byteCapPoint) :
    PointStep auth G byteCapPoint (publishPoint G byteCapPoint) := by
  admitExact(formedByteCap s,checkedByteCap s,f,h,byteCapValue)

theorem byteEmptyStep {auth : Point → Prop} (s : ByteSlots G) (cap : G.1.constType 387 0 byteCapType 0)
    (f : Fresh G 388) (h : auth byteEmptyPoint) : PointStep auth G byteEmptyPoint (publishPoint G byteEmptyPoint) := by
  have form : HasSort G BA L := ⟨_,fixedConst s.buffer rfl rfl rfl,.inl rfl⟩
  have ck : Core.Check G.1 G.2 byteEmptyValue BA := ap(fixedConst cap rfl rfl rfl,s.zero)
  admitExact(form,ck,f,h,byteEmptyValue)

end

private def ref : Reserved.History := fun i =>
  let A := ConLeche.Name.str .anonymous
  match i with
  | 0 => some ConLeche.natName
  | 31 => some ((A "OfNat").str "ofNat")
  | 32 => some (A "instOfNatNat")
  | 200 => some ConLeche.listName
  | 203 => some (A "ByteArray")
  | 209 => some ConLeche.listNilName
  | 281 => some (A "Array")
  | 282 => some ((A "Array").str "mk")
  | 284 => some (A "UInt8")
  | 287 => some ((A "ByteArray").str "mk")
  | 380 => some capName
  | 381 => some emptyName
  | 387 => some byteCapName
  | _ => none

theorem matched : Reserved.pointMatches ref capPoint = true ∧ Reserved.pointMatches ref emptyPoint = true ∧
  Reserved.pointMatches ref byteCapPoint = true ∧ Reserved.pointMatches ref byteEmptyPoint = true := by decide

end VLean.TermAdmission.StringWitnessArrayEmpty
