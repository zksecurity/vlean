/- Check the exact exported UTF-8 encoder for a single character. -/
import Proof.TermAdmission.StringWitnessCharVal
import Proof.TermAdmission.StringWitnessListSlots
import Proof.TermAdmission.NatWitnessBitwise

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option linter.unusedSimpArgs false
namespace VLean.TermAdmission.StringWitnessUtf8Char
open Core Core.Admission Core.Families Core.Families.Example
open Core.Recursive (baseFull)
open Core.Families.Example.Natural (N L)
open NatAddWitnessCases (NatSlots checkN fixedConst)
open EqualityElimination (lamCheck)
open StringWitnessCharVal (C U)
open NatWitnessPairRecursion (divide modulo dec)
open NatWitnessOfNat (numeral)

private abbrev P : Expr := .sort .zero
def B : Expr := .const 284 []
def LB : Expr := .app (.const 200 [.zero]) B
def nil : Expr := .app (.const 209 [.zero]) B
def cons (x xs : Expr) := apps (.const 210 [.zero]) [B,x,xs]
def byte (x : Expr) : Expr := .app (.const 372 []) x
def plus := NatWitnessBinary.call NatDivFuel.addPin
def code (c : Expr) := Expr.app (.const 332 []) (.app (.const 371 []) c)
def test (x : Expr) (k : Nat) (a b : Expr) := apps (.const 132 [L])
  [LB,NatDec.leApp x (numeral k),apps (.const 177 []) [x,numeral k],a,b]
def residual (x : Expr) := byte (plus (modulo x (numeral 64)) (numeral 128))
def bytes (x : Expr) :=
  test x 127 (cons (byte x) nil)
    (test x 2047
      (cons (byte (plus (modulo (divide x (numeral 64)) (numeral 32)) (numeral 192)))
        (cons (residual x) nil))
      (test x 65535
        (cons (byte (plus (modulo (divide x (numeral 4096)) (numeral 16)) (numeral 224)))
          (cons (residual (divide x (numeral 64))) (cons (residual x) nil)))
        (cons (byte (plus (modulo (divide x (numeral 262144)) (numeral 8)) (numeral 240)))
          (cons (residual (divide x (numeral 4096)))
            (cons (residual (divide x (numeral 64))) (cons (residual x) nil))))))
def type : Expr := .pi C LB
def value : Expr := .lam C (.letE N (code (.bvar 0)) (bytes (.bvar 0)))
def name : ConLeche.Name := ConLeche.stringName.str "utf8EncodeChar"
def point : Point := ⟨373,name,0,type,.definition value⟩

structure Slots (G : Context) : Prop where
  nat : NatSlots G
  nums : NatWitnessOfNat.NumeralSlots G
  natName : G.1.natAddress 0 = true
  natSupport : Core.NatSlots G.1
  order : NatDec.LtSlots 21 G
  add : NatWitnessBinary.Slots G NatDivFuel.addPin 92 97 81
  div : NatWitnessBinary.Slots G NatWitnessPairRecursion.divPin 140 145 81
  mod : NatWitnessBinary.Slots G NatWitnessPairRecursion.modPin 300 305 81
  char : G.1.constType 201 0 (.sort L) 0
  val : G.1.constType 371 0 StringWitnessCharVal.type 0
  toNat : G.1.constType 332 0 NatWitnessBitVecOps.u32ToNatType 0
  uint8 : G.1.constType 284 0 (.sort L) 0
  ofNat : G.1.constType 372 0 (.pi N B) 0
  list : G.1.constType 200 1 ListStringSlots.formerType 0
  nil : G.1.constType 209 1 ListStringSlots.nilDeclType 0
  cons : G.1.constType 210 1 ListStringSlots.consDeclType 0
  ite : G.1.constType 132 1 NatModuloBranch.iteType 0

local macro "levelZero" : tactic => `(tactic|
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

private def F : Expr := .const 200 [.zero]

section
variable {G : Context}

theorem listType (s : Slots G) : Core.Check G.1 G.2 LB (.sort L) := by
  have f : Core.Check G.1 G.2 F (.pi (.sort L) (.sort L)) :=
    baseFull (.check_const _ _ 0 _ _ _ rfl s.list (by levelZero) ⟨rfl,rfl⟩)
  exact appCheck (Γ := G) (B := .sort L) f (fixedConst s.uint8 rfl rfl rfl)
    rfl (by decide) ⟨rfl,rfl⟩

theorem typedNil (s : Slots G) : Core.Check G.1 G.2 nil LB := by
  have f : Core.Check G.1 G.2 (.const 209 [.zero]) (.pi (.sort L) (.app F (.bvar 0))) :=
    baseFull (.check_const _ _ 0 _ _ _ rfl s.nil (by levelZero) ⟨rfl,rfl⟩)
  exact appCheck (Γ := G) (B := .app F (.bvar 0)) f (fixedConst s.uint8 rfl rfl rfl)
    rfl (by decide) ⟨rfl,rfl⟩

theorem typedCons (s : Slots G) {x xs : Expr} (head : Core.Check G.1 G.2 x B)
    (tail : Core.Check G.1 G.2 xs LB) (clx : x.lbr = 0) (cls : xs.lbr = 0) :
    Core.Check G.1 G.2 (cons x xs) LB := by
  have f : Core.Check G.1 G.2 (.const 210 [.zero])
      (.pi (.sort L) (.pi (.bvar 0) (.pi (.app F (.bvar 1)) (.app F (.bvar 2))))) :=
    baseFull (.check_const _ _ 0 _ _ _ rfl s.cons (by levelZero) ⟨rfl,rfl⟩)
  have f₁ := appCheck (Γ := G) f (fixedConst s.uint8 rfl rfl rfl) rfl (by decide) ⟨rfl,rfl⟩
  have f₂ := appCheck (Γ := G) (B := .pi LB LB) f₁ head clx (by decide)
    ⟨by simp [Expr.lbr,B,clx],rfl⟩
  exact appCheck (Γ := G) (B := LB) f₂ tail cls (by decide)
    ⟨by simp [Expr.lbr,B,clx,cls],rfl⟩

private def decLe (x y : Expr) := apps (.const 177 []) [x,y]
private def iteAt : Expr :=
  .pi (.sort L) (.pi P (.pi (dec (.bvar 0)) (.pi (.bvar 2) (.pi (.bvar 3) (.bvar 4)))))

theorem typedTest (s : Slots G) {x a b : Expr} {k : Nat}
    (tx : Core.Check G.1 G.2 x N) (bk : natBounded k)
    (ta : Core.Check G.1 G.2 a LB) (tb : Core.Check G.1 G.2 b LB)
    (cx : x.lbr = 0) (ca : a.lbr = 0) (cb : b.lbr = 0) :
    Core.Check G.1 G.2 (test x k a b) LB := by
  have lc : (numeral k).lbr = 0 := by simp [numeral,apps,N,Expr.lbr]
  have nk := NatWitnessOfNat.numeralTyped s.nums bk s.natName s.natSupport
  have tp := NatDec.typeLe s.order.dec.le tx nk cx lc
  have qp : (NatDec.leApp x (numeral k)).lbr = 0 := by
    simp [NatDec.leApp,apps,N,Expr.lbr,cx,lc]
  have q₁ : Core.Check G.1 G.2 (.app (.const 177 []) x) (.pi N (dec (NatDec.leApp x (.bvar 0)))) :=
    appCheck (Γ := G) (B := .pi N (dec (NatDec.leApp (.bvar 1) (.bvar 0))))
      (fixedConst s.order.decLe rfl rfl rfl) tx cx (by decide)
      ⟨by simp [Expr.lbr,cx],by change max 0 (max x.lbr 1 - 1) = 0; simp [cx]⟩
  have px := NatDivMatch.plugSelf [numeral k] x 0 (by omega)
  have ex : plug [numeral k] 0 (dec (NatDec.leApp x (.bvar 0))) = dec (NatDec.leApp x (numeral k)) := by
    simp [NatDec.leApp,dec,apps,plug,N,px]
  have q₂ : Core.Check G.1 G.2 (decLe x (numeral k)) (dec (NatDec.leApp x (numeral k))) := by
    rw [← ex]
    exact appCheck (Γ := G) (B := dec (NatDec.leApp x (.bvar 0))) q₁ nk lc
      (by simp [NatDec.leApp,dec,apps,N,Expr.lbr,cx])
      ⟨by simp [Expr.lbr,cx,lc],by rw [ex]; exact qp⟩
  have c₂ : (decLe x (numeral k)).lbr = 0 := by simp [decLe,apps,Expr.lbr,cx,lc]
  have i : Core.Check G.1 G.2 (.const 132 [L]) iteAt :=
    baseFull (.check_const _ _ 0 _ _ _ rfl s.ite (by unfold iteAt; levelZero) ⟨rfl,rfl⟩)
  have i₁ := appCheck (Γ := G) i (listType s) rfl (by decide) ⟨rfl,rfl⟩
  have i₂ := appCheck (Γ := G) (B := .pi (dec (.bvar 0)) (.pi LB (.pi LB LB))) i₁ tp qp
    (by decide) ⟨by simp [Expr.lbr,qp,LB,B],by simp [Expr.lbr,dec,qp,LB,B,plug]⟩
  have i₃ := appCheck (Γ := G) (B := .pi LB (.pi LB LB)) i₂ q₂ c₂ (by decide)
    ⟨by simp [Expr.lbr,qp,c₂,LB,B],rfl⟩
  have i₄ := appCheck (Γ := G) (B := .pi LB LB) i₃ ta ca (by decide)
    ⟨by simp [Expr.lbr,qp,c₂,ca,LB,B],rfl⟩
  exact appCheck (Γ := G) (B := LB) i₄ tb cb (by decide)
    ⟨by simp [Expr.lbr,qp,cx,lc,ca,cb,LB,B,apps],rfl⟩

theorem typedByte (s : Slots G) {x : Expr} (tx : Core.Check G.1 G.2 x N) (cl : x.lbr = 0) :
    Core.Check G.1 G.2 (byte x) B :=
  appCheck (Γ := G) (B := B) (fixedConst s.ofNat rfl rfl rfl) tx cl (by decide)
    ⟨by simp [Expr.lbr,cl],rfl⟩

private def ch := Expr.fvar 0 C
private def x := code ch

theorem typedCode (s : Slots G) : Core.Check G.1 G.2 x N := by
  have a : Core.Check G.1 G.2 ch C := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
  have cv := appCheck (Γ := G) (A := C) (B := U) (fixedConst s.val rfl rfl rfl)
    a rfl (by decide) ⟨rfl,rfl⟩
  exact appCheck (Γ := G) (A := U) (B := N) (fixedConst s.toNat rfl rfl rfl)
    cv rfl (by decide) ⟨rfl,rfl⟩

local macro "typeBytes" slots:ident : tactic => `(tactic|
  (repeat' first
  | apply typedTest $slots <;> try rfl <;> try (unfold natBounded; decide)
  | apply typedCons $slots <;> try rfl
  | exact typedNil $slots
  | apply typedByte $slots <;> try rfl
  | apply NatWitnessBinary.checked ($slots).nat ($slots).add <;> try rfl
  | apply NatWitnessBinary.checked ($slots).nat ($slots).div <;> try rfl
  | apply NatWitnessBinary.checked ($slots).nat ($slots).mod <;> try rfl
  | exact typedCode $slots
  | exact NatWitnessOfNat.numeralTyped ($slots).nums (by unfold natBounded; decide)
      ($slots).natName ($slots).natSupport))

theorem typedBytes (s : Slots G) : Core.Check G.1 G.2 (bytes x) LB := by
  unfold bytes residual plus divide modulo
  typeBytes s
  all_goals unfold natBounded <;> decide

theorem checked (s : Slots G) : Core.Check G.1 G.2 value type := by
  have h : Core.Check G.1 G.2 (.letE N (code ch) (bytes (.bvar 0))) LB :=
    NatWitnessBitwise.checkLet (checkN s.nat) rfl (typedCode s)
      (by change Core.Check G.1 G.2 (bytes x) LB; exact typedBytes s) rfl (by decide) ⟨rfl,rfl⟩
  exact lamCheck (Γ := G) (D := C) (d := 0) (b := .letE N (code (.bvar 0)) (bytes (.bvar 0)))
    (T := LB) (l := L) (fixedConst s.char rfl rfl rfl) h (by decide) ⟨rfl,rfl⟩
    (by simp [agrees,Example.bind,LB,B]) (by decide)

theorem step {auth : Point → Prop} (s : Slots G) (fresh : Fresh G 373) (matched : auth point) :
    PointStep auth G point (publishPoint G point) := by
  refine .admit fresh matched ⟨rfl,rfl,by decide⟩ L
    ⟨_,piCheck (Γ := G) (A := C) (B := LB) (fixedConst s.char rfl rfl rfl)
      (listType s) (.limax_same _) rfl,.inl rfl⟩ ?_ (fun _ h => nomatch h)
  intro body h
  obtain rfl := Option.some.inj h
  exact ⟨⟨rfl,rfl,by decide⟩,type,checked s,.inl rfl⟩

end

private def ref : Reserved.History := fun i =>
  let A := ConLeche.Name.str .anonymous
  let Ls := ConLeche.listName
  match i with
  | 0 => some ConLeche.natName
  | 31 => some ((A "OfNat").str "ofNat")
  | 32 => some (A "instOfNatNat")
  | 74 => some ((A "LE").str "le")
  | 75 => some (A "instLENat")
  | 96 => some (A "instAddNat")
  | 100 => some ((A "HAdd").str "hAdd")
  | 101 => some (A "instHAdd")
  | 132 => some (A "ite")
  | 144 => some (ConLeche.natName.str "instDiv")
  | 148 => some ((A "HDiv").str "hDiv")
  | 149 => some (A "instHDiv")
  | 177 => some (ConLeche.natName.str "decLe")
  | 200 => some Ls
  | 201 => some ConLeche.charName
  | 209 => some ConLeche.listNilName
  | 210 => some ConLeche.listConsName
  | 284 => some (A "UInt8")
  | 304 => some (ConLeche.natName.str "instMod")
  | 308 => some ((A "HMod").str "hMod")
  | 309 => some (A "instHMod")
  | 332 => some ((A "UInt32").str "toNat")
  | 371 => some StringWitnessCharVal.name
  | 372 => some ((A "UInt8").str "ofNat")
  | _ => none

theorem matched : Reserved.pointMatches ref point = true := by decide

end VLean.TermAdmission.StringWitnessUtf8Char
