/- The exported modulus and constructors that make a byte from a natural. -/
import Proof.TermAdmission.StringWitnessUtf8Char
import Proof.TermAdmission.NatWitnessCharThms

set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace VLean.TermAdmission.StringWitnessUInt8Points
open Core Core.Admission Core.Families Core.Families.Example
open Core.Recursive (baseFull)
open Core.Families.Example.Natural (N L)
open NatAddWitnessCases (NatSlots checkN fixedConst)
open NatAddWitness.PUnitBlock (piAt)
open EqualityElimination (lamCheck)
open NatWitnessCharThms (witnessPointOf thmPointOf witnessStepOf thmStepOf)
open NatWitnessOfNat (numeral)
open NatWitnessPairRecursion (modulo modPin)
open NatWitnessBitVec (powTwo finPow powTypedAt)
open NatDec (ltApp)
open StringWitnessUtf8Char (B)

private abbrev P : Expr := .sort .zero
def Z := numeral 0
def pos (a : Expr) := ltApp Z a
def col (a : Expr) := Expr.app (.const 289 []) a
def bv (a : Expr) := Expr.app (.const 280 []) a

def modType : Expr := .pi N (.pi N (.pi (pos (.bvar 0))
  (ltApp (modulo (.bvar 2) (.bvar 1)) (.bvar 1))))
def modName : ConLeche.Name := ConLeche.natName.str "mod_lt"
def modWitness := witnessPointOf 375 modName modType
def modPoint := thmPointOf 374 375 modName modType

def finType : Expr := .pi N (.pi (pos (.bvar 0)) (.pi N (col (.bvar 2))))
def finValue : Expr := .lam N (.lam (pos (.bvar 0)) (.lam N (apps (.const 290 [])
  [.bvar 2,modulo (.bvar 0) (.bvar 2),apps (.const 374 []) [.bvar 0,.bvar 2,.bvar 1]])))
def finName : ConLeche.Name := ((ConLeche.Name.str .anonymous "Fin").str "Internal").str "ofNat"
def finPoint : Point := ⟨376,finName,0,finType,.definition finValue⟩

def proofType : Expr := .pi N (pos (powTwo (.bvar 0)))
def proofName : ConLeche.Name := ((ConLeche.Name.str .anonymous "BitVec").str "ofNat").str "_proof_1"
def proofWitness := witnessPointOf 378 proofName proofType
def proofPoint := thmPointOf 377 378 proofName proofType

def bitType : Expr := .pi N (.pi N (bv (.bvar 1)))
def bitValue : Expr := .lam N (.lam N (apps (.const 293 [])
  [.bvar 1,apps (.const 376 []) [powTwo (.bvar 1),.app (.const 377 []) (.bvar 1),.bvar 0]]))
def bitName : ConLeche.Name := (ConLeche.Name.str .anonymous "BitVec").str "ofNat"
def bitPoint : Point := ⟨379,bitName,0,bitType,.definition bitValue⟩

def eight := numeral 8
def byteType : Expr := .pi N B
def byteValue : Expr := .lam N (.app (.const 285 []) (apps (.const 379 []) [eight,.bvar 0]))
def byteName : ConLeche.Name := (ConLeche.Name.str .anonymous "UInt8").str "ofNat"
def bytePoint : Point := ⟨372,byteName,0,byteType,.definition byteValue⟩

structure ModSlots (G : Context) : Prop where
  nat : NatSlots G
  lt : NatWitnessFin.Needs G
  mod : NatWitnessBinary.Slots G modPin 300 305 81
  zero : Core.Check G.1 G.2 Z N

structure FinSlots (G : Context) : Prop where
  basis : ModSlots G
  fin : G.1.constType 289 0 NatWitnessFin.formerType 0
  ctor : G.1.constType 290 0 NatWitnessFin.ctorType 0
  modThm : G.1.constType 374 0 modType 0

structure PowSlots (G : Context) : Prop where
  nat : NatSlots G
  lt : NatWitnessFin.Needs G
  pow : NatWitnessBitVec.PowSlots G
  zero : Core.Check G.1 G.2 Z N

structure BitSlots (G : Context) : Prop where
  basis : PowSlots G
  bv : G.1.constType 280 0 NatWitnessBitVec.formerType 0
  ctor : G.1.constType 293 0 NatWitnessBitVec.ctorType 0
  fin : G.1.constType 376 0 finType 0
  proof : G.1.constType 377 0 proofType 0

structure ByteSlots (G : Context) : Prop where
  nat : NatSlots G
  eightTyped : Core.Check G.1 G.2 eight N
  byte : G.1.constType 284 0 (.sort L) 0
  ctor : G.1.constType 285 0 (.pi (bv eight) B) 0
  bitOfNat : G.1.constType 379 0 bitType 0

private def x := Expr.fvar 0 N
private def y := Expr.fvar 1 N
private def p := Expr.fvar 1 (pos x)
private def z := Expr.fvar 2 N

local macro "closePi" "(" i:term "," d:term "," b:term "," w:term ")" : term => `(
  piAt (d := $i) (k := $w) $d $b (by first | exact .limax_same _ | exact .limax_zero_l _ | exact .limax_zero_r _)
    (by decide) (by decide) rfl (by decide))
local macro "closeLam" "(" i:term "," d:term "," b:term "," w:term "," a:term ")" : term => `(
  lamCheck (d := $i) (b := $a) (l := $w) $d $b (by decide) ⟨rfl,rfl⟩
    (by first | decide | simp [agrees,Example.bind,Example.plug,N,B,col,bv,Expr.lbr,modulo,NatWitnessBinary.call,powTwo,finPow,NatWitnessBitVec.F,NatWitnessBitVec.Fn,ltApp,apps,NatWitnessFin.F,pos,Z,numeral,x,y,z,p] <;> decide) (by decide))
local macro "ap" "(" f:term "," x:term ")" : term => `(appCheck $f $x rfl (by decide) ⟨rfl,rfl⟩)

section
variable {G : Context}

private theorem localNat (i : Nat) : Core.Check G.1 G.2 (.fvar i N) N :=
  baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)

private theorem typePos (lt : NatWitnessFin.Needs G) (zero : Core.Check G.1 G.2 Z N)
    {a : Expr} (h : Core.Check G.1 G.2 a N) (cl : a.lbr = 0) :
    Core.Check G.1 G.2 (pos a) P := NatWitnessFin.typeLt lt zero h rfl cl

theorem modFormed (s : ModSlots G) : HasSort G modType .zero := by
  have n := checkN s.nat
  have a : Core.Check G.1 G.2 (modulo x y) N :=
    NatWitnessBinary.checked s.nat s.mod (localNat 0) (localNat 1) rfl rfl
  have pr := typePos s.lt s.zero (localNat (G := G) 1) rfl
  have lt := NatWitnessFin.typeLt s.lt a (localNat 1) rfl rfl
  have p₂ := closePi(2,pr,lt,.zero)
  have p₁ := closePi(1,n,p₂,.zero)
  exact ⟨_,closePi(0,n,p₁,.zero),.inl rfl⟩

theorem modWitnessStep {auth : Point → Prop} (s : ModSlots G) (f : Fresh G 375) (a : auth modWitness) :
    PointStep auth G modWitness (publishPoint G modWitness) :=
  witnessStepOf ⟨rfl,rfl,by decide⟩ (modFormed s) f a

theorem modStep {auth : Point → Prop} (s : ModSlots G) (r : G.1.constType 375 0 modType 0)
    (f : Fresh G 374) (a : auth modPoint) : PointStep auth G modPoint (publishPoint G modPoint) :=
  thmStepOf ⟨rfl,rfl,by decide⟩ (modFormed s) r f a

theorem finFormed (s : FinSlots G) : HasSort G finType L := by
  have n := checkN s.basis.nat
  have v : Core.Check G.1 G.2 (col x) (.sort L) := ap(fixedConst s.fin rfl rfl rfl,(localNat 0))
  have f₂ := closePi(2,n,v,L)
  have f₁ := closePi(1,typePos s.basis.lt s.basis.zero (localNat 0) rfl,f₂,L)
  exact ⟨_,closePi(0,n,f₁,L),.inl rfl⟩

theorem finChecked (s : FinSlots G) : Core.Check G.1 G.2 finValue finType := by
  have n := checkN s.basis.nat
  have tx : Core.Check G.1 G.2 x N := localNat 0
  have tz : Core.Check G.1 G.2 z N := localNat 2
  have tp : Core.Check G.1 G.2 p (pos x) := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
  have tm : Core.Check G.1 G.2 (modulo z x) N :=
    NatWitnessBinary.checked s.basis.nat s.basis.mod tz tx rfl rfl
  have q₁ := ap(fixedConst s.modThm rfl rfl rfl,tz)
  have q₂ := ap(q₁,tx)
  have q₃ := ap(q₂,tp)
  have f₁ := ap(fixedConst s.ctor rfl rfl rfl,tx)
  have f₂ := ap(f₁,tm)
  have f₃ := ap(f₂,q₃)
  change Core.Check G.1 G.2 (apps (.const 290 []) [x,modulo z x,apps (.const 374 []) [z,x,p]]) (col x) at f₃
  have l₂ := closeLam(2,n,f₃,L,bind 2 0 (apps (.const 290 []) [x,modulo z x,apps (.const 374 []) [z,x,p]]))
  have l₁ := closeLam(1,typePos s.basis.lt s.basis.zero tx rfl,l₂,.zero,
    bind 1 0 (.lam N (bind 2 0 (apps (.const 290 []) [x,modulo z x,apps (.const 374 []) [z,x,p]]))))
  exact closeLam(0,n,l₁,L,
    bind 0 0 (.lam (pos x) (bind 1 0 (.lam N (bind 2 0
      (apps (.const 290 []) [x,modulo z x,apps (.const 374 []) [z,x,p]]))))))

theorem proofFormed (s : PowSlots G) : HasSort G proofType .zero := by
  have n := checkN s.nat
  have p := typePos s.lt s.zero (powTypedAt s.pow (localNat 0) rfl) rfl
  exact ⟨_,closePi(0,n,p,.zero),.inl rfl⟩

theorem proofWitnessStep {auth : Point → Prop} (s : PowSlots G) (f : Fresh G 378) (a : auth proofWitness) :
    PointStep auth G proofWitness (publishPoint G proofWitness) :=
  witnessStepOf ⟨rfl,rfl,by decide⟩ (proofFormed s) f a

theorem proofStep {auth : Point → Prop} (s : PowSlots G) (r : G.1.constType 378 0 proofType 0)
    (f : Fresh G 377) (a : auth proofPoint) : PointStep auth G proofPoint (publishPoint G proofPoint) :=
  thmStepOf ⟨rfl,rfl,by decide⟩ (proofFormed s) r f a

theorem bitFormed (s : BitSlots G) : HasSort G bitType L := by
  have n := checkN s.basis.nat
  have v : Core.Check G.1 G.2 (bv x) (.sort L) := ap(fixedConst s.bv rfl rfl rfl,(localNat 0))
  have f₁ := closePi(1,n,v,L)
  exact ⟨_,closePi(0,n,f₁,L),.inl rfl⟩

theorem bitChecked (s : BitSlots G) : Core.Check G.1 G.2 bitValue bitType := by
  have n := checkN s.basis.nat
  have tx : Core.Check G.1 G.2 x N := localNat 0
  have ty : Core.Check G.1 G.2 y N := localNat 1
  have pow := powTypedAt s.basis.pow tx rfl
  have hp := ap(fixedConst s.proof rfl rfl rfl,tx)
  have f₁ := ap(fixedConst s.fin rfl rfl rfl,pow)
  have f₂ := ap(f₁,hp)
  have f₃ := ap(f₂,ty)
  have h₁ := ap(fixedConst s.ctor rfl rfl rfl,tx)
  have h₂ := ap(h₁,f₃)
  change Core.Check G.1 G.2 (apps (.const 293 []) [x,apps (.const 376 [])
    [powTwo x,.app (.const 377 []) x,y]]) (bv x) at h₂
  have l₁ := closeLam(1,n,h₂,L,
    bind 1 0 (apps (.const 293 []) [x,apps (.const 376 []) [powTwo x,.app (.const 377 []) x,y]]))
  exact closeLam(0,n,l₁,L,
    bind 0 0 (.lam N (bind 1 0 (apps (.const 293 []) [x,apps (.const 376 []) [powTwo x,.app (.const 377 []) x,y]]))))

theorem byteFormed (s : ByteSlots G) : HasSort G byteType L :=
  ⟨_,piCheck (Γ := G) (A := N) (B := B) (checkN s.nat) (fixedConst s.byte rfl rfl rfl)
    (.limax_same _) rfl,.inl rfl⟩

theorem byteChecked (s : ByteSlots G) : Core.Check G.1 G.2 byteValue byteType := by
  have n := checkN s.nat
  have f₁ := ap(fixedConst s.bitOfNat rfl rfl rfl,s.eightTyped)
  have f₂ := ap(f₁,(localNat 0))
  have h := ap(fixedConst s.ctor rfl rfl rfl,f₂)
  exact closeLam(0,n,h,L,.app (.const 285 []) (apps (.const 379 []) [eight,.bvar 0]))

local macro "admitBytePoint" "(" formed:term "," checked:term "," fresh:term "," matched:term "," value:term ")" : tactic => `(tactic|
  (refine .admit $fresh $matched ⟨rfl,rfl,by decide⟩ L $formed ?_ (fun _ h => nomatch h)
   intro body h
   have eq : $value = body := Option.some.inj h
   subst body
   exact ⟨⟨rfl,rfl,by decide⟩,_,$checked,.inl rfl⟩))

theorem finStep {auth : Point → Prop} (s : FinSlots G) (f : Fresh G 376) (a : auth finPoint) :
    PointStep auth G finPoint (publishPoint G finPoint) := by
  admitBytePoint(finFormed s,finChecked s,f,a,finValue)

theorem bitStep {auth : Point → Prop} (s : BitSlots G) (f : Fresh G 379) (a : auth bitPoint) :
    PointStep auth G bitPoint (publishPoint G bitPoint) := by
  admitBytePoint(bitFormed s,bitChecked s,f,a,bitValue)

theorem byteStep {auth : Point → Prop} (s : ByteSlots G) (f : Fresh G 372) (a : auth bytePoint) :
    PointStep auth G bytePoint (publishPoint G bytePoint) := by
  admitBytePoint(byteFormed s,byteChecked s,f,a,byteValue)

end

private def ref : Reserved.History := fun i =>
  let A := ConLeche.Name.str .anonymous
  match i with
  | 0 => some ConLeche.natName
  | 31 => some ((A "OfNat").str "ofNat")
  | 32 => some (A "instOfNatNat")
  | 79 => some ((A "LT").str "lt")
  | 80 => some (A "instLTNat")
  | 280 => some (A "BitVec")
  | 284 => some (A "UInt8")
  | 285 => some ((A "UInt8").str "ofBitVec")
  | 289 => some (A "Fin")
  | 290 => some ((A "Fin").str "mk")
  | 293 => some ((A "BitVec").str "ofFin")
  | 304 => some (ConLeche.natName.str "instMod")
  | 308 => some ((A "HMod").str "hMod")
  | 309 => some (A "instHMod")
  | 313 => some (A "instNatPowNat")
  | 317 => some (A "instPowNat")
  | 321 => some ((A "HPow").str "hPow")
  | 322 => some (A "instHPow")
  | 374 => some modName
  | 376 => some finName
  | 377 => some proofName
  | 379 => some bitName
  | _ => none

theorem matched : Reserved.pointMatches ref modPoint = true ∧ Reserved.pointMatches ref finPoint = true ∧
    Reserved.pointMatches ref proofPoint = true ∧ Reserved.pointMatches ref bitPoint = true ∧
    Reserved.pointMatches ref bytePoint = true := by decide

end VLean.TermAdmission.StringWitnessUInt8Points
