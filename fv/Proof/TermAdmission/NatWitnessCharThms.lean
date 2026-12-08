/- The three proxy theorems of the `Char.ofNat` cone: `isValidChar_UInt32` (witness 348, theorem 347),
`Char.ofNat._proof_1` (witness 352, theorem 351) and `Char.ofNat._proof_2` (witness 354, theorem 353). A theorem's
address commits to its type only, so each is a separately named axiom of the exact proposition with the theorem
declaration reading it. -/
import Proof.TermAdmission.NatWitnessDecInst

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace VLean.TermAdmission.NatWitnessCharThms
open Core Core.Admission Core.Families Core.Families.Example CoreSoundness
open Core.Recursive (baseFull)
open Core.Families.Example.Natural (N)
open NatAddWitness.PProdBlock (piAt)
open NatLeFamily (constAt fvarChecked)
open NatDec (ltApp)
open NatWitnessOfNat (numeral)
open NatWitnessCharOfNat

private abbrev one : Level := .succ .zero
private abbrev pr : Expr := .sort .zero

/-! ## Generic proxy steps -/

def witnessPointOf (ax : Nat) (nm : ConLeche.Name) (type : Expr) : Point := ⟨ax,nm.str "witness",0,type,.axiomDecl⟩
def thmPointOf (i ax : Nat) (nm : ConLeche.Name) (type : Expr) : Point := ⟨i,nm,0,type,.theoremDecl (.const ax [])⟩

theorem witnessStepOf {G : Context} {auth : Point → Prop} {ax : Nat} {nm : ConLeche.Name} {type : Expr}
    (closed : Closed 0 type) (formed : HasSort G type .zero) (fresh : Fresh G ax)
    (matched : auth (witnessPointOf ax nm type)) :
    PointStep auth G (witnessPointOf ax nm type) (publishPoint G (witnessPointOf ax nm type)) :=
  .admit fresh matched closed .zero formed (fun _ h => nomatch h) (fun _ h => nomatch h)

theorem thmStepOf {G : Context} {auth : Point → Prop} {i ax : Nat} {nm : ConLeche.Name} {type : Expr}
    (closed : Closed 0 type) (formed : HasSort G type .zero) (witness : G.1.constType ax 0 type 0)
    (fresh : Fresh G i) (matched : auth (thmPointOf i ax nm type)) :
    PointStep auth G (thmPointOf i ax nm type) (publishPoint G (thmPointOf i ax nm type)) := by
  refine .admit fresh matched closed .zero formed ?_ (fun _ _ => rfl)
  intro v h
  obtain rfl := Option.some.inj h
  refine ⟨⟨rfl,rfl,by simp [exprLpb]⟩,type,?_,.inl rfl⟩
  exact constAt witness closed.1 (Nat.le_zero.mp closed.2.2) closed.2.1

/-! ## `_private.Init.Prelude.0.isValidChar_UInt32` -/

def boundName : ConLeche.Name :=
  (((ConLeche.Name.str .anonymous "_private").str "Init").str "Prelude").num 0 |>.str "isValidChar_UInt32"
def boundWitness : Point := witnessPointOf validU32Axiom boundName auxPrivateType
def boundThm : Point := thmPointOf validU32Slot validU32Axiom boundName auxPrivateType

/-- What the bound's type reads: the order on `Nat`, `Nat.isValidChar` and `UInt32.size`. -/
structure BoundReads (G : Context) : Prop where
  lt : NatWitnessFin.Needs G
  validC : G.1.constType 333 0 NatWitnessValidChar.natType 0
  sizeT : G.1.constType 330 0 N 0

theorem boundClosed : Closed 0 auxPrivateType :=
  ⟨by decide,by decide,by simp [auxPrivateType,valid,ltApp,apps,chr,exprLpb,lpb,N]⟩

theorem boundFormed {G : Context} (s : BoundReads G) : HasSort G auxPrivateType .zero := by
  have v : Core.Check G.1 G.2 (valid n0) pr :=
    appCheck (Γ := G) (A := N) (constAt s.validC rfl rfl rfl) typeN0 rfl (by decide) ⟨rfl,rfl⟩
  have b : Core.Check G.1 G.2 (ltApp n0 (.const 330 [])) pr :=
    NatWitnessFin.typeLt s.lt typeN0 (constAt s.sizeT rfl rfl rfl) rfl rfl
  have p1 := piAt (Γ := G) (d := 1) (A := valid n0) (B := ltApp n0 (.const 330 [])) (k := .zero) v b
    (.limax_zero_l _) (by decide) (by decide) (by simp [Example.plug,Example.bind,n0,N,valid,ltApp,apps]) (by decide)
  exact ⟨_,piAt (Γ := G) (d := 0) (A := N) (k := .zero) (constAt s.lt.nat rfl rfl rfl) p1 (.limax_zero_r _)
    (by decide) (by decide) (by simp [Example.plug,Example.bind,n0,N,valid,ltApp,apps]) (by decide),.inl rfl⟩

/-! ## `Char.ofNat._proof_1` -/

def p1Name : ConLeche.Name := ((ConLeche.Name.str .anonymous "Char").str "ofNat").str "_proof_1"
def p1Witness : Point := witnessPointOf proof1Axiom p1Name proof1Type
def p1Thm : Point := thmPointOf proof1Slot proof1Axiom p1Name proof1Type

/-- What `0 < 2 ^ 32` reads: the order on `Nat`, the numerals and the typed `2 ^ n`. -/
structure P1Reads (G : Context) : Prop where
  lt : NatWitnessFin.Needs G
  numerals : NatWitnessOfNat.NumeralSlots G
  natAddress : G.1.natAddress 0 = true
  natSupport : Core.NatSlots G.1
  pow : NatWitnessBitVec.PowSlots G

theorem p1Closed : Closed 0 proof1Type :=
  ⟨by decide,by decide,by simp [proof1Type,ltApp,apps,numeral,NatWitnessBitVec.powTwo,exprLpb,lpb,N]⟩

theorem p1Formed {G : Context} (s : P1Reads G) : HasSort G proof1Type .zero := by
  have n0' : Core.Check G.1 G.2 (numeral 0) N :=
    NatWitnessOfNat.numeralTyped s.numerals (by unfold natBounded; decide) s.natAddress s.natSupport
  have n32 : Core.Check G.1 G.2 (numeral 32) N :=
    NatWitnessOfNat.numeralTyped s.numerals (by unfold natBounded; decide) s.natAddress s.natSupport
  exact ⟨_,NatWitnessFin.typeLt s.lt n0' (NatWitnessBitVec.powTypedAt s.pow n32 (numLbr 32)) (numLbr 0)
    (by simp [NatWitnessBitVec.powTwo,apps,numeral,N,Expr.lbr]),.inl rfl⟩

/-! ## `Char.ofNat._proof_2` -/

def p2Name : ConLeche.Name := ((ConLeche.Name.str .anonymous "Char").str "ofNat").str "_proof_2"
def p2Witness : Point := witnessPointOf proof2Axiom p2Name proof2Type
def p2Thm : Point := thmPointOf proof2Slot proof2Axiom p2Name proof2Type

def xx : Expr := .app (.const 332 []) u32Zero

/-- What `Char.ofNat._proof_2` reads: the numerals, `And` and `Or`, the order on `Nat`, the default value. -/
structure P2Reads (G : Context) : Prop where
  lt : NatWitnessFin.Needs G
  numerals : NatWitnessOfNat.NumeralSlots G
  natAddress : G.1.natAddress 0 = true
  natSupport : Core.NatSlots G.1
  andFormer : G.1.constType 334 0 NatWitnessAnd.formerType 0
  orFormer : G.1.constType 337 0 NatWitnessOr.formerType 0
  ofBitVec : G.1.constType 325 0 NatWitnessUInt32.ctorType 0
  ofNatLT : G.1.constType 329 0 NatWitnessBitVecOps.ofNatLTType 0
  proof1 : G.1.constType proof1Slot 0 proof1Type 0
  toNatC : G.1.constType 332 0 NatWitnessBitVecOps.u32ToNatType 0

section P2
variable {G : Context}

theorem tNumP2 (s : P2Reads G) (k : Nat) (b : natBounded k) : Core.Check G.1 G.2 (numeral k) N :=
  NatWitnessOfNat.numeralTyped s.numerals b s.natAddress s.natSupport

theorem tUZero (s : P2Reads G) : Core.Check G.1 G.2 u32Zero (.const 214 []) := by
  have a1 := appCheck (Γ := G) (A := N) (constAt s.ofNatLT rfl rfl rfl) (tNumP2 s 32 (by unfold natBounded; decide))
    (numLbr 32) (by decide) ⟨by decide,by decide⟩
  have a2 := appCheck (Γ := G) (A := N) a1 (tNumP2 s 0 (by unfold natBounded; decide)) (numLbr 0) (by decide)
    ⟨by decide,by decide⟩
  have a3 := appCheck (Γ := G) (A := proof1Type) a2 (constAt s.proof1 rfl rfl rfl) (by decide) (by decide)
    ⟨by decide,by decide⟩
  exact appCheck (Γ := G) (A := NatWitnessUInt32.bv32) (constAt s.ofBitVec rfl rfl rfl) a3 (by decide)
    (by decide) ⟨by decide,by decide⟩

theorem tXX (s : P2Reads G) : Core.Check G.1 G.2 xx N :=
  appCheck (Γ := G) (A := .const 214 []) (constAt s.toNatC rfl rfl rfl) (tUZero s) (by decide) (by decide)
    ⟨by decide,by decide⟩

theorem p2Formed (s : P2Reads G) : HasSort G proof2Type .zero := by
  have lx : xx.lbr = 0 := by decide
  have tA := NatWitnessFin.typeLt s.lt (tXX s) (tNumP2 s 55296 (by unfold natBounded; decide)) lx (numLbr 55296)
  have tP := NatWitnessFin.typeLt s.lt (tNumP2 s 57343 (by unfold natBounded; decide)) (tXX s) (numLbr 57343) lx
  have tQ := NatWitnessFin.typeLt s.lt (tXX s) (tNumP2 s 1114112 (by unfold natBounded; decide)) lx (numLbr 1114112)
  have a1 := appCheck (Γ := G) (A := pr) (constAt s.andFormer rfl rfl rfl) tP (by decide) (by decide)
    ⟨by decide,by decide⟩
  have a2 := appCheck (Γ := G) (A := pr) a1 tQ (by decide) (by decide) ⟨by decide,by decide⟩
  have o1 := appCheck (Γ := G) (A := pr) (constAt s.orFormer rfl rfl rfl) tA (by decide) (by decide)
    ⟨by decide,by decide⟩
  exact ⟨_,appCheck (Γ := G) (A := pr) o1 a2 (by decide) (by decide) ⟨by decide,by decide⟩,.inl rfl⟩

theorem p2Closed : Closed 0 proof2Type :=
  ⟨by decide,by decide,by simp [proof2Type,orE,andE,pA,pP,pQ,ltApp,apps,numeral,u32Zero,bvZero,proofOne,exprLpb,lpb,N]⟩

end P2

/-! ## The six declarations -/

section Steps
variable {G : Context} {auth : Point → Prop}

theorem boundWitnessStep (s : BoundReads G) (fresh : Fresh G validU32Axiom) (matched : auth boundWitness) :
    PointStep auth G boundWitness (publishPoint G boundWitness) :=
  witnessStepOf boundClosed (boundFormed s) fresh matched

theorem boundThmStep (s : BoundReads G) (witness : G.1.constType validU32Axiom 0 auxPrivateType 0)
    (fresh : Fresh G validU32Slot) (matched : auth boundThm) : PointStep auth G boundThm (publishPoint G boundThm) :=
  thmStepOf boundClosed (boundFormed s) witness fresh matched

theorem p1WitnessStep (s : P1Reads G) (fresh : Fresh G proof1Axiom) (matched : auth p1Witness) :
    PointStep auth G p1Witness (publishPoint G p1Witness) :=
  witnessStepOf p1Closed (p1Formed s) fresh matched

theorem p1ThmStep (s : P1Reads G) (witness : G.1.constType proof1Axiom 0 proof1Type 0)
    (fresh : Fresh G proof1Slot) (matched : auth p1Thm) : PointStep auth G p1Thm (publishPoint G p1Thm) :=
  thmStepOf p1Closed (p1Formed s) witness fresh matched

theorem p2WitnessStep (s : P2Reads G) (fresh : Fresh G proof2Axiom) (matched : auth p2Witness) :
    PointStep auth G p2Witness (publishPoint G p2Witness) :=
  witnessStepOf p2Closed (p2Formed s) fresh matched

theorem p2ThmStep (s : P2Reads G) (witness : G.1.constType proof2Axiom 0 proof2Type 0)
    (fresh : Fresh G proof2Slot) (matched : auth p2Thm) : PointStep auth G p2Thm (publishPoint G p2Thm) :=
  thmStepOf p2Closed (p2Formed s) witness fresh matched

end Steps

/-- The exported names of every slot the three theorem types read. -/
def names : Reserved.History := fun i =>
  let root := ConLeche.Name.str .anonymous
  if i = 0 then some (root "Nat")
  else if i = 31 then some ((root "OfNat").str "ofNat")
  else if i = 32 then some (root "instOfNatNat")
  else if i = 79 then some ((root "LT").str "lt")
  else if i = 80 then some (root "instLTNat")
  else if i = 313 then some (root "instNatPowNat")
  else if i = 317 then some (root "instPowNat")
  else if i = 321 then some ((root "HPow").str "hPow")
  else if i = 322 then some (root "instHPow")
  else if i = 325 then some ((root "UInt32").str "ofBitVec")
  else if i = 329 then some ((root "BitVec").str "ofNatLT")
  else if i = 330 then some ((root "UInt32").str "size")
  else if i = 332 then some ((root "UInt32").str "toNat")
  else if i = 333 then some ((root "Nat").str "isValidChar")
  else if i = 334 then some (root "And")
  else if i = 337 then some (root "Or")
  else if i = proof1Slot then some (p1Name) else none

theorem boundMatched : Reserved.pointMatches names boundThm = true := by decide
theorem p1Matched : Reserved.pointMatches names p1Thm = true := by decide
theorem p2Matched : Reserved.pointMatches names p2Thm = true := by decide

end VLean.TermAdmission.NatWitnessCharThms
