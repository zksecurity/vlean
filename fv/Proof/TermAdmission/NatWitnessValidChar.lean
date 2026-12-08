/- `Nat.isValidChar` at slot 333 and `UInt32.isValidChar` at slot 215. The first is
`n < 55296 ∨ (57343 < n ∧ n < 1114112)` with the exported numerals, the second its pullback along
`UInt32.toNat`. -/
import Proof.TermAdmission.NatWitnessOr
import Proof.TermAdmission.NatWitnessBitVecOps

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace VLean.TermAdmission.NatWitnessValidChar
open Core Core.Admission Core.Families Core.Families.Example CoreSoundness
open Core.Recursive (baseFull)
open Core.Families.Example.Natural (N)
open NatAddWitness.PProdBlock (piAt)
open NatLeFamily (constAt fvarChecked)
open NatDec (ltApp)
open NatWitnessOfNat (numeral)

private abbrev one : Level := .succ .zero
private abbrev pr : Expr := .sort .zero
def n0 : Expr := .fvar 0 N

/-! `Nat.isValidChar` at slot 333. -/

def natType : Expr := .pi N pr
def natValue : Expr :=
  .lam N (.app (.app (.const 337 []) (ltApp (.bvar 0) (numeral 55296)))
    (.app (.app (.const 334 []) (ltApp (numeral 57343) (.bvar 0))) (ltApp (.bvar 0) (numeral 1114112))))
def natName : ConLeche.Name := (ConLeche.Name.str .anonymous "Nat").str "isValidChar"
def natPoint : Point := ⟨333,natName,0,natType,.definition natValue⟩

/-- What `Nat.isValidChar` reads: the order on `Nat`, the numerals, `Or` and `And`. -/
structure NatSlots (G : Context) : Prop where
  lt : NatWitnessFin.Needs G
  numerals : NatWitnessOfNat.NumeralSlots G
  natAddress : G.1.natAddress 0 = true
  natSupport : Core.NatSlots G.1
  orFormer : G.1.constType 337 0 NatWitnessOr.formerType 0
  andFormer : G.1.constType 334 0 NatWitnessAnd.formerType 0

section Nat
variable {G : Context}

theorem typeNumeral (s : NatSlots G) (n : Nat) (bounded : natBounded n) :
    Core.Check G.1 G.2 (numeral n) N :=
  NatWitnessOfNat.numeralTyped s.numerals bounded s.natAddress s.natSupport

private theorem numLbr (n : Nat) : (numeral n).lbr = 0 := by
  simp [numeral,apps,Expr.lbr,N]

theorem typeN0 : Core.Check G.1 G.2 n0 N := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)

theorem typeBody (s : NatSlots G) :
    Core.Check G.1 G.2
      (.app (.app (.const 337 []) (ltApp n0 (numeral 55296)))
        (.app (.app (.const 334 []) (ltApp (numeral 57343) n0)) (ltApp n0 (numeral 1114112)))) pr := by
  have b1 : natBounded 55296 := by unfold natBounded; decide
  have b2 : natBounded 57343 := by unfold natBounded; decide
  have b3 : natBounded 1114112 := by unfold natBounded; decide
  have t1 := NatWitnessFin.typeLt s.lt (typeN0 (G := G)) (typeNumeral s _ b1) rfl (numLbr _)
  have t2 := NatWitnessFin.typeLt s.lt (typeNumeral s _ b2) (typeN0 (G := G)) (numLbr _) rfl
  have t3 := NatWitnessFin.typeLt s.lt (typeN0 (G := G)) (typeNumeral s _ b3) rfl (numLbr _)
  have andC : Core.Check G.1 G.2 (.const 334 []) NatWitnessAnd.formerType := constAt s.andFormer rfl rfl rfl
  have orC : Core.Check G.1 G.2 (.const 337 []) NatWitnessOr.formerType := constAt s.orFormer rfl rfl rfl
  have a1 := appCheck (Γ := G) (A := pr) andC t2 (by simp [Expr.lbr,ltApp,apps,numeral,N,n0]) (by decide)
    ⟨by simp [Expr.lbr,ltApp,apps,numeral,N,n0],rfl⟩
  have a2 := appCheck (Γ := G) (A := pr) a1 t3 (by simp [Expr.lbr,ltApp,apps,numeral,N,n0]) (by decide)
    ⟨by simp [Expr.lbr,ltApp,apps,numeral,N,n0],rfl⟩
  have o1 := appCheck (Γ := G) (A := pr) orC t1 (by simp [Expr.lbr,ltApp,apps,numeral,N,n0]) (by decide)
    ⟨by simp [Expr.lbr,ltApp,apps,numeral,N,n0],rfl⟩
  exact appCheck (Γ := G) (A := pr) o1 a2 (by simp [Expr.lbr,ltApp,apps,numeral,N,n0]) (by decide)
    ⟨by simp [Expr.lbr,ltApp,apps,numeral,N,n0],rfl⟩

theorem natFormed (s : NatSlots G) : ∃ w, HasSort G natType w :=
  ⟨_,_,piAt (Γ := G) (d := 0) (A := N) (B := pr) (k := one) (constAt s.numerals.basis.nat.former rfl rfl rfl)
    (baseFull (.check_sort _ ⟨rfl,rfl⟩)) (.limax_same _) (by decide) (by decide) rfl rfl,.inl rfl⟩

theorem natChecked (s : NatSlots G) : Core.Check G.1 G.2 natValue natType := by
  open EqualityElimination in
  exact lamCheck (Γ := G) (D := N) (d := 0) (T := pr) (l := one)
    (b := .app (.app (.const 337 []) (ltApp (.bvar 0) (numeral 55296)))
      (.app (.app (.const 334 []) (ltApp (numeral 57343) (.bvar 0))) (ltApp (.bvar 0) (numeral 1114112))))
    (constAt s.numerals.basis.nat.former rfl rfl rfl) (typeBody s) (by simp [Expr.fvb,Example.bind,ltApp,apps,numeral,N,n0] <;> decide) ⟨rfl,rfl⟩
    (by simp [Example.agrees,Example.bind,ltApp,apps,numeral,N,n0,Expr.lbr]) (by decide)

theorem natStep {auth : Point → Prop} (s : NatSlots G) (fresh : Fresh G 333)
    (matched : auth natPoint) : PointStep auth G natPoint (publishPoint G natPoint) := by
  obtain ⟨w,formed⟩ := natFormed s
  refine .admit fresh matched ⟨rfl,rfl,by simp [exprLpb,lpb,natPoint,natType,N,pr,Expr.lbr,Expr.fvb]⟩ w formed ?_
    (fun _ h => nomatch h)
  intro body h
  obtain rfl := Option.some.inj h
  exact ⟨⟨rfl,rfl,by simp [exprLpb,lpb,natPoint,natValue,ltApp,apps,numeral,N,Expr.lbr,Expr.fvb]⟩,natType,
    natChecked s,.inl rfl⟩

end Nat

theorem nat_published (G : Context) : (publishPoint G natPoint).1.constType 333 0 natType 0 := .inr ⟨rfl,rfl,rfl⟩

/-! `UInt32.isValidChar` at slot 215. -/

private def uF : Expr := NatWitnessUInt32.F
def u32Type : Expr := .pi uF pr
def u32Value : Expr := .lam uF (.app (.const 333 []) (.app (.const 332 []) (.bvar 0)))
def u32Name : ConLeche.Name := (ConLeche.Name.str .anonymous "UInt32").str "isValidChar"
def u32Point : Point := ⟨215,u32Name,0,u32Type,.definition u32Value⟩

/-- What `UInt32.isValidChar` reads: `UInt32`, `UInt32.toNat` and `Nat.isValidChar`. -/
structure U32Slots (G : Context) : Prop where
  former : G.1.constType 214 0 NatWitnessUInt32.formerType 0
  toNat : G.1.constType 332 0 NatWitnessBitVecOps.u32ToNatType 0
  valid : G.1.constType 333 0 natType 0

section U32
variable {G : Context}

theorem u32Formed (s : U32Slots G) : ∃ w, HasSort G u32Type w :=
  ⟨_,_,piAt (Γ := G) (d := 0) (A := uF) (B := pr) (k := one) (NatWitnessUInt32.typeF s.former)
    (baseFull (.check_sort _ ⟨rfl,rfl⟩)) (.limax_same _) (by decide) (by decide) rfl rfl,.inl rfl⟩

theorem u32Checked (s : U32Slots G) : Core.Check G.1 G.2 u32Value u32Type := by
  have t1 := appCheck (Γ := G) (A := uF) (constAt s.toNat rfl rfl rfl) (fvarChecked 0 uF rfl) rfl (by decide) ⟨rfl,rfl⟩
  have t2 := appCheck (Γ := G) (A := N) (constAt s.valid rfl rfl rfl) t1 (by decide) (by decide)
    ⟨by decide,by decide⟩
  open EqualityElimination in
  exact lamCheck (Γ := G) (D := uF) (d := 0) (b := .app (.const 333 []) (.app (.const 332 []) (.bvar 0)))
    (T := pr) (l := one) (NatWitnessUInt32.typeF s.former) t2 (by decide) ⟨rfl,rfl⟩
    (by simp [Example.agrees,Example.bind,uF,NatWitnessUInt32.F,Expr.lbr]) (by decide)

theorem u32Step {auth : Point → Prop} (s : U32Slots G) (fresh : Fresh G 215)
    (matched : auth u32Point) : PointStep auth G u32Point (publishPoint G u32Point) := by
  obtain ⟨w,formed⟩ := u32Formed s
  refine .admit fresh matched ⟨rfl,rfl,by decide⟩ w formed ?_ (fun _ h => nomatch h)
  intro body h
  obtain rfl := Option.some.inj h
  exact ⟨⟨rfl,rfl,by decide⟩,u32Type,u32Checked s,.inl rfl⟩

end U32

/-- The exported names of every slot the two points read. -/
def names : Reserved.History := fun i =>
  let root := ConLeche.Name.str .anonymous
  if i = 0 then some (root "Nat")
  else if i = 31 then some ((root "OfNat").str "ofNat")
  else if i = 32 then some (root "instOfNatNat")
  else if i = 79 then some ((root "LT").str "lt")
  else if i = 80 then some (root "instLTNat")
  else if i = 214 then some (root "UInt32")
  else if i = 332 then some ((root "UInt32").str "toNat")
  else if i = 333 then some ((root "Nat").str "isValidChar")
  else if i = 334 then some (root "And")
  else if i = 337 then some (root "Or") else none

theorem natMatched : Reserved.pointMatches names natPoint = true := by decide
theorem u32Matched : Reserved.pointMatches names u32Point = true := by decide

end VLean.TermAdmission.NatWitnessValidChar
