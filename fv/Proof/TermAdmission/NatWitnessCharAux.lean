/- `Char.ofNatAux._private_1` at slot 349 and `Char.ofNatAux` at slot 350. The private bound is the application of
the witness theorem `isValidChar_UInt32` at 347. `Char.ofNatAux` builds the character from `BitVec.ofNatLT 32 n`; its two
conversions (`UInt32.size` is `2 ^ 32`, and `UInt32.isValidChar` of the built value is `Nat.isValidChar n`) are
`DefEq` premises. -/
import Proof.TermAdmission.NatWitnessCharOfNat

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace VLean.TermAdmission.NatWitnessCharAux
open Core Core.Admission Core.Families Core.Families.Example CoreSoundness
open Core.Recursive (baseFull)
open Core.Families.Example.Natural (N)
open NatAddWitness.PProdBlock (piAt)
open NatLeFamily (constAt fvarChecked)
open NatDec (ltApp)
open NatWitnessOfNat (numeral)
open NatAddWitnessCases.MatchOne (appCheckC)
open NatWitnessCharOfNat

private abbrev one : Level := .succ .zero
private abbrev pr : Expr := .sort .zero

/-! ## `Char.ofNatAux._private_1` at slot 349 -/

def sizeC : Expr := .const 330 []
def privValue : Expr := .lam N (.app (.const validU32Slot []) (.bvar 0))
def privName : ConLeche.Name := ((ConLeche.Name.str .anonymous "Char").str "ofNatAux").str "_private_1"
def privPoint : Point := ⟨auxPrivateSlot,privName,0,auxPrivateType,.definition privValue⟩

/-- What the private bound reads: the order on `Nat`, `Nat.isValidChar`, `UInt32.size` and the witness theorem. -/
structure PrivSlots (G : Context) : Prop where
  lt : NatWitnessFin.Needs G
  validC : G.1.constType 333 0 NatWitnessValidChar.natType 0
  sizeT : G.1.constType 330 0 N 0
  witness : G.1.constType validU32Slot 0 auxPrivateType 0

section Priv
variable {G : Context}

theorem tValid (s : PrivSlots G) : Core.Check G.1 G.2 (valid n0) pr :=
  appCheck (Γ := G) (A := N) (constAt s.validC rfl rfl rfl) typeN0 rfl (by decide) ⟨rfl,rfl⟩

theorem tBound (s : PrivSlots G) : Core.Check G.1 G.2 (ltApp n0 sizeC) pr :=
  NatWitnessFin.typeLt s.lt typeN0 (constAt s.sizeT rfl rfl rfl) rfl rfl

theorem privFormed (s : PrivSlots G) : ∃ w, HasSort G auxPrivateType w := by
  have p1 := piAt (Γ := G) (d := 1) (A := valid n0) (B := ltApp n0 sizeC) (k := .zero) (tValid s) (tBound s)
    (.limax_zero_l _) (by decide) (by decide)
    (by simp [Example.plug,Example.bind,n0,N,valid,ltApp,apps,sizeC]) (by decide)
  exact ⟨_,_,piAt (Γ := G) (d := 0) (A := N) (k := .zero) (constAt s.lt.nat rfl rfl rfl) p1 (.limax_zero_r _)
    (by decide) (by decide) (by simp [Example.plug,Example.bind,n0,N,valid,ltApp,apps,sizeC]) (by decide),.inl rfl⟩

theorem privChecked (s : PrivSlots G) : Core.Check G.1 G.2 privValue auxPrivateType := by
  have body := appCheck (Γ := G) (A := N) (constAt s.witness rfl rfl rfl) typeN0 rfl (by decide) ⟨by decide,by decide⟩
  open EqualityElimination in
  exact lamCheck (Γ := G) (D := N) (d := 0) (b := .app (.const validU32Slot []) (.bvar 0))
    (T := .pi (valid n0) (ltApp n0 sizeC)) (l := one) (constAt s.lt.nat rfl rfl rfl) body (by decide)
    ⟨by decide,by decide⟩ (by simp [Example.agrees,Example.bind,n0,N,valid,ltApp,apps,sizeC,Expr.lbr]) (by decide)

theorem privStep {auth : Point → Prop} (s : PrivSlots G) (fresh : Fresh G auxPrivateSlot)
    (matched : auth privPoint) : PointStep auth G privPoint (publishPoint G privPoint) := by
  obtain ⟨w,formed⟩ := privFormed s
  refine .admit fresh matched ⟨rfl,rfl,by decide⟩ w formed ?_ (fun _ h => nomatch h)
  intro body h
  obtain rfl := Option.some.inj h
  exact ⟨⟨rfl,rfl,by decide⟩,auxPrivateType,privChecked s,.inl rfl⟩

end Priv

/-! ## `Char.ofNatAux` at slot 350 -/

def hh : Expr := .fvar 1 (valid n0)
def builtBv (n h : Expr) : Expr :=
  apps (.const 329 []) [numeral 32,n,apps (.const auxPrivateSlot []) [n,h]]
def built (n h : Expr) : Expr := .app (.const 325 []) (builtBv n h)
def auxValue : Expr :=
  .lam N (.lam (valid (.bvar 0)) (apps (.const 212 []) [built (.bvar 1) (.bvar 0),.bvar 0]))
def auxName : ConLeche.Name := ((ConLeche.Name.str .anonymous "Char")).str "ofNatAux"
def auxPoint : Point := ⟨auxSlot,auxName,0,auxType,.definition auxValue⟩

/-- What `Char.ofNatAux` reads, with its two conversions as `DefEq` premises. -/
structure AuxSlots (G : Context) : Prop where
  lt : NatWitnessFin.Needs G
  numerals : NatWitnessOfNat.NumeralSlots G
  natAddress : G.1.natAddress 0 = true
  natSupport : Core.NatSlots G.1
  validC : G.1.constType 333 0 NatWitnessValidChar.natType 0
  charFormer : G.1.constType 201 0 WitnessStringFamilies.formerType 0
  charMk : G.1.constType 212 0 (WitnessStringFamilies.ctorType true) 0
  ofBitVec : G.1.constType 325 0 NatWitnessUInt32.ctorType 0
  ofNatLT : G.1.constType 329 0 NatWitnessBitVecOps.ofNatLTType 0
  priv : G.1.constType auxPrivateSlot 0 auxPrivateType 0
  convSize : Core.DefEq G.1 G.2 (ltApp n0 sizeC) (ltApp n0 (NatWitnessBitVec.powTwo (numeral 32))) true
  convValid : Core.DefEq G.1 G.2 (valid n0) (.app (.const 215 []) (built n0 hh)) true

section Aux
variable {G : Context}

theorem auxValidT (s : AuxSlots G) : Core.Check G.1 G.2 (valid n0) pr :=
  appCheck (Γ := G) (A := N) (constAt s.validC rfl rfl rfl) typeN0 rfl (by decide) ⟨rfl,rfl⟩

theorem auxChar (s : AuxSlots G) : Core.Check G.1 G.2 chr (.sort one) := constAt s.charFormer rfl rfl rfl

theorem auxFormed (s : AuxSlots G) : ∃ w, HasSort G auxType w := by
  have p1 := piAt (Γ := G) (d := 1) (A := valid n0) (B := chr) (k := one) (auxValidT s) (auxChar s)
    (.limax_zero_l _) (by decide) (by decide)
    (by simp [Example.plug,Example.bind,n0,N,valid,chr]) (by decide)
  exact ⟨_,_,piAt (Γ := G) (d := 0) (A := N) (k := one) (constAt s.lt.nat rfl rfl rfl) p1 (.limax_same _)
    (by decide) (by decide) (by simp [Example.plug,Example.bind,n0,N,valid,chr]) (by decide),.inl rfl⟩

theorem auxBody (s : AuxSlots G) :
    Core.Check G.1 G.2 (apps (.const 212 []) [built n0 hh,hh]) chr := by
  have n32 : Core.Check G.1 G.2 (numeral 32) N :=
    NatWitnessOfNat.numeralTyped s.numerals (by unfold natBounded; decide) s.natAddress s.natSupport
  have h0 : Core.Check G.1 G.2 hh (valid n0) := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
  have p1 := appCheck (Γ := G) (A := N) (constAt s.priv rfl rfl rfl) typeN0 rfl (by decide) ⟨by decide,by decide⟩
  have p2 := appCheck (Γ := G) (A := valid n0) p1 h0 (by decide) (by decide) ⟨by decide,by decide⟩
  have a1 := appCheck (Γ := G) (A := N) (constAt s.ofNatLT rfl rfl rfl) n32 (numLbr 32) (by decide)
    ⟨by decide,by decide⟩
  have a2 := appCheck (Γ := G) (A := N) a1 typeN0 rfl (by decide) ⟨by decide,by decide⟩
  have a3 := appCheckC (Γ := G) (A := ltApp n0 (NatWitnessBitVec.powTwo (numeral 32))) (A' := ltApp n0 sizeC) a2 p2
    (fun _ => s.convSize) (by decide) (by decide) ⟨by decide,by decide⟩
  have u := appCheck (Γ := G) (A := NatWitnessUInt32.bv32) (constAt s.ofBitVec rfl rfl rfl) a3 (by decide)
    (by decide) ⟨by decide,by decide⟩
  have m1 := appCheck (Γ := G) (A := .const 214 []) (constAt s.charMk rfl rfl rfl) u (by decide) (by decide)
    ⟨by decide,by decide⟩
  exact appCheckC (Γ := G) (A := .app (.const 215 []) (built n0 hh)) (A' := valid n0) m1 h0 (fun _ => s.convValid)
    (by decide) (by decide) ⟨by decide,by decide⟩

theorem auxChecked (s : AuxSlots G) : Core.Check G.1 G.2 auxValue auxType := by
  open EqualityElimination in
  have inner := lamCheck (Γ := G) (D := valid n0) (d := 1)
    (b := apps (.const 212 []) [built n0 (.bvar 0),.bvar 0]) (T := chr) (l := .zero) (auxValidT s) (auxBody s)
    (by decide) ⟨by decide,by decide⟩ (by simp [Example.agrees,chr]) (by decide)
  open EqualityElimination in
  exact lamCheck (Γ := G) (D := N) (d := 0) (b := .lam (valid (.bvar 0)) (apps (.const 212 []) [built (.bvar 1) (.bvar 0),.bvar 0]))
    (T := .pi (valid n0) chr) (l := one) (constAt s.lt.nat rfl rfl rfl) inner (by decide) ⟨by decide,by decide⟩
    (by simp [Example.agrees,Example.bind,n0,N,valid,chr,Expr.lbr]) (by decide)

theorem auxStep {auth : Point → Prop} (s : AuxSlots G) (fresh : Fresh G auxSlot)
    (matched : auth auxPoint) : PointStep auth G auxPoint (publishPoint G auxPoint) := by
  obtain ⟨w,formed⟩ := auxFormed s
  refine .admit fresh matched ⟨rfl,rfl,by decide⟩ w formed ?_ (fun _ h => nomatch h)
  intro body h
  obtain rfl := Option.some.inj h
  exact ⟨⟨rfl,rfl,by decide⟩,auxType,auxChecked s,.inl rfl⟩

end Aux

/-- The exported names of every slot the two points read. -/
def names : Reserved.History := fun i =>
  let root := ConLeche.Name.str .anonymous
  if i = 0 then some (root "Nat")
  else if i = 31 then some ((root "OfNat").str "ofNat")
  else if i = 32 then some (root "instOfNatNat")
  else if i = 79 then some ((root "LT").str "lt")
  else if i = 80 then some (root "instLTNat")
  else if i = 201 then some (root "Char")
  else if i = 212 then some ((root "Char").str "mk")
  else if i = 325 then some ((root "UInt32").str "ofBitVec")
  else if i = 329 then some ((root "BitVec").str "ofNatLT")
  else if i = 330 then some ((root "UInt32").str "size")
  else if i = 333 then some ((root "Nat").str "isValidChar")
  else if i = validU32Slot then some ((((root "_private").str "Init").str "Prelude").num 0 |>.str "isValidChar_UInt32")
  else if i = auxPrivateSlot then some (((root "Char").str "ofNatAux").str "_private_1") else none

theorem privMatched : Reserved.pointMatches names privPoint = true := by decide
theorem auxMatched : Reserved.pointMatches names auxPoint = true := by decide

end VLean.TermAdmission.NatWitnessCharAux
