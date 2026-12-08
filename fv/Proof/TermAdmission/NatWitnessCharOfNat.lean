/- `Char.ofNat` at slot 211: `fun n => dite (Nat.isValidChar n) (fun h => Char.ofNatAux n h) (fun _ => default char)`
over the `Char` family at 201, 212 and 213. The decision instance is `instDecidableOr` and `instDecidableAnd` over
`Nat.decLt`. Every dependency is a typed slot premise: the three conversions between `Nat.isValidChar` and its body
are `DefEq` premises, as for `dite`. The new dependency slots 341 to 354 are allocated in `Slots`. -/
import Proof.TermAdmission.NatWitnessValidChar
import Proof.TermAdmission.DiteWitness

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace VLean.TermAdmission.NatWitnessCharOfNat
open Core Core.Admission Core.Families Core.Families.Example CoreSoundness
open Core.Recursive (baseFull)
open Core.Families.Example.Natural (N)
open NatAddWitness.PProdBlock (piAt)
open NatLeFamily (constAt fvarChecked)
open NatDec (ltApp)
open NatWitnessOfNat (numeral)
open NatAddWitnessCases.MatchOne (appCheckC)

private abbrev one : Level := .succ .zero
private abbrev pr : Expr := .sort .zero

/-! ## The allocated dependency slots -/

def andProof1Slot : Nat := 341
def andProof1Axiom : Nat := 342
def instAndSlot : Nat := 343
def orProof1Slot : Nat := 344
def orProof1Axiom : Nat := 345
def instOrSlot : Nat := 346
def validU32Slot : Nat := 347
def validU32Axiom : Nat := 348
def auxPrivateSlot : Nat := 349
def auxSlot : Nat := 350
def proof1Slot : Nat := 351
def proof1Axiom : Nat := 352
def proof2Slot : Nat := 353
def proof2Axiom : Nat := 354

/-! ## The terms -/

def chr : Expr := .const 201 []
def valid (e : Expr) : Expr := .app (.const 333 []) e
def dec (c : Expr) : Expr := .app (.const 162 []) c
def notE (c : Expr) : Expr := .app (.const 155 []) c
def pA (e : Expr) : Expr := ltApp e (numeral 55296)
def pP (e : Expr) : Expr := ltApp (numeral 57343) e
def pQ (e : Expr) : Expr := ltApp e (numeral 1114112)
def andE (e : Expr) : Expr := apps (.const 334 []) [pP e,pQ e]
def orE (e : Expr) : Expr := apps (.const 337 []) [pA e,andE e]
def decLt (x y : Expr) : Expr := apps (.const 178 []) [x,y]
def decAnd (e : Expr) : Expr :=
  apps (.const instAndSlot []) [pP e,pQ e,decLt (numeral 57343) e,decLt e (numeral 1114112)]
def decOr (e : Expr) : Expr :=
  apps (.const instOrSlot []) [pA e,andE e,decLt e (numeral 55296),decAnd e]

def proofOne : Expr := .const proof1Slot []
def proofTwo : Expr := .const proof2Slot []
def bvZero : Expr := apps (.const 329 []) [numeral 32,numeral 0,proofOne]
def u32Zero : Expr := .app (.const 325 []) bvZero
def defaultChar : Expr := apps (.const 212 []) [u32Zero,proofTwo]

def ofNatType : Expr := .pi N chr
def ofNatValue : Expr :=
  .lam N (apps (.const 166 [one])
    [chr,valid (.bvar 0),decOr (.bvar 0),.lam (valid (.bvar 0)) (apps (.const auxSlot []) [.bvar 1,.bvar 0]),
     .lam (notE (valid (.bvar 0))) defaultChar])
def ofNatName : ConLeche.Name := (ConLeche.Name.str .anonymous "Char").str "ofNat"
def ofNatPoint : Point := ⟨211,ofNatName,0,ofNatType,.definition ofNatValue⟩

/-! ## The dependency types -/

def decInstType (slot : Nat) : Expr :=
  .pi pr (.pi pr (.pi (dec (.bvar 1)) (.pi (dec (.bvar 1)) (dec (.app (.app (.const slot []) (.bvar 3)) (.bvar 2))))))
/-- `instDecidableAnd`'s type, over `And` at 334. -/
def andInstType : Expr := decInstType 334
/-- `instDecidableOr`'s type, over `Or` at 337. -/
def orInstType : Expr := decInstType 337

/-- The type of `Char.ofNatAux` and of `Char.ofNatAux._private_1` (the bound). -/
def auxType : Expr := .pi N (.pi (valid (.bvar 0)) chr)
def auxPrivateType : Expr := .pi N (.pi (valid (.bvar 0)) (ltApp (.bvar 1) (.const 330 [])))

/-- The two proofs about the default character. -/
def proof1Type : Expr := ltApp (numeral 0) (NatWitnessBitVec.powTwo (numeral 32))
def proof2Type : Expr :=
  let x := u32Zero
  let n := apps (.const 332 []) [x]
  orE n

/-! ## The premises -/

def n0 : Expr := .fvar 0 N

/-- What `Char.ofNat` reads, with the two conversions as `DefEq` premises. -/
structure Needs (G : Context) : Prop where
  lt : NatWitnessFin.Needs G
  numerals : NatWitnessOfNat.NumeralSlots G
  natAddress : G.1.natAddress 0 = true
  natSupport : Core.NatSlots G.1
  charFormer : G.1.constType 201 0 WitnessStringFamilies.formerType 0
  charMk : G.1.constType 212 0 (WitnessStringFamilies.ctorType true) 0
  ofBitVec : G.1.constType 325 0 NatWitnessUInt32.ctorType 0
  ofNatLT : G.1.constType 329 0 NatWitnessBitVecOps.ofNatLTType 0
  validC : G.1.constType 333 0 NatWitnessValidChar.natType 0
  dite : G.1.constType 166 1 (DiteWitness.diteType 155) 0
  decF : G.1.constType 162 0 DecidableClass.formerType 0
  notC : G.1.constType 155 0 (.pi pr pr) 0
  decLtC : G.1.constType 178 0 NatDec.decLtType 0
  andFormer : G.1.constType 334 0 NatWitnessAnd.formerType 0
  orFormer : G.1.constType 337 0 NatWitnessOr.formerType 0
  instOr : G.1.constType instOrSlot 0 orInstType 0
  instAnd : G.1.constType instAndSlot 0 andInstType 0
  aux : G.1.constType auxSlot 0 auxType 0
  proof1 : G.1.constType proof1Slot 0 proof1Type 0
  proof2 : G.1.constType proof2Slot 0 proof2Type 0
  convDec : Core.DefEq G.1 G.2 (dec (orE n0)) (dec (valid n0)) true
  convProof : Core.DefEq G.1 G.2 proof2Type (.app (.const 215 []) u32Zero) true

variable {G : Context}

theorem tNum (s : Needs G) (k : Nat) (b : natBounded k) : Core.Check G.1 G.2 (numeral k) N :=
  NatWitnessOfNat.numeralTyped s.numerals b s.natAddress s.natSupport

theorem typeN0 : Core.Check G.1 G.2 n0 N := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)

private theorem numLbr (k : Nat) : (numeral k).lbr = 0 := by simp [numeral,apps,Expr.lbr,N]

theorem tPA (s : Needs G) : Core.Check G.1 G.2 (pA n0) pr :=
  NatWitnessFin.typeLt s.lt typeN0 (tNum s _ (by unfold natBounded; decide)) rfl (numLbr _)
theorem tPP (s : Needs G) : Core.Check G.1 G.2 (pP n0) pr :=
  NatWitnessFin.typeLt s.lt (tNum s _ (by unfold natBounded; decide)) typeN0 (numLbr _) rfl
theorem tPQ (s : Needs G) : Core.Check G.1 G.2 (pQ n0) pr :=
  NatWitnessFin.typeLt s.lt typeN0 (tNum s _ (by unfold natBounded; decide)) rfl (numLbr _)

local macro "cLbr" : tactic => `(tactic|
  simp [Expr.lbr,pA,pP,pQ,andE,orE,ltApp,apps,numeral,n0,N,valid,dec,notE,decLt,decAnd,decOr,chr,proofOne,proofTwo,
    bvZero,u32Zero,defaultChar])

theorem tAnd (s : Needs G) : Core.Check G.1 G.2 (andE n0) pr := by
  have f := constAt s.andFormer rfl rfl rfl
  have a1 := appCheck (Γ := G) (A := pr) f (tPP s) (by cLbr) (by decide) ⟨by cLbr,rfl⟩
  exact appCheck (Γ := G) (A := pr) a1 (tPQ s) (by cLbr) (by decide) ⟨by cLbr,rfl⟩

theorem tOr (s : Needs G) : Core.Check G.1 G.2 (orE n0) pr := by
  have f := constAt s.orFormer rfl rfl rfl
  have a1 := appCheck (Γ := G) (A := pr) f (tPA s) (by cLbr) (by decide) ⟨by cLbr,rfl⟩
  exact appCheck (Γ := G) (A := pr) a1 (tAnd s) (by cLbr) (by decide) ⟨by cLbr,rfl⟩

theorem tValid (s : Needs G) : Core.Check G.1 G.2 (valid n0) pr :=
  appCheck (Γ := G) (A := N) (constAt s.validC rfl rfl rfl) typeN0 rfl (by decide) ⟨rfl,rfl⟩

theorem tNotValid (s : Needs G) : Core.Check G.1 G.2 (notE (valid n0)) pr :=
  appCheck (Γ := G) (A := pr) (constAt s.notC rfl rfl rfl) (tValid s) (by cLbr) (by decide) ⟨by cLbr,rfl⟩

theorem tDecLtA (s : Needs G) : Core.Check G.1 G.2 (decLt n0 (numeral 55296)) (dec (pA n0)) := by
  have a1 := appCheck (Γ := G) (A := N) (constAt s.decLtC rfl rfl rfl) typeN0 rfl (by decide) ⟨by decide,by decide⟩
  exact appCheck (Γ := G) (A := N) a1 (tNum s 55296 (by unfold natBounded; decide)) (numLbr 55296) (by decide)
    ⟨by decide,by decide⟩

theorem tDecLtB (s : Needs G) : Core.Check G.1 G.2 (decLt (numeral 57343) n0) (dec (pP n0)) := by
  have a1 := appCheck (Γ := G) (A := N) (constAt s.decLtC rfl rfl rfl) (tNum s 57343 (by unfold natBounded; decide))
    (numLbr 57343) (by decide) ⟨by decide,by decide⟩
  exact appCheck (Γ := G) (A := N) a1 typeN0 rfl (by decide) ⟨by decide,by decide⟩

theorem tDecLtC (s : Needs G) : Core.Check G.1 G.2 (decLt n0 (numeral 1114112)) (dec (pQ n0)) := by
  have a1 := appCheck (Γ := G) (A := N) (constAt s.decLtC rfl rfl rfl) typeN0 rfl (by decide) ⟨by decide,by decide⟩
  exact appCheck (Γ := G) (A := N) a1 (tNum s 1114112 (by unfold natBounded; decide)) (numLbr 1114112) (by decide)
    ⟨by decide,by decide⟩

theorem tDecAnd (s : Needs G) : Core.Check G.1 G.2 (decAnd n0) (dec (andE n0)) := by
  have f := constAt s.instAnd rfl rfl rfl
  have a1 := appCheck (Γ := G) (A := pr) f (tPP s) (by cLbr) (by decide) ⟨by cLbr,by decide⟩
  have a2 := appCheck (Γ := G) (A := pr) a1 (tPQ s) (by cLbr) (by decide) ⟨by cLbr,by decide⟩
  have a3 := appCheck (Γ := G) (A := dec (pP n0)) a2 (tDecLtB s) (by cLbr) (by decide) ⟨by cLbr,by decide⟩
  exact appCheck (Γ := G) (A := dec (pQ n0)) a3 (tDecLtC s) (by cLbr) (by decide) ⟨by cLbr,by decide⟩

theorem tDecOr (s : Needs G) : Core.Check G.1 G.2 (decOr n0) (dec (orE n0)) := by
  have f := constAt s.instOr rfl rfl rfl
  have a1 := appCheck (Γ := G) (A := pr) f (tPA s) (by cLbr) (by decide) ⟨by cLbr,by decide⟩
  have a2 := appCheck (Γ := G) (A := pr) a1 (tAnd s) (by cLbr) (by decide) ⟨by cLbr,by decide⟩
  have a3 := appCheck (Γ := G) (A := dec (pA n0)) a2 (tDecLtA s) (by cLbr) (by decide) ⟨by cLbr,by decide⟩
  exact appCheck (Γ := G) (A := dec (andE n0)) a3 (tDecAnd s) (by cLbr) (by decide) ⟨by cLbr,by decide⟩

def diteAt : Expr :=
  .pi (.sort one) (.pi pr (.pi (dec (.bvar 0)) (.pi (.pi (.bvar 1) (.bvar 3))
    (.pi (.pi (notE (.bvar 2)) (.bvar 4)) (.bvar 4)))))

theorem diteLevels : LInstS (DiteWitness.diteType 155) [one] diteAt := by
  unfold DiteWitness.diteType diteAt dec notE
  repeat' first
  | exact .linsts_skip _ _ rfl rfl
  | exact .lget_last [] _ _ rfl
  | apply LInstS.linsts_pi <;> try rfl
  | apply LInstS.linsts_app <;> try rfl
  | apply LInstS.linsts_const <;> try rfl
  | apply LInstS.linsts_sort <;> try rfl
  | refine LInstAS.linstas_snoc [] [] _ _ _ (.linstas_nil _) ?_
  | apply LInstLS.linstls_succ
  | apply LInstLS.linstls_param

theorem tChar (s : Needs G) : Core.Check G.1 G.2 chr (.sort one) := constAt s.charFormer rfl rfl rfl

theorem tBvZero (s : Needs G) : Core.Check G.1 G.2 bvZero (.app (.const 280 []) (numeral 32)) := by
  have a1 := appCheck (Γ := G) (A := N) (constAt s.ofNatLT rfl rfl rfl) (tNum s 32 (by unfold natBounded; decide))
    (numLbr 32) (by decide) ⟨by decide,by decide⟩
  have a2 := appCheck (Γ := G) (A := N) a1 (tNum s 0 (by unfold natBounded; decide)) (numLbr 0) (by decide)
    ⟨by decide,by decide⟩
  exact appCheck (Γ := G) (A := proof1Type) a2 (constAt s.proof1 rfl rfl rfl) (by decide) (by decide)
    ⟨by decide,by decide⟩

theorem tDefaultChar (s : Needs G) : Core.Check G.1 G.2 defaultChar chr := by
  have u := appCheck (Γ := G) (A := NatWitnessUInt32.bv32) (constAt s.ofBitVec rfl rfl rfl) (tBvZero s) (by decide)
    (by decide) ⟨by decide,by decide⟩
  have m1 := appCheck (Γ := G) (A := .const 214 []) (constAt s.charMk rfl rfl rfl) u (by decide) (by decide)
    ⟨by decide,by decide⟩
  exact appCheckC (Γ := G) (A := .app (.const 215 []) u32Zero) (A' := proof2Type) m1 (constAt s.proof2 rfl rfl rfl)
    (fun _ => s.convProof) (by decide) (by decide) ⟨by decide,by decide⟩

local macro "lamScope" : tactic => `(tactic|
  simp [Example.agrees,Example.bind,n0,N,chr,valid,notE,Expr.lbr])

theorem tBranchL (s : Needs G) :
    Core.Check G.1 G.2 (.lam (valid n0) (apps (.const auxSlot []) [n0,.bvar 0])) (.pi (valid n0) chr) := by
  have a1 := appCheck (Γ := G) (A := N) (constAt s.aux rfl rfl rfl) typeN0 rfl (by decide) ⟨by decide,by decide⟩
  have body := appCheck (Γ := G) (A := valid n0) a1 (fvarChecked 1 (valid n0) rfl) (by decide) (by decide)
    ⟨by decide,by decide⟩
  open EqualityElimination in
  exact lamCheck (Γ := G) (D := valid n0) (d := 1) (b := apps (.const auxSlot []) [n0,.bvar 0]) (T := chr)
    (l := .zero) (tValid s) body (by decide) ⟨by decide,by decide⟩ (by lamScope) (by decide)

theorem tBranchR (s : Needs G) :
    Core.Check G.1 G.2 (.lam (notE (valid n0)) defaultChar) (.pi (notE (valid n0)) chr) := by
  open EqualityElimination in
  exact lamCheck (Γ := G) (D := notE (valid n0)) (d := 1) (b := defaultChar) (T := chr) (l := .zero)
    (tNotValid s) (tDefaultChar s) (by decide) ⟨by decide,by decide⟩
    (by lamScope) (by decide)

theorem tBody (s : Needs G) :
    Core.Check G.1 G.2
      (apps (.const 166 [one])
        [chr,valid n0,decOr n0,.lam (valid n0) (apps (.const auxSlot []) [n0,.bvar 0]),
         .lam (notE (valid n0)) defaultChar]) chr := by
  have hd : Core.Check G.1 G.2 (.const 166 [one]) diteAt :=
    baseFull (.check_const _ _ 0 _ _ _ rfl s.dite diteLevels ⟨rfl,rfl⟩)
  have d1 := appCheck (Γ := G) (A := .sort one) hd (tChar s) rfl (by decide) ⟨by decide,by decide⟩
  have d2 := appCheck (Γ := G) (A := pr) d1 (tValid s) (by cLbr) (by decide) ⟨by cLbr,by decide⟩
  have d3 := appCheckC (Γ := G) (A := dec (valid n0)) (A' := dec (orE n0)) d2 (tDecOr s) (fun _ => s.convDec)
    (by cLbr) (by decide) ⟨by cLbr,by decide⟩
  have d4 := appCheck (Γ := G) (A := .pi (valid n0) chr) d3 (tBranchL s) (by cLbr) (by decide) ⟨by cLbr,by decide⟩
  exact appCheck (Γ := G) (A := .pi (notE (valid n0)) chr) d4 (tBranchR s) (by cLbr) (by decide)
    ⟨by cLbr,by decide⟩

theorem ofNatFormed (s : Needs G) : ∃ w, HasSort G ofNatType w :=
  ⟨_,_,piAt (Γ := G) (d := 0) (A := N) (B := chr) (k := one) (constAt s.numerals.basis.nat.former rfl rfl rfl)
    (tChar s) (.limax_same _) (by decide) (by decide) rfl rfl,.inl rfl⟩

theorem ofNatChecked (s : Needs G) : Core.Check G.1 G.2 ofNatValue ofNatType := by
  open EqualityElimination in
  exact lamCheck (Γ := G) (D := N) (d := 0) (T := chr) (l := one) (b :=
    apps (.const 166 [one])
      [chr,valid (.bvar 0),decOr (.bvar 0),.lam (valid (.bvar 0)) (apps (.const auxSlot []) [.bvar 1,.bvar 0]),
       .lam (notE (valid (.bvar 0))) defaultChar])
    (constAt s.numerals.basis.nat.former rfl rfl rfl) (tBody s) (by decide) ⟨by decide,by decide⟩
    (by lamScope) (by decide)

theorem ofNatStep {auth : Point → Prop} (s : Needs G) (fresh : Fresh G 211)
    (matched : auth ofNatPoint) : PointStep auth G ofNatPoint (publishPoint G ofNatPoint) := by
  obtain ⟨w,formed⟩ := ofNatFormed s
  refine .admit fresh matched ⟨rfl,rfl,by decide⟩ w formed ?_ (fun _ h => nomatch h)
  intro body h
  obtain rfl := Option.some.inj h
  exact ⟨⟨rfl,rfl,by decide⟩,ofNatType,ofNatChecked s,.inl rfl⟩

/-- The exported names of every slot the point reads. -/
def names : Reserved.History := fun i =>
  let root := ConLeche.Name.str .anonymous
  if i = 0 then some (root "Nat")
  else if i = 31 then some ((root "OfNat").str "ofNat")
  else if i = 32 then some (root "instOfNatNat")
  else if i = 79 then some ((root "LT").str "lt")
  else if i = 80 then some (root "instLTNat")
  else if i = 155 then some (root "Not")
  else if i = 162 then some (root "Decidable")
  else if i = 166 then some (root "dite")
  else if i = 178 then some ((root "Nat").str "decLt")
  else if i = 201 then some (root "Char")
  else if i = 212 then some ((root "Char").str "mk")
  else if i = 215 then some ((root "UInt32").str "isValidChar")
  else if i = 325 then some ((root "UInt32").str "ofBitVec")
  else if i = 329 then some ((root "BitVec").str "ofNatLT")
  else if i = 333 then some ((root "Nat").str "isValidChar")
  else if i = 334 then some (root "And")
  else if i = 337 then some (root "Or")
  else if i = instAndSlot then some (root "instDecidableAnd")
  else if i = instOrSlot then some (root "instDecidableOr")
  else if i = auxSlot then some ((root "Char").str "ofNatAux")
  else if i = proof1Slot then some (((root "Char").str "ofNat").str "_proof_1")
  else if i = proof2Slot then some (((root "Char").str "ofNat").str "_proof_2") else none

theorem ofNatMatched : Reserved.pointMatches names ofNatPoint = true := by decide

end VLean.TermAdmission.NatWitnessCharOfNat
