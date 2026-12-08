/- The exported decreasing-pair proof types for gcd and bitwise recursion.
   Their checked object-language proofs may come from separate axioms
   without changing the theorem addresses. -/
import Proof.TermAdmission.NatWitnessPairFix
import Proof.TermAdmission.NatDivMatch

set_option autoImplicit false
set_option linter.unusedSimpArgs false
namespace VLean.TermAdmission.NatWitnessPairRecursion
open Core Core.Admission Core.Families Core.Families.Example
open Core.Recursive (baseFull)
open Core.Families.Example.Natural (N L)
open NatAddWitnessCases (checkN fixedConst)
open NatAddWitness.PUnitBlock (piAt)
open NatWitnessPSigmaNat (pair pairs)
open NatWitnessPairFix (M size)
open NatWitnessFixTypes (inv)

private abbrev P : Expr := .sort .zero
def divPin : NatShiftHelper.ClassSlots := ⟨148,149,144⟩
def modPin : NatShiftHelper.ClassSlots := ⟨308,309,304⟩
def divide := NatWitnessBinary.call divPin
def modulo := NatWitnessBinary.call modPin
def zeroTerm := NatDivPoint.zeroTerm
def twoTerm := NatWitnessOfNat.numeral 2
def eqN (x y : Expr) := NatModuloNamedPattern.eq L N x y
def zeroEq (a : Expr) := eqN a zeroTerm
def neg (p : Expr) := Expr.app (.const 155 []) p
def dec (p : Expr) := Expr.app (.const 162 []) p
def gNext (a b : Expr) := pair (modulo b a) a
def bNext (a b : Expr) := pair (divide a twoTerm) (divide b twoTerm)
def next (bitwise : Bool) (a b : Expr) := if bitwise then bNext a b else gNext a b
def decrease (bitwise : Bool) (a b : Expr) : Expr :=
  inv L pairs size (next bitwise a b) (pair a b)
def proofType (bitwise : Bool) : Expr :=
  .pi N (.pi N (.pi (neg (zeroEq (.bvar 1))) (decrease bitwise (.bvar 2) (.bvar 1))))
def proofKey (bitwise : Bool) : ConLeche.Name :=
  let p : ConLeche.Name := .str (.str (.str (.str .anonymous "_private") "Init") "Data") "Nat"
  let p := if bitwise then (p.str "Bitwise").str "Basic" else p.str "Gcd"
  let p := (ConLeche.Name.num p 0).str "Nat"
  ((p.str (if bitwise then "bitwise" else "gcd")).str "_unary").str "_proof_1"
def proofPoint (bitwise : Bool) : Point :=
  WitnessTheoremProxy.proved (if bitwise then 249 else 244) (proofKey bitwise) 0 (proofType bitwise)
    (if bitwise then 250 else 245)
def proxyPoint (bitwise : Bool) : Point :=
  WitnessTheoremProxy.assumption (if bitwise then 250 else 245) ((proofKey bitwise).str "witness") 0
    (proofType bitwise)

structure Slots (G : Context) : Prop where
  fix : NatWitnessPairFix.Slots G
  inv : NatWitnessFixTypes.Slots G
  div : NatWitnessBinary.Slots G divPin 140 145 81
  mod : NatWitnessBinary.Slots G modPin 300 305 81
  zero : Core.Check G.1 G.2 zeroTerm N
  two : Core.Check G.1 G.2 twoTerm N
  eq : G.1.constType 170 1 QuotientPackage.eqType 0
  not : G.1.constType 155 0 (.pi P P) 0
  decNat : G.1.constType 194 0 (NatWitnessDecEqAlias.instanceType false) 0
  decSlots : NatWitnessDecEqAlias.InstanceSlots false G
  dite : G.1.constType 166 1 (DiteWitness.diteType 155) 0

def natLocal (d : Nat) : Expr := .fvar d N
theorem typeLocal (G : Context) (i : Nat) : Core.Check G.1 G.2 (natLocal i) N :=
  baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)

theorem eqTyped {G : Context} (s : Slots G) {a b : Expr}
    (ta : Core.Check G.1 G.2 a N) (tb : Core.Check G.1 G.2 b N)
    (ca : a.lbr = 0) (cb : b.lbr = 0) : Core.Check G.1 G.2 (eqN a b) P :=
  NatModuloNamedPattern.typedEq s.eq L (checkN s.fix.pairs.nat) ta tb rfl ca cb

theorem notTyped {G : Context} (s : Slots G) {p : Expr} (tp : Core.Check G.1 G.2 p P) (cp : p.lbr = 0) :
    Core.Check G.1 G.2 (neg p) P :=
  appCheck (Γ := G) (A := P) (B := P) (fixedConst s.not rfl rfl rfl) tp cp (by decide)
    ⟨by simp [Expr.lbr,cp],rfl⟩

private theorem nextTyped {G : Context} (s : Slots G) (bitwise : Bool) :
    Core.Check G.1 G.2 (next bitwise (natLocal 0) (natLocal 1)) pairs := by
  cases bitwise
  · have m := NatWitnessBinary.checked s.fix.pairs.nat s.mod (typeLocal G 1) (typeLocal G 0) rfl rfl
    exact NatWitnessPSigmaNat.typedPair s.fix.pairs m (typeLocal G 0) rfl rfl
  · have a := NatWitnessBinary.checked s.fix.pairs.nat s.div (typeLocal G 0) s.two rfl rfl
    have b := NatWitnessBinary.checked s.fix.pairs.nat s.div (typeLocal G 1) s.two rfl rfl
    exact NatWitnessPSigmaNat.typedPair s.fix.pairs a b rfl rfl

theorem proofFormed {G : Context} (s : Slots G) (bitwise : Bool) : HasSort G (proofType bitwise) .zero := by
  have n := checkN s.fix.pairs.nat
  have p := notTyped s (eqTyped s (typeLocal G 0) s.zero rfl rfl) rfl
  have result (b : Bool) (h : (next b (natLocal 0) (natLocal 1)).lbr = 0) :
      Core.Check G.1 G.2 (decrease b (natLocal 0) (natLocal 1)) P :=
    NatWitnessFixTypes.invTypedC s.inv L (NatWitnessPSigmaNat.typePairs s.fix.pairs) (NatWitnessPairFix.sizeTyped s.fix)
      (fun _ => NatWitnessPairFix.sizeConv s.fix)
      (nextTyped s b) (NatWitnessPSigmaNat.typedPair s.fix.pairs (typeLocal G 0) (typeLocal G 1) rfl rfl)
      rfl rfl h rfl
  cases bitwise
  · have q₂ := piAt (Γ := G) (d := 2) p (result false rfl) (.limax_zero_r _) (by decide) (by decide) rfl rfl
    have q₁ := piAt (Γ := G) (d := 1) n q₂ (.limax_zero_r _) (by decide) (by decide) rfl rfl
    exact ⟨_,piAt (Γ := G) (d := 0) n q₁ (.limax_zero_r _) (by decide) (by decide) rfl rfl,.inl rfl⟩
  · have q₂ := piAt (Γ := G) (d := 2) p (result true rfl) (.limax_zero_r _) (by decide) (by decide) rfl rfl
    have q₁ := piAt (Γ := G) (d := 1) n q₂ (.limax_zero_r _) (by decide) (by decide) rfl rfl
    exact ⟨_,piAt (Γ := G) (d := 0) n q₁ (.limax_zero_r _) (by decide) (by decide) rfl rfl,.inl rfl⟩

theorem typedDecNat {G : Context} (s : Slots G) {a b : Expr}
    (ta : Core.Check G.1 G.2 a N) (tb : Core.Check G.1 G.2 b N) (ca : a.lbr = 0) (cb : b.lbr = 0) :
    Core.Check G.1 G.2 (apps (.const 194 []) [a,b]) (dec (eqN a b)) := by
  have c := fixedConst s.decNat rfl rfl rfl
  have f := NatDivMatch.appCheckR (Γ := G) (A := N) (A' := N) (B := .pi N (dec (eqN (.bvar 1) (.bvar 0))))
    c (NatWitnessDecEqAlias.instanceRed s.decSlots) ta (fun h => (h rfl).elim) ca (by decide)
    ⟨ca,by simp [Expr.lbr,eqN,NatModuloNamedPattern.eq,apps,N,plug,ca,dec]⟩
  have f' : Core.Check G.1 G.2 (.app (.const 194 []) a) (.pi N (dec (eqN a (.bvar 0)))) := f
  have g := appCheck (Γ := G) (A := N) (B := dec (eqN a (.bvar 0))) f' tb cb
    (by simp [Expr.lbr,eqN,NatModuloNamedPattern.eq,apps,N,ca,dec])
    ⟨by simp [Expr.lbr,ca,cb],by
      simp [Expr.lbr,eqN,NatModuloNamedPattern.eq,apps,N,plug,ca,cb,dec,NatAddGo.plugClosed _ ca]⟩
  simpa [apps,eqN,NatModuloNamedPattern.eq,dec,plug,N,NatAddGo.plugClosed _ ca] using g

private def condTypeAt : Expr :=
  .pi (.sort L) (.pi P (.pi (dec (.bvar 0))
    (.pi (.pi (.bvar 1) (.bvar 3)) (.pi (.pi (neg (.bvar 2)) (.bvar 4)) (.bvar 4)))))
private theorem condLevels : LInstS (DiteWitness.diteType 155) [L] condTypeAt := by
  repeat' first
  | exact .linsts_skip _ _ rfl rfl
  | exact .lget_last [] _ _ rfl
  | apply LInstS.linsts_pi <;> try rfl
  | apply LInstS.linsts_app <;> try rfl
  | apply LInstS.linsts_sort <;> try rfl
  | apply LInstLS.linstls_param

def dite (p d a b : Expr) := apps (.const 166 [L]) [N,p,d,a,b]

theorem typedDiteC {G : Context} (s : Slots G) {p d a b Tb : Expr}
    (tp : Core.Check G.1 G.2 p P) (td : Core.Check G.1 G.2 d (dec p))
    (ta : Core.Check G.1 G.2 a (.pi p N)) (tb : Core.Check G.1 G.2 b Tb)
    (conv : Tb ≠ .pi (neg p) N → Core.DefEq G.1 G.2 Tb (.pi (neg p) N) true)
    (cp : p.lbr = 0) (cd : d.lbr = 0) (ca : a.lbr = 0) (cb : b.lbr = 0) :
    Core.Check G.1 G.2 (dite p d a b) N := by
  have c : Core.Check G.1 G.2 (.const 166 [L]) condTypeAt :=
    baseFull (.check_const _ _ 0 _ _ _ rfl s.dite condLevels ⟨rfl,rfl⟩)
  have f := appCheck (Γ := G) (A := .sort L) (B := _) c (checkN s.fix.pairs.nat) rfl (by decide) ⟨rfl,rfl⟩
  have g := appCheck (Γ := G) (A := P) (B := .pi (dec (.bvar 0))
    (.pi (.pi (.bvar 1) N) (.pi (.pi (neg (.bvar 2)) N) N))) f tp cp
    (by decide) ⟨by simp [Expr.lbr,N,cp],by simp [Expr.lbr,dec,neg,N,plug,cp]⟩
  have gg : Core.Check G.1 G.2 (apps (.const 166 [L]) [N,p])
      (.pi (dec p) (.pi (.pi p N) (.pi (.pi (neg p) N) N))) := g
  have h := appCheck (Γ := G) (A := dec p) (B := .pi (.pi p N) (.pi (.pi (neg p) N) N)) gg td cd
    (by simp [Expr.lbr,neg,pairs,N,cp])
    ⟨by simp [apps,Expr.lbr,N,cp,cd],by simp [Expr.lbr,neg,N,plug,cp,NatAddGo.plugClosed _ cp]⟩
  have hh : Core.Check G.1 G.2 (apps (.const 166 [L]) [N,p,d]) (.pi (.pi p N) (.pi (.pi (neg p) N) N)) :=
    by simpa [apps,neg,N,plug,NatAddGo.plugClosed _ cp] using h
  have m := appCheck (Γ := G) (A := .pi p N) (B := .pi (.pi (neg p) N) N) hh ta ca
    (by simp [Expr.lbr,neg,N,cp])
    ⟨by simp [apps,Expr.lbr,N,cp,cd,ca],by simp [Expr.lbr,neg,N,plug,cp,NatAddGo.plugClosed _ cp]⟩
  have mm : Core.Check G.1 G.2 (apps (.const 166 [L]) [N,p,d,a]) (.pi (.pi (neg p) N) N) :=
    by simpa [apps,neg,N,plug,NatAddGo.plugClosed _ cp] using m
  exact NatAddWitnessCases.MatchOne.appCheckC (Γ := G) (A := .pi (neg p) N) (A' := Tb) (B := N) mm tb conv cb (by decide)
    ⟨by simp [apps,Expr.lbr,N,cp,cd,ca,cb],rfl⟩

theorem typedDite {G : Context} (s : Slots G) {p d a b : Expr}
    (tp : Core.Check G.1 G.2 p P) (td : Core.Check G.1 G.2 d (dec p))
    (ta : Core.Check G.1 G.2 a (.pi p N)) (tb : Core.Check G.1 G.2 b (.pi (neg p) N))
    (cp : p.lbr = 0) (cd : d.lbr = 0) (ca : a.lbr = 0) (cb : b.lbr = 0) :
    Core.Check G.1 G.2 (dite p d a b) N :=
  typedDiteC s tp td ta tb (fun h => (h rfl).elim) cp cd ca cb

private def hist : Reserved.History := fun i =>
  match i with
  | 0 => some ConLeche.natName
  | 31 => some (.str (.str .anonymous "OfNat") "ofNat")
  | 32 => some (.str .anonymous "instOfNatNat")
  | 79 => some (.str (.str .anonymous "LT") "lt")
  | 80 => some (.str .anonymous "instLTNat")
  | 144 => some (ConLeche.natName.str "instDiv")
  | 148 => some (.str (.str .anonymous "HDiv") "hDiv")
  | 149 => some (.str .anonymous "instHDiv")
  | 155 => some (.str .anonymous "Not")
  | 170 => some ConLeche.eqName
  | 230 => some PSigmaBlock.name
  | 231 => some (PSigmaBlock.name.str "mk")
  | 233 => some PSigmaCasesOn.casesName
  | 234 => some (.str .anonymous "InvImage")
  | 304 => some (ConLeche.natName.str "instMod")
  | 308 => some (.str (.str .anonymous "HMod") "hMod")
  | 309 => some (.str .anonymous "instHMod")
  | _ => none

theorem authenticated : Reserved.pointMatches hist (proofPoint false) = true ∧
    Reserved.pointMatches hist (proofPoint true) = true := by decide

end VLean.TermAdmission.NatWitnessPairRecursion
