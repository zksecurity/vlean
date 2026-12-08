/- Nat.pow.match_1: one Nat.casesOn whose zero alternative takes a Unit and whose motive
argument is the exported numeral `OfNat.ofNat Nat 0 (instOfNatNat 0)`. The checks are generic over
the Unit slots and the numeral helper slots. -/
import Proof.TermAdmission.NatBeqWitnessMatch
import Proof.TermAdmission.NatWitnessOfNat

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace VLean.TermAdmission.NatPredMatch
open Core Core.Admission Core.Families CoreSoundness
open Core.Recursive (baseFull)
open Core.Families.Example (plug plugCorrect appCheck piCheck bind agrees bindCorrect)
open Core.Families.Example.Natural (N Z S L)
open EqualityElimination (lamCheck)
open NatAddWitnessCases (NatSlots checkN checkZ checkS u mTy sBody casesType fixedConst)
open NatAddWitnessCases.MatchOne (piDefEq appCheckC casesLevels)
open NatBeqMatch (Un UU UnitSlots checkUn checkUU cs)
open NatWitnessOfNat (numeral NumeralSlots numeralTyped numeralRed)

variable {Γ : Context}

/-- Everything the match and its consumers read from the history. -/
structure Slots (G : Context) : Prop where
  nat : NatSlots G
  units : UnitSlots G
  numerals : NumeralSlots G
  cases : G.1.constType 11 1 casesType 0
  natAddr : G.1.natAddress 0 = true
  zeroAddr : G.1.natCtorAddress 1 = some false
  succAddr : G.1.natCtorAddress 2 = some true
  zeroElim : G.1.eliminator 1 = false

def zeroNum : Expr := numeral 0

theorem Slots.support {G : Context} (s : Slots G) : Core.NatSlots G.1 :=
  ⟨⟨1,0,_,s.zeroAddr,s.nat.zero⟩,⟨2,0,_,s.succAddr,s.nat.succ⟩⟩

theorem checkZeroNum {G : Context} (s : Slots G) : Core.Check G.1 G.2 zeroNum N :=
  numeralTyped s.numerals (by unfold natBounded; decide) s.natAddr s.support

theorem redZeroNum {G : Context} (s : Slots G) : Core.Red G.1 G.2 zeroNum Z :=
  baseFull (.red_trans _ _ _ (numeralRed s.numerals 0)
    (baseFull (.red_nat_zero NaturalLiteral.zeroLiteral 1 0 _ rfl s.zeroAddr s.nat.zero ⟨rfl,rfl⟩)) ⟨rfl,rfl⟩)

def h1T : Expr := .pi Un (.app (.bvar 2) zeroNum)
def h2T : Expr := .pi N (.app (.bvar 3) (.app S (.bvar 0)))

/-- `Nat.pow.match_1`'s type. -/
def matchType : Expr := .pi mTy (.pi N (.pi h1T (.pi h2T (.app (.bvar 3) (.bvar 2)))))

/-- `Nat.pow.match_1`'s value. -/
def matchValue : Expr :=
  .lam mTy (.lam N (.lam h1T (.lam h2T
    (cs (.lam N (.app (.bvar 4) (.bvar 0))) (.bvar 2) (.app (.bvar 1) UU) (.lam N (.app (.bvar 1) (.bvar 0)))))))

def mo : Expr := .fvar 0 mTy
def xx : Expr := .fvar 1 N
def h1T' : Expr := .pi Un (.app mo zeroNum)
def h2T' : Expr := .pi N (.app mo (.app S (.bvar 0)))
def h1 : Expr := .fvar 2 h1T'
def h2 : Expr := .fvar 3 h2T'
def motive : Expr := .lam N (.app mo (.bvar 0))
def branch : Expr := .lam N (.app h2 (.bvar 0))

theorem betaStep {x : Expr} (lc : x.lbr = 0) :
    Core.Red Γ.1 Γ.2 (.app motive x) (.app mo x) :=
  Recursive.beta lc (a := N) (b := .app mo (.bvar 0)) (by decide)
    ⟨by simp [Expr.lbr,motive,mo,N,lc],by simp [Recursive.openOne,Expr.lbr,mo,lc]⟩

theorem fromMotive {x : Expr} (lc : x.lbr = 0) :
    Core.DefEq Γ.1 Γ.2 (.app motive x) (.app mo x) true :=
  baseFull (.defeq_red _ _ _ true true false (betaStep lc) (fun h => nomatch h) (fun _ => rfl)
    (fun _ => .shape_other _ _ [x] (.spine_app _ _ _ [] (.spine_head _ (fun _ _ h => nomatch h))) trivial)
    ⟨by simp [Expr.lbr,motive,mo,N,lc],by simp [Expr.lbr,mo,lc],.inr rfl⟩)

theorem toMotive {x : Expr} (lc : x.lbr = 0) :
    Core.DefEq Γ.1 Γ.2 (.app mo x) (.app motive x) true :=
  baseFull (.defeq_symm _ _ true true (fromMotive lc)
    ⟨by simp [Expr.lbr,mo,lc],by simp [Expr.lbr,motive,mo,N,lc],.inr rfl⟩)

/-- The numeral and `Nat.zero` agree under the motive. -/
theorem zeroConv (s : Slots Γ) :
    Core.DefEq Γ.1 Γ.2 (.app mo zeroNum) (.app motive Z) true := by
  have numZ : Core.DefEq Γ.1 Γ.2 Z zeroNum true :=
    baseFull (.defeq_symm _ _ true true
      (baseFull (.defeq_red _ _ _ true true false (redZeroNum s) (fun h => nomatch h) (fun _ => rfl)
        (fun _ => .shape_const _ 1 [] [] (.spine_head _ (fun _ _ h => nomatch h)) s.zeroElim
          (fun _ _ => by decide) (fun _ => by decide))
        ⟨rfl,rfl,.inr rfl⟩))
      ⟨rfl,rfl,.inr rfl⟩)
  have appEq : Core.DefEq Γ.1 Γ.2 (.app mo Z) (.app mo zeroNum) true :=
    baseFull (.defeq_app _ _ _ _ true true (fun h => (h rfl).elim) (fun _ => numZ)
      (.shape_other _ _ [Z] (.spine_app _ _ _ [] (.spine_head _ (fun _ _ h => nomatch h))) trivial)
      (.shape_other _ _ [zeroNum] (.spine_app _ _ _ [] (.spine_head _ (fun _ _ h => nomatch h))) trivial)
      ⟨rfl,rfl,.inr rfl⟩)
  exact baseFull (.defeq_symm _ _ true true
    (baseFull (.defeq_red _ _ _ true true true (betaStep (x := Z) rfl) (fun _ => appEq)
      (fun h => nomatch h) (fun h => nomatch h) ⟨rfl,rfl,.inr rfl⟩)) ⟨rfl,rfl,.inr rfl⟩)

theorem succConv :
    Core.DefEq Γ.1 Γ.2 (.pi N (.app mo (.app S (.bvar 0)))) (.pi N (.app motive (.app S (.bvar 0)))) true :=
  piDefEq (d := 4) (by decide) (by decide) (by decide) (by decide) rfl rfl (toMotive (x := .app S (.fvar 4 N)) rfl)

theorem checkMotive (slots : NatSlots Γ) : Core.Check Γ.1 Γ.2 motive mTy := by
  have moc : Core.Check Γ.1 Γ.2 mo mTy := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
  have a1 := appCheck (Γ := Γ) (A := N) (B := .sort u) moc
    (baseFull (.check_fvar _ _ ⟨rfl,rfl⟩) : Core.Check Γ.1 Γ.2 (.fvar 4 N) N) rfl (by decide) ⟨rfl,rfl⟩
  exact lamCheck (Γ := Γ) (D := N) (b := .app mo (.bvar 0)) (T := .sort u) (d := 4) (l := L)
    (checkN slots) a1 (by decide) ⟨rfl,rfl⟩ trivial (by decide)

theorem checkBranch (slots : NatSlots Γ) :
    Core.Check Γ.1 Γ.2 branch (.pi N (.app mo (.app S (.bvar 0)))) := by
  have hc : Core.Check Γ.1 Γ.2 h2 h2T' := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
  have a := appCheck (Γ := Γ) (A := N) (B := .app mo (.app S (.bvar 0))) hc
    (baseFull (.check_fvar _ _ ⟨rfl,rfl⟩) : Core.Check Γ.1 Γ.2 (.fvar 4 N) N) rfl (by decide) ⟨rfl,rfl⟩
  exact lamCheck (Γ := Γ) (D := N) (b := .app h2 (.bvar 0)) (T := .app mo (.app S (.fvar 4 N))) (d := 4) (l := L)
    (checkN slots) a (by decide) ⟨rfl,rfl⟩ (by simp [agrees,mo,S,N,mTy]) (by decide)

theorem matchBody (s : Slots Γ) :
    Core.Check Γ.1 Γ.2 (cs motive xx (.app h1 UU) branch) (.app motive xx) := by
  have c0 : Core.Check Γ.1 Γ.2 (.const 11 [u]) casesType :=
    baseFull (.check_const _ _ 0 _ _ _ rfl s.cases casesLevels ⟨rfl,rfl⟩)
  have c1 := appCheck (Γ := Γ) (A := mTy)
    (B := .pi N (.pi (.app (.bvar 1) Z) (.pi (.pi N sBody) (.app (.bvar 3) (.bvar 2))))) c0 (checkMotive s.nat)
    rfl (by decide) ⟨rfl,rfl⟩
  have xc : Core.Check Γ.1 Γ.2 xx N := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
  have c2 := appCheck (Γ := Γ) (A := N)
    (B := .pi (.app motive Z) (.pi (.pi N (.app motive (.app S (.bvar 0)))) (.app motive (.bvar 2)))) c1 xc rfl
    (by decide) ⟨rfl,rfl⟩
  have h1c : Core.Check Γ.1 Γ.2 h1 h1T' := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
  have h1u := appCheck (Γ := Γ) (A := Un) (B := .app mo zeroNum) h1c (checkUU s.units) rfl (by decide) ⟨rfl,rfl⟩
  have c3 := appCheckC (Γ := Γ) (A := .app motive Z) (A' := .app mo zeroNum)
    (B := .pi (.pi N (.app motive (.app S (.bvar 0)))) (.app motive xx)) c2 h1u
    (fun _ => zeroConv s) rfl (by decide) ⟨rfl,rfl⟩
  exact appCheckC (Γ := Γ) (A := .pi N (.app motive (.app S (.bvar 0))))
    (A' := .pi N (.app mo (.app S (.bvar 0)))) (B := .app motive xx) c3
    (checkBranch s.nat) (fun _ => succConv) rfl (by decide) ⟨rfl,rfl⟩

theorem moSort (slots : NatSlots Γ) : ∃ k, Core.Check Γ.1 Γ.2 mTy (.sort k) :=
  ⟨_,piCheck (Γ := Γ) (A := N) (B := .sort u) (checkN slots) (baseFull (.check_sort _ ⟨rfl,rfl⟩))
    (by familyImaxFact) rfl⟩

theorem sorts (s : Slots Γ) :
    Core.Check Γ.1 Γ.2 h1T' (.sort u) ∧ Core.Check Γ.1 Γ.2 h2T' (.sort u) := by
  have moc : Core.Check Γ.1 Γ.2 mo mTy := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
  have f1 : Core.Check Γ.1 Γ.2 (.fvar 1 N) N := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
  have s1 := appCheck (Γ := Γ) (A := N) (B := N) (checkS s.nat) f1 rfl (by decide) ⟨rfl,rfl⟩
  refine ⟨?_,?_⟩
  · exact piCheck (Γ := Γ) (A := Un) (B := .app mo zeroNum) (checkUn s.units)
      (appCheck (Γ := Γ) (A := N) (B := .sort u) moc (checkZeroNum s) rfl (by decide) ⟨rfl,rfl⟩)
      (by familyImaxFact) rfl
  · exact piCheck (Γ := Γ) (A := N) (B := .app mo (.app S (.bvar 0))) (checkN s.nat)
      (appCheck (Γ := Γ) (A := N) (B := .sort u) moc s1 rfl (by decide) ⟨rfl,rfl⟩) (by familyImaxFact) rfl

theorem matchChecked (s : Slots Γ) :
    ∃ inferred, Core.Check Γ.1 Γ.2 matchValue inferred ∧ Converts Γ inferred matchType := by
  obtain ⟨k,moS⟩ := moSort s.nat
  obtain ⟨s1,s2⟩ := sorts s
  have top : Core.Check Γ.1 Γ.2 matchValue _ :=
    lamCheck (Γ := Γ) (D := mTy) (b := _) (T := _) (d := 0) (l := _) moS
      (lamCheck (Γ := Γ) (D := N) (b := _) (T := _) (d := 1) (l := L) (checkN s.nat)
        (lamCheck (Γ := Γ) (D := h1T') (b := _) (T := _) (d := 2) (l := u) s1
          (lamCheck (Γ := Γ) (D := h2T') (b := _) (T := _) (d := 3) (l := u) s2
            (matchBody s) (by decide) ⟨rfl,rfl⟩
            (by simp [agrees,Example.bind,mo,xx,h1,h2,h1T',h2T',mTy,motive,branch,cs,N,S,Z,Un,UU,NatBeqMatch.cs,zeroNum,numeral,apps,List.foldl]) (by decide))
          (by decide) ⟨rfl,rfl⟩
          (by simp [agrees,Example.bind,mo,xx,h1,h2,h1T',h2T',mTy,motive,branch,cs,N,S,Z,Un,UU,NatBeqMatch.cs,zeroNum,numeral,apps,List.foldl]) (by decide))
        (by decide) ⟨rfl,rfl⟩
        (by simp [agrees,Example.bind,mo,xx,h1,h2,h1T',h2T',mTy,motive,branch,cs,N,S,Z,Un,UU,NatBeqMatch.cs,zeroNum,numeral,apps,List.foldl]) (by decide))
      (by decide) ⟨rfl,rfl⟩
      (by simp [agrees,Example.bind,mo,xx,h1,h2,h1T',h2T',mTy,motive,branch,cs,N,S,Z,Un,UU,NatBeqMatch.cs,zeroNum,numeral,apps,List.foldl]) (by decide)
  exact ⟨_,top,.inr (piDefEq (d := 0) (mode := false) (by decide) (by decide) (by decide) (by decide) rfl rfl
    (piDefEq (d := 1) (by decide) (by decide) (by decide) (by decide) rfl rfl
      (piDefEq (d := 2) (by decide) (by decide) (by decide) (by decide) rfl rfl
        (piDefEq (d := 3) (by decide) (by decide) (by decide) (by decide) rfl rfl
          (fromMotive (x := xx) rfl)))))⟩

theorem matchFormed (s : Slots Γ) : ∃ k, HasSort Γ matchType k := by
  obtain ⟨k,moS⟩ := moSort s.nat
  obtain ⟨s1,s2⟩ := sorts s
  have moS' := piCheck (Γ := Γ) (A := N) (B := .sort u) (checkN s.nat) (baseFull (.check_sort _ ⟨rfl,rfl⟩))
    (by familyImaxFact) rfl
  have moc : Core.Check Γ.1 Γ.2 mo mTy := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
  have xc : Core.Check Γ.1 Γ.2 xx N := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
  have t5 : Core.Check Γ.1 Γ.2 (.app mo xx) (.sort u) :=
    appCheck (Γ := Γ) (A := N) (B := .sort u) moc xc rfl (by decide) ⟨rfl,rfl⟩
  have c4 := piCheck (Γ := Γ) (A := h2T') (B := .app mo xx) s2 t5 (by familyImaxFact) rfl
  have c3 := piCheck (Γ := Γ) (A := h1T') (B := .pi h2T' (.app mo xx)) s1 c4 (by familyImaxFact) rfl
  have c2 := piCheck (Γ := Γ) (A := N) (B := .pi h1T' (.pi h2T' (.app mo (.bvar 2)))) (checkN s.nat) c3
    (by familyImaxFact) rfl
  exact ⟨_,_,piCheck (Γ := Γ) (A := mTy) (B := .pi N (.pi h1T (.pi h2T (.app (.bvar 3) (.bvar 2)))))
    moS' c2 (by familyImaxFact) rfl,.inl rfl⟩


end VLean.TermAdmission.NatPredMatch

namespace VLean.TermAdmission.NatPredMatch
open Core Core.Admission Core.Families

def matchName : ConLeche.Name := (ConLeche.natName.str "pow").str "match_1"
/-- `Nat.pow.match_1` at index 36, as a transparent definition. -/
def matchPoint : Point := ⟨36,matchName,1,matchType,.definition matchValue⟩

theorem matchClosedType : Closed 1 matchType := ⟨rfl,rfl,by decide⟩
theorem matchClosedValue : Closed 1 matchValue := ⟨rfl,rfl,by decide⟩

theorem matchStep {reserved : Point → Prop} {before : Context} (s : Slots before)
    (fresh : Fresh before 36) (authentic : reserved matchPoint) :
    PointStep reserved before matchPoint (publishPoint before matchPoint) := by
  obtain ⟨k,hk⟩ := matchFormed s
  obtain ⟨inferred,check,conv⟩ := matchChecked s
  refine .admit fresh authentic matchClosedType k hk ?_ ?_
  · intro v h
    obtain rfl := Option.some.inj h
    exact ⟨matchClosedValue,inferred,check,conv⟩
  · intro proof bad; cases bad

theorem matchUnprotected : matchName ∉ Reserved.protectedNames := by decide

theorem matchStepFor {before : Context} (prior : List Declaration) (s : Slots before) (fresh : Fresh before 36) :
    PointStep (fun p => p.name ∈ Reserved.protectedNames → Reserved.pointMatches (canonical prior) p = true)
      before matchPoint (publishPoint before matchPoint) :=
  matchStep s fresh (fun h => absurd h matchUnprotected)

theorem matchAfter (before : Context) :
    (publishPoint before matchPoint).1.constType 36 1 matchType 0 := .inr ⟨rfl,rfl,rfl⟩

end VLean.TermAdmission.NatPredMatch
