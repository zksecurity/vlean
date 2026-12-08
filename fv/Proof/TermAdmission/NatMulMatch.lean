/- The exported Nat.mul match helper uses an elaborated numeral in its
zero minor's type. The admission checks that numeral against Nat.zero. -/
import Proof.TermAdmission.NatWitnessOfNat

set_option autoImplicit false
set_option linter.unusedSimpArgs false
namespace VLean.TermAdmission.NatMulMatch
open Core Core.Admission Core.Families CoreSoundness
open Core.Recursive (baseFull)
open Core.Families.Example (appCheck piCheck agrees)
open Core.Families.Example.Natural (N Z S L)
open EqualityElimination (lamCheck)
open NatAddWitnessCases (NatSlots checkN checkS u mTy sBody casesType)
open NatAddWitnessCases.MatchOne
  (moTy h2T mo nn mm h2T' h2 motive' succBranch piDefEq appCheckC casesLevels
    checkMotive' checkSucc succConv fromMotive)

def numZero := NatWitnessOfNat.numeral 0
def h1T : Expr := .pi N (.app (.app (.bvar 3) (.bvar 0)) numZero)
def h1T' : Expr := .pi N (.app (.app mo (.bvar 0)) numZero)
def h1 : Expr := .fvar 3 h1T'

def matchType : Expr :=
  .pi moTy (.pi N (.pi N (.pi h1T (.pi h2T (.app (.app (.bvar 4) (.bvar 3)) (.bvar 2))))))
def matchValue : Expr :=
  .lam moTy (.lam N (.lam N (.lam h1T (.lam h2T
    (.app (.app (.app (.app (.const 11 [u]) (.lam N (.app (.app (.bvar 5) (.bvar 4)) (.bvar 0)))) (.bvar 2))
      (.app (.bvar 1) (.bvar 3))) (.lam N (.app (.app (.bvar 1) (.bvar 4)) (.bvar 0))))))))

structure Slots (G : Context) : Prop where
  nat : NatSlots G
  cases : G.1.constType 11 1 casesType 0
  numerals : NatWitnessOfNat.NumeralSlots G
  natAddress : G.1.natAddress 0 = true
  natSupport : Core.NatSlots G.1
  zeroPin : G.1.natCtorAddress 1 = some false
  zeroElim : G.1.eliminator 1 = false

variable {Γ : Context}

private theorem numZeroToMotive (s : Slots Γ) :
    Core.DefEq Γ.1 Γ.2 (.app (.app mo nn) numZero) (.app motive' Z) true := by
  have shape (a : Expr) : Shape Γ.1 (.app (.app mo nn) a) :=
    .shape_other _ _ [nn,a] (.spine_app _ _ _ [nn] (.spine_app _ _ _ [] (.spine_head _ (fun _ _ h => nomatch h)))) trivial
  have rz : Core.Red Γ.1 Γ.2 (.natLit 0) Z :=
    baseFull (.red_nat_zero NaturalLiteral.zeroLiteral 1 0 _ rfl s.zeroPin s.nat.zero ⟨rfl,rfl⟩)
  have reduce := baseFull (.red_trans _ _ _ (NatWitnessOfNat.numeralRed s.numerals 0) rz ⟨rfl,rfl⟩)
  have eq : Core.DefEq Γ.1 Γ.2 numZero Z true :=
    baseFull (.defeq_red _ _ _ true true false reduce (fun h => nomatch h) (fun _ => rfl)
      (fun _ => .shape_const _ 1 [] [] (.spine_head _ (fun _ _ h => nomatch h))
        s.zeroElim (fun _ _ h => nomatch h) (fun _ h => nomatch h))
      ⟨rfl,rfl,.inr rfl⟩)
  have rows : Core.DefEq Γ.1 Γ.2 (.app (.app mo nn) Z) (.app (.app mo nn) numZero) true :=
    baseFull (.defeq_app _ _ _ _ true true (fun h => (h rfl).elim)
      (fun _ => baseFull (.defeq_symm _ _ true true eq ⟨rfl,rfl,.inr rfl⟩))
      (shape Z) (shape numZero) ⟨rfl,rfl,.inr rfl⟩)
  have forward : Core.DefEq Γ.1 Γ.2 (.app motive' Z) (.app (.app mo nn) numZero) true :=
    baseFull (.defeq_red _ _ _ true true true (NatAddWitnessCases.MatchOne.betaStep rfl)
      (fun _ => rows) (fun h => nomatch h) (fun h => nomatch h) ⟨rfl,rfl,.inr rfl⟩)
  exact baseFull (.defeq_symm _ _ true true forward ⟨rfl,rfl,.inr rfl⟩)

theorem matchBody (s : Slots Γ) :
    Core.Check Γ.1 Γ.2 (.app (.app (.app (.app (.const 11 [u]) motive') mm) (.app h1 nn)) succBranch)
      (.app motive' mm) := by
  have c0 : Core.Check Γ.1 Γ.2 (.const 11 [u]) casesType :=
    baseFull (.check_const _ _ 0 _ _ _ rfl s.cases casesLevels ⟨rfl,rfl⟩)
  have c1 := appCheck (Γ := Γ) (A := mTy)
    (B := .pi N (.pi (.app (.bvar 1) Z) (.pi (.pi N sBody) (.app (.bvar 3) (.bvar 2))))) c0 (checkMotive' s.nat)
    rfl (by decide) ⟨rfl,rfl⟩
  have mc : Core.Check Γ.1 Γ.2 mm N := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
  have c2 := appCheck (Γ := Γ) (A := N)
    (B := .pi (.app motive' Z) (.pi (.pi N (.app motive' (.app S (.bvar 0)))) (.app motive' (.bvar 2)))) c1 mc rfl
    (by decide) ⟨rfl,rfl⟩
  have h1c : Core.Check Γ.1 Γ.2 h1 h1T' := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
  have nc : Core.Check Γ.1 Γ.2 nn N := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
  have h1n := appCheck (Γ := Γ) (A := N) (B := .app (.app mo (.bvar 0)) numZero) h1c nc rfl (by decide) ⟨rfl,rfl⟩
  have c3 := appCheckC (Γ := Γ) (A := .app motive' Z) (A' := .app (.app mo nn) numZero)
    (B := .pi (.pi N (.app motive' (.app S (.bvar 0)))) (.app motive' mm)) c2 h1n (fun _ => numZeroToMotive s) rfl
    (by decide) ⟨rfl,rfl⟩
  exact appCheckC (Γ := Γ) (A := .pi N (.app motive' (.app S (.bvar 0))))
    (A' := .pi N (.app (.app mo nn) (.app S (.bvar 0)))) (B := .app motive' mm) c3 (checkSucc s.nat)
    (fun _ => succConv) rfl (by decide) ⟨rfl,rfl⟩


theorem matchChecked (s : Slots Γ) :
    ∃ inferred, Core.Check Γ.1 Γ.2 matchValue inferred ∧ Converts Γ inferred matchType := by
  have moSort := piCheck (Γ := Γ) (A := N) (B := .pi N (.sort u)) (checkN s.nat)
    (piCheck (Γ := Γ) (A := N) (B := .sort u) (checkN s.nat) (baseFull (.check_sort _ ⟨rfl,rfl⟩))
      (by familyImaxFact) rfl) (by familyImaxFact) rfl
  have moc : Core.Check Γ.1 Γ.2 mo moTy := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
  have f1 : Core.Check Γ.1 Γ.2 (.fvar 1 N) N := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
  have f2 : Core.Check Γ.1 Γ.2 (.fvar 2 N) N := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
  have mo1 := appCheck (Γ := Γ) (A := N) (B := .pi N (.sort u)) moc f1 rfl (by decide) ⟨rfl,rfl⟩
  have mo11 := appCheck (Γ := Γ) (A := N) (B := .sort u) mo1 f1 rfl (by decide) ⟨rfl,rfl⟩
  have mo12 := appCheck (Γ := Γ) (A := N) (B := .sort u) mo1 f2 rfl (by decide) ⟨rfl,rfl⟩
  have h1Sort : Core.Check Γ.1 Γ.2 h1T' (.sort u) :=
    piCheck (Γ := Γ) (A := N) (B := .app (.app mo (.bvar 0)) numZero) (checkN s.nat)
      (appCheck (Γ := Γ) (A := N) (B := .sort u) mo1 (NatWitnessOfNat.numeralTyped (n := 0) s.numerals (by unfold natBounded; decide) s.natAddress s.natSupport) rfl (by decide) ⟨rfl,rfl⟩)
      (by familyImaxFact) rfl
  have h2Sort : Core.Check Γ.1 Γ.2 h2T' (.sort u) :=
    piCheck (Γ := Γ) (A := N) (B := .pi N (.app (.app mo (.bvar 1)) (.app S (.bvar 0)))) (checkN s.nat)
      (piCheck (Γ := Γ) (A := N) (B := .app (.app mo nn) (.app S (.bvar 0))) (checkN s.nat)
        (appCheck (Γ := Γ) (A := N) (B := .sort u) mo1 (appCheck (Γ := Γ) (A := N) (B := N) (checkS s.nat) f2 rfl
          (by decide) ⟨rfl,rfl⟩) rfl (by decide) ⟨rfl,rfl⟩) (by familyImaxFact) rfl)
      (by familyImaxFact) rfl
  have top : Core.Check Γ.1 Γ.2 matchValue _ :=
    lamCheck (Γ := Γ) (D := moTy) (b := _) (T := _) (d := 0) (l := _) moSort
      (lamCheck (Γ := Γ) (D := N) (b := _) (T := _) (d := 1) (l := L) (checkN s.nat)
        (lamCheck (Γ := Γ) (D := N) (b := _) (T := _) (d := 2) (l := L) (checkN s.nat)
          (lamCheck (Γ := Γ) (D := h1T') (b := _) (T := _) (d := 3) (l := u) h1Sort
            (lamCheck (Γ := Γ) (D := h2T') (b := _) (T := _) (d := 4) (l := u) h2Sort
              (matchBody s) (by decide) ⟨rfl,rfl⟩
              (by simp [agrees,Example.bind,mo,nn,mm,h1,h2,h1T',h2T',moTy,motive',N,S,Z,numZero,NatWitnessOfNat.numeral,apps]) (by decide))
            (by decide) ⟨rfl,rfl⟩
            (by simp [agrees,Example.bind,mo,nn,mm,h1,h2,h1T',h2T',moTy,motive',N,S,Z,numZero,NatWitnessOfNat.numeral,apps]) (by decide))
          (by decide) ⟨rfl,rfl⟩
          (by simp [agrees,Example.bind,mo,nn,mm,h1,h2,h1T',h2T',moTy,motive',N,S,Z,numZero,NatWitnessOfNat.numeral,apps]) (by decide))
        (by decide) ⟨rfl,rfl⟩
        (by simp [agrees,Example.bind,mo,nn,mm,h1,h2,h1T',h2T',moTy,motive',N,S,Z,numZero,NatWitnessOfNat.numeral,apps]) (by decide))
      (by decide) ⟨rfl,rfl⟩
      (by simp [agrees,Example.bind,mo,nn,mm,h1,h2,h1T',h2T',moTy,motive',N,S,Z,numZero,NatWitnessOfNat.numeral,apps]) (by decide)
  exact ⟨_,top,.inr (piDefEq (d := 0) (mode := false) (by decide) (by decide) (by decide) (by decide) rfl rfl
    (piDefEq (d := 1) (by decide) (by decide) (by decide) (by decide) rfl rfl
      (piDefEq (d := 2) (by decide) (by decide) (by decide) (by decide) rfl rfl
        (piDefEq (d := 3) (by decide) (by decide) (by decide) (by decide) rfl rfl
          (piDefEq (d := 4) (by decide) (by decide) (by decide) (by decide) rfl rfl
            (fromMotive rfl))))))⟩


theorem matchFormed (s : Slots Γ) : ∃ k, HasSort Γ matchType k := by
  have moSort := piCheck (Γ := Γ) (A := N) (B := .pi N (.sort u)) (checkN s.nat)
    (piCheck (Γ := Γ) (A := N) (B := .sort u) (checkN s.nat) (baseFull (.check_sort _ ⟨rfl,rfl⟩))
      (by familyImaxFact) rfl) (by familyImaxFact) rfl
  have moc : Core.Check Γ.1 Γ.2 mo moTy := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
  have nc : Core.Check Γ.1 Γ.2 nn N := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
  have mc : Core.Check Γ.1 Γ.2 mm N := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
  have f1 : Core.Check Γ.1 Γ.2 (.fvar 1 N) N := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
  have f2 : Core.Check Γ.1 Γ.2 (.fvar 2 N) N := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
  have mo1 := appCheck (Γ := Γ) (A := N) (B := .pi N (.sort u)) moc f1 rfl (by decide) ⟨rfl,rfl⟩
  have h1Sort : Core.Check Γ.1 Γ.2 h1T' (.sort u) :=
    piCheck (Γ := Γ) (A := N) (B := .app (.app mo (.bvar 0)) numZero) (checkN s.nat)
      (appCheck (Γ := Γ) (A := N) (B := .sort u) mo1 (NatWitnessOfNat.numeralTyped (n := 0) s.numerals (by unfold natBounded; decide) s.natAddress s.natSupport) rfl (by decide) ⟨rfl,rfl⟩)
      (by familyImaxFact) rfl
  have h2Sort : Core.Check Γ.1 Γ.2 h2T' (.sort u) :=
    piCheck (Γ := Γ) (A := N) (B := .pi N (.app (.app mo (.bvar 1)) (.app S (.bvar 0)))) (checkN s.nat)
      (piCheck (Γ := Γ) (A := N) (B := .app (.app mo nn) (.app S (.bvar 0))) (checkN s.nat)
        (appCheck (Γ := Γ) (A := N) (B := .sort u) mo1 (appCheck (Γ := Γ) (A := N) (B := N) (checkS s.nat) f2 rfl
          (by decide) ⟨rfl,rfl⟩) rfl (by decide) ⟨rfl,rfl⟩) (by familyImaxFact) rfl)
      (by familyImaxFact) rfl
  have mo2 := appCheck (Γ := Γ) (A := N) (B := .pi N (.sort u)) moc nc rfl (by decide) ⟨rfl,rfl⟩
  have t5 : Core.Check Γ.1 Γ.2 (.app (.app mo nn) mm) (.sort u) :=
    appCheck (Γ := Γ) (A := N) (B := .sort u) mo2 mc rfl (by decide) ⟨rfl,rfl⟩
  have c5 := piCheck (Γ := Γ) (A := h2T') (B := .app (.app mo nn) mm) h2Sort t5 (by familyImaxFact) rfl
  have c4 := piCheck (Γ := Γ) (A := h1T') (B := .pi h2T' (.app (.app mo nn) mm)) h1Sort c5 (by familyImaxFact) rfl
  have c3 := piCheck (Γ := Γ) (A := N) (B := .pi h1T' (.pi h2T' (.app (.app mo nn) (.bvar 2)))) (checkN s.nat) c4
    (by familyImaxFact) rfl
  have c2 := piCheck (Γ := Γ) (A := N)
    (B := .pi N (.pi h1T' (.pi h2T' (.app (.app mo (.bvar 3)) (.bvar 2))))) (checkN s.nat) c3 (by familyImaxFact) rfl
  exact ⟨_,_,piCheck (Γ := Γ) (A := moTy)
    (B := .pi N (.pi N (.pi h1T (.pi h2T (.app (.app (.bvar 4) (.bvar 3)) (.bvar 2)))))) moSort c2
    (by familyImaxFact) rfl,.inl rfl⟩

def matchName : ConLeche.Name := (ConLeche.natName.str "mul").str "match_1"
def pointAt (i : Nat) : Point := ⟨i,matchName,1,matchType,.definition matchValue⟩
def point : Point := pointAt 33

theorem stepAt {G : Context} {auth : Point → Prop} (s : Slots G) {i : Nat} (fresh : Fresh G i)
    (matched : auth (pointAt i)) : PointStep auth G (pointAt i) (publishPoint G (pointAt i)) := by
  obtain ⟨k,formed⟩ := matchFormed s
  obtain ⟨inferred,check,conv⟩ := matchChecked s
  refine .admit fresh matched ⟨rfl,rfl,by change exprLpb matchType ≤ 1; decide⟩ k formed ?_ (fun _ h => nomatch h)
  intro body h
  obtain rfl := Option.some.inj h
  exact ⟨⟨rfl,rfl,by change exprLpb matchValue ≤ 1; decide⟩,inferred,check,conv⟩

theorem step {G : Context} {auth : Point → Prop} (s : Slots G) (fresh : Fresh G 33)
    (matched : auth point) : PointStep auth G point (publishPoint G point) :=
  stepAt s fresh matched

end VLean.TermAdmission.NatMulMatch
