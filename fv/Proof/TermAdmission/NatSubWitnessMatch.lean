/- Nat.mul.match_1: one Nat.casesOn on the second argument; the zero alternative is stated at the
exported numeral `OfNat.ofNat Nat 0 (instOfNatNat 0)`. -/
import Proof.TermAdmission.NatPredWitnessMatch

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace VLean.TermAdmission.NatMulMatch
open Core Core.Admission Core.Families CoreSoundness
open Core.Recursive (baseFull)
open Core.Families.Example (plug plugCorrect appCheck piCheck bind agrees bindCorrect)
open Core.Families.Example.Natural (N Z S L)
open EqualityElimination (lamCheck)
open NatAddWitnessCases (NatSlots checkN checkZ checkS u mTy sBody casesType fixedConst)
open NatAddWitnessCases.MatchOne (moTy piDefEq appCheckC casesLevels)
open NatWitnessOfNat (numeral)
open NatPredMatch (Slots zeroNum checkZeroNum redZeroNum)

variable {Γ : Context}


def h1T : Expr := .pi N (.app (.app (.bvar 3) (.bvar 0)) zeroNum)
def h2T : Expr := .pi N (.pi N (.app (.app (.bvar 5) (.bvar 1)) (.app S (.bvar 0))))
/-- `Nat.mul.match_1`'s type. -/
def matchType : Expr :=
  .pi moTy (.pi N (.pi N (.pi h1T (.pi h2T (.app (.app (.bvar 4) (.bvar 3)) (.bvar 2))))))
/-- `Nat.mul.match_1`'s value: `Nat.casesOn` on the second argument. -/
def matchValue : Expr :=
  .lam moTy (.lam N (.lam N (.lam h1T (.lam h2T
    (.app (.app (.app (.app (.const 11 [u]) (.lam N (.app (.app (.bvar 5) (.bvar 4)) (.bvar 0)))) (.bvar 2))
      (.app (.bvar 1) (.bvar 3))) (.lam N (.app (.app (.bvar 1) (.bvar 4)) (.bvar 0))))))))

def mo : Expr := .fvar 0 moTy
def nn : Expr := .fvar 1 N
def mm : Expr := .fvar 2 N
def h1T' : Expr := .pi N (.app (.app mo (.bvar 0)) zeroNum)
def h2T' : Expr := .pi N (.pi N (.app (.app mo (.bvar 1)) (.app S (.bvar 0))))
def h1 : Expr := .fvar 3 h1T'
def h2 : Expr := .fvar 4 h2T'
def motive' : Expr := .lam N (.app (.app mo nn) (.bvar 0))
def succBranch : Expr := .lam N (.app (.app h2 nn) (.bvar 0))

theorem betaStep {x : Expr} (lc : x.lbr = 0) :
    Core.Red Γ.1 Γ.2 (.app motive' x) (.app (.app mo nn) x) :=
  Recursive.beta lc (a := N) (b := .app (.app mo nn) (.bvar 0)) (by decide)
    ⟨by simp [Expr.lbr,motive',mo,nn,N,lc],by simp [Recursive.openOne,Expr.lbr,mo,nn,lc]⟩

theorem toMotive {x : Expr} (lc : x.lbr = 0) :
    Core.DefEq Γ.1 Γ.2 (.app (.app mo nn) x) (.app motive' x) true := by
  have forward : Core.DefEq Γ.1 Γ.2 (.app motive' x) (.app (.app mo nn) x) true :=
    baseFull (.defeq_red _ _ _ true true false (betaStep lc) (fun h => nomatch h) (fun _ => rfl)
      (fun _ => .shape_other _ _ [nn,x] (.spine_app _ _ _ [nn] (.spine_app _ _ _ [] (.spine_head _ (fun _ _ h => nomatch h)))) trivial)
      ⟨by simp [Expr.lbr,motive',mo,nn,N,lc],by simp [Expr.lbr,mo,nn,lc],.inr rfl⟩)
  exact baseFull (.defeq_symm _ _ true true forward ⟨by simp [Expr.lbr,mo,nn,lc],by simp [Expr.lbr,motive',mo,nn,N,lc],.inr rfl⟩)


theorem zeroConv (s : Slots Γ) :
    Core.DefEq Γ.1 Γ.2 (.app (.app mo nn) zeroNum) (.app motive' Z) true := by
  have numZ : Core.DefEq Γ.1 Γ.2 Z zeroNum true :=
    baseFull (.defeq_symm _ _ true true
      (baseFull (.defeq_red _ _ _ true true false (redZeroNum s) (fun h => nomatch h) (fun _ => rfl)
        (fun _ => .shape_const _ 1 [] [] (.spine_head _ (fun _ _ h => nomatch h)) s.zeroElim
          (fun _ _ => by decide) (fun _ => by decide))
        ⟨rfl,rfl,.inr rfl⟩))
      ⟨rfl,rfl,.inr rfl⟩)
  have appEq : Core.DefEq Γ.1 Γ.2 (.app (.app mo nn) Z) (.app (.app mo nn) zeroNum) true :=
    baseFull (.defeq_app _ _ _ _ true true (fun h => (h rfl).elim) (fun _ => numZ)
      (.shape_other _ _ [nn,Z] (.spine_app _ _ _ [nn] (.spine_app _ _ _ [] (.spine_head _ (fun _ _ h => nomatch h)))) trivial)
      (.shape_other _ _ [nn,zeroNum] (.spine_app _ _ _ [nn] (.spine_app _ _ _ [] (.spine_head _ (fun _ _ h => nomatch h)))) trivial)
      ⟨rfl,rfl,.inr rfl⟩)
  exact baseFull (.defeq_symm _ _ true true
    (baseFull (.defeq_red _ _ _ true true true (betaStep (x := Z) rfl) (fun _ => appEq)
      (fun h => nomatch h) (fun h => nomatch h) ⟨rfl,rfl,.inr rfl⟩)) ⟨rfl,rfl,.inr rfl⟩)

theorem succConv :
    Core.DefEq Γ.1 Γ.2 (.pi N (.app (.app mo nn) (.app S (.bvar 0)))) (.pi N (.app motive' (.app S (.bvar 0)))) true :=
  piDefEq (d := 6) (by decide) (by decide) (by decide) (by decide) rfl rfl (toMotive (x := .app S (.fvar 6 N)) rfl)

theorem checkMotive' (s : Slots Γ) : Core.Check Γ.1 Γ.2 motive' mTy := by
  have moc : Core.Check Γ.1 Γ.2 mo moTy := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
  have nc : Core.Check Γ.1 Γ.2 nn N := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
  have a1 := appCheck (Γ := Γ) (A := N) (B := .pi N (.sort u)) moc nc rfl (by decide) ⟨rfl,rfl⟩
  have a2 := appCheck (Γ := Γ) (A := N) (B := .sort u) a1 (baseFull (.check_fvar _ _ ⟨rfl,rfl⟩) : Core.Check Γ.1 Γ.2 (.fvar 5 N) N)
    rfl (by decide) ⟨rfl,rfl⟩
  exact lamCheck (Γ := Γ) (D := N) (b := .app (.app mo nn) (.bvar 0)) (T := .sort u) (d := 5) (l := L)
    (checkN s.nat) a2 (by decide) ⟨rfl,rfl⟩ trivial (by decide)

theorem checkSucc (s : Slots Γ) : Core.Check Γ.1 Γ.2 succBranch (.pi N (.app (.app mo nn) (.app S (.bvar 0)))) := by
  have hc : Core.Check Γ.1 Γ.2 h2 h2T' := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
  have nc : Core.Check Γ.1 Γ.2 nn N := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
  have a1 := appCheck (Γ := Γ) (A := N) (B := .pi N (.app (.app mo (.bvar 1)) (.app S (.bvar 0)))) hc nc rfl
    (by decide) ⟨rfl,rfl⟩
  have a2 := appCheck (Γ := Γ) (A := N) (B := .app (.app mo nn) (.app S (.bvar 0))) a1
    (baseFull (.check_fvar _ _ ⟨rfl,rfl⟩) : Core.Check Γ.1 Γ.2 (.fvar 6 N) N) rfl (by decide) ⟨rfl,rfl⟩
  exact lamCheck (Γ := Γ) (D := N) (b := .app (.app h2 nn) (.bvar 0)) (T := .app (.app mo nn) (.app S (.fvar 6 N)))
    (d := 6) (l := L) (checkN s.nat) a2 (by decide) ⟨rfl,rfl⟩
    (by simp [agrees,mo,nn,S,N,moTy]) (by decide)


theorem matchBody (s : Slots Γ) :
    Core.Check Γ.1 Γ.2 (.app (.app (.app (.app (.const 11 [u]) motive') mm) (.app h1 nn)) succBranch)
      (.app motive' mm) := by
  have c0 : Core.Check Γ.1 Γ.2 (.const 11 [u]) casesType :=
    baseFull (.check_const _ _ 0 _ _ _ rfl s.cases casesLevels ⟨rfl,rfl⟩)
  have c1 := appCheck (Γ := Γ) (A := mTy)
    (B := .pi N (.pi (.app (.bvar 1) Z) (.pi (.pi N sBody) (.app (.bvar 3) (.bvar 2))))) c0 (checkMotive' s)
    rfl (by decide) ⟨rfl,rfl⟩
  have mc : Core.Check Γ.1 Γ.2 mm N := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
  have c2 := appCheck (Γ := Γ) (A := N)
    (B := .pi (.app motive' Z) (.pi (.pi N (.app motive' (.app S (.bvar 0)))) (.app motive' (.bvar 2)))) c1 mc rfl
    (by decide) ⟨rfl,rfl⟩
  have h1c : Core.Check Γ.1 Γ.2 h1 h1T' := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
  have nc : Core.Check Γ.1 Γ.2 nn N := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
  have h1n := appCheck (Γ := Γ) (A := N) (B := .app (.app mo (.bvar 0)) zeroNum) h1c nc rfl (by decide) ⟨rfl,rfl⟩
  have c3 := appCheckC (Γ := Γ) (A := .app motive' Z) (A' := .app (.app mo nn) zeroNum)
    (B := .pi (.pi N (.app motive' (.app S (.bvar 0)))) (.app motive' mm)) c2 h1n (fun _ => zeroConv s) rfl
    (by decide) ⟨rfl,rfl⟩
  exact appCheckC (Γ := Γ) (A := .pi N (.app motive' (.app S (.bvar 0))))
    (A' := .pi N (.app (.app mo nn) (.app S (.bvar 0)))) (B := .app motive' mm) c3 (checkSucc s)
    (fun _ => succConv) rfl (by decide) ⟨rfl,rfl⟩


theorem fromMotive {x : Expr} (lc : x.lbr = 0) :
    Core.DefEq Γ.1 Γ.2 (.app motive' x) (.app (.app mo nn) x) true :=
  baseFull (.defeq_red _ _ _ true true false (betaStep lc) (fun h => nomatch h) (fun _ => rfl)
    (fun _ => .shape_other _ _ [nn,x] (.spine_app _ _ _ [nn] (.spine_app _ _ _ [] (.spine_head _ (fun _ _ h => nomatch h)))) trivial)
    ⟨by simp [Expr.lbr,motive',mo,nn,N,lc],by simp [Expr.lbr,mo,nn,lc],.inr rfl⟩)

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
    piCheck (Γ := Γ) (A := N) (B := .app (.app mo (.bvar 0)) zeroNum) (checkN s.nat)
      (appCheck (Γ := Γ) (A := N) (B := .sort u) mo1 (checkZeroNum s) rfl (by decide) ⟨rfl,rfl⟩)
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
              (by simp [agrees,Example.bind,mo,nn,mm,h1,h2,h1T',h2T',moTy,motive',N,S,Z,zeroNum,numeral,apps,List.foldl]) (by decide))
            (by decide) ⟨rfl,rfl⟩
            (by simp [agrees,Example.bind,mo,nn,mm,h1,h2,h1T',h2T',moTy,motive',N,S,Z,zeroNum,numeral,apps,List.foldl]) (by decide))
          (by decide) ⟨rfl,rfl⟩
          (by simp [agrees,Example.bind,mo,nn,mm,h1,h2,h1T',h2T',moTy,motive',N,S,Z,zeroNum,numeral,apps,List.foldl]) (by decide))
        (by decide) ⟨rfl,rfl⟩
        (by simp [agrees,Example.bind,mo,nn,mm,h1,h2,h1T',h2T',moTy,motive',N,S,Z,zeroNum,numeral,apps,List.foldl]) (by decide))
      (by decide) ⟨rfl,rfl⟩
      (by simp [agrees,Example.bind,mo,nn,mm,h1,h2,h1T',h2T',moTy,motive',N,S,Z,zeroNum,numeral,apps,List.foldl]) (by decide)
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
    piCheck (Γ := Γ) (A := N) (B := .app (.app mo (.bvar 0)) zeroNum) (checkN s.nat)
      (appCheck (Γ := Γ) (A := N) (B := .sort u) mo1 (checkZeroNum s) rfl (by decide) ⟨rfl,rfl⟩)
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


end VLean.TermAdmission.NatMulMatch

namespace VLean.TermAdmission.NatMulMatch
open Core Core.Admission Core.Families
open NatPredMatch (Slots)

def matchName : ConLeche.Name := (ConLeche.natName.str "mul").str "match_1"
/-- `Nat.mul.match_1` at index 40, as a transparent definition. -/
def matchPoint : Point := ⟨40,matchName,1,matchType,.definition matchValue⟩

theorem matchClosedType : Closed 1 matchType := ⟨rfl,rfl,by decide⟩
theorem matchClosedValue : Closed 1 matchValue := ⟨rfl,rfl,by decide⟩

theorem matchStep {reserved : Point → Prop} {before : Context} (s : Slots before)
    (fresh : Fresh before 40) (authentic : reserved matchPoint) :
    PointStep reserved before matchPoint (publishPoint before matchPoint) := by
  obtain ⟨k,hk⟩ := matchFormed s
  obtain ⟨inferred,check,conv⟩ := matchChecked s
  refine .admit fresh authentic matchClosedType k hk ?_ ?_
  · intro v h
    obtain rfl := Option.some.inj h
    exact ⟨matchClosedValue,inferred,check,conv⟩
  · intro proof bad; cases bad

theorem matchUnprotected : matchName ∉ Reserved.protectedNames := by decide

theorem matchStepFor {before : Context} (prior : List Declaration) (s : Slots before) (fresh : Fresh before 40) :
    PointStep (fun p => p.name ∈ Reserved.protectedNames → Reserved.pointMatches (canonical prior) p = true)
      before matchPoint (publishPoint before matchPoint) :=
  matchStep s fresh (fun h => absurd h matchUnprotected)

theorem matchAfter (before : Context) :
    (publishPoint before matchPoint).1.constType 40 1 matchType 0 := .inr ⟨rfl,rfl,rfl⟩

end VLean.TermAdmission.NatMulMatch
