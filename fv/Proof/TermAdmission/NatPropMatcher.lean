/- The proposition-valued, zero-constructor matcher used by the exported
proofs of Nat.zero_le and Nat.pred_le. Both bodies are identical. -/
import Proof.TermAdmission.NatBeqWitnessMatch
import Spec.ArithmeticCertificate.Data

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace VLean.TermAdmission.NatPropMatch
open Core Core.Admission Core.Families CoreSoundness
open Core.Recursive (baseFull)
open Core.Families.Example (plug plugCorrect appCheck piCheck bind agrees bindCorrect)
open Core.Families.Example.Natural (N Z S L)
open EqualityElimination (lamCheck)
open NatAddWitnessCases (NatSlots checkN checkZ checkS sBody casesType)
open NatAddWitnessCases.MatchOne (piDefEq appCheckC)
open NatBeqMatch (Un UU UnitSlots checkUn checkUU)

variable {Γ : Context}

/-- Everything the match and its consumers read from the history. -/
structure Slots (G : Context) : Prop where
  nat : NatSlots G
  units : UnitSlots G
  cases : G.1.constType 11 1 casesType 0

def u : Level := .zero
def mTy : Expr := .pi N (.sort u)
def cs (m x z s : Expr) : Expr := apps (.const 11 [u]) [m,x,z,s]

private def casesAtZero : Expr :=
  .pi mTy (.pi N (.pi (.app (.bvar 1) Z) (.pi (.pi N sBody) (.app (.bvar 3) (.bvar 2)))))

private theorem casesLevels : LInstS casesType [u] casesAtZero := by
  unfold casesType casesAtZero mTy sBody NatAddWitnessCases.mTy NatAddWitnessCases.u u
  repeat' first
  | exact .linsts_skip _ _ rfl rfl
  | exact .lget_last [] _ _ rfl
  | apply LInstS.linsts_pi <;> try rfl
  | apply LInstS.linsts_app <;> try rfl
  | apply LInstS.linsts_sort <;> try rfl
  | apply LInstLS.linstls_param

def h1T : Expr := .pi Un (.app (.bvar 2) Z)
def h2T : Expr := .pi N (.app (.bvar 3) (.app S (.bvar 0)))

/-- `The Nat matcher at Prop`'s type. -/
def matchType : Expr := .pi mTy (.pi N (.pi h1T (.pi h2T (.app (.bvar 3) (.bvar 2)))))

/-- `The Nat matcher at Prop`'s value. -/
def matchValue : Expr :=
  .lam mTy (.lam N (.lam h1T (.lam h2T
    (cs (.lam N (.app (.bvar 4) (.bvar 0))) (.bvar 2) (.app (.bvar 1) UU) (.lam N (.app (.bvar 1) (.bvar 0)))))))

def mo : Expr := .fvar 0 mTy
def xx : Expr := .fvar 1 N
def h1T' : Expr := .pi Un (.app mo Z)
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
  have c0 : Core.Check Γ.1 Γ.2 (.const 11 [u]) casesAtZero :=
    baseFull (.check_const _ _ 0 _ _ _ rfl s.cases casesLevels ⟨rfl,rfl⟩)
  have c1 := appCheck (Γ := Γ) (A := mTy)
    (B := .pi N (.pi (.app (.bvar 1) Z) (.pi (.pi N sBody) (.app (.bvar 3) (.bvar 2))))) c0 (checkMotive s.nat)
    rfl (by decide) ⟨rfl,rfl⟩
  have xc : Core.Check Γ.1 Γ.2 xx N := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
  have c2 := appCheck (Γ := Γ) (A := N)
    (B := .pi (.app motive Z) (.pi (.pi N (.app motive (.app S (.bvar 0)))) (.app motive (.bvar 2)))) c1 xc rfl
    (by decide) ⟨rfl,rfl⟩
  have h1c : Core.Check Γ.1 Γ.2 h1 h1T' := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
  have h1u := appCheck (Γ := Γ) (A := Un) (B := .app mo Z) h1c (checkUU s.units) rfl (by decide) ⟨rfl,rfl⟩
  have c3 := appCheckC (Γ := Γ) (A := .app motive Z) (A' := .app mo Z)
    (B := .pi (.pi N (.app motive (.app S (.bvar 0)))) (.app motive xx)) c2 h1u
    (fun _ => toMotive (x := Z) rfl) rfl (by decide) ⟨rfl,rfl⟩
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
  · exact piCheck (Γ := Γ) (A := Un) (B := .app mo Z) (checkUn s.units)
      (appCheck (Γ := Γ) (A := N) (B := .sort u) moc (checkZ s.nat) rfl (by decide) ⟨rfl,rfl⟩)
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
            (by simp [agrees,Example.bind,mo,xx,h1,h2,h1T',h2T',mTy,motive,branch,cs,N,S,Z,Un,UU,apps,List.foldl]) (by decide))
          (by decide) ⟨rfl,rfl⟩
          (by simp [agrees,Example.bind,mo,xx,h1,h2,h1T',h2T',mTy,motive,branch,cs,N,S,Z,Un,UU,apps,List.foldl]) (by decide))
        (by decide) ⟨rfl,rfl⟩
        (by simp [agrees,Example.bind,mo,xx,h1,h2,h1T',h2T',mTy,motive,branch,cs,N,S,Z,Un,UU,apps,List.foldl]) (by decide))
      (by decide) ⟨rfl,rfl⟩
      (by simp [agrees,Example.bind,mo,xx,h1,h2,h1T',h2T',mTy,motive,branch,cs,N,S,Z,Un,UU,apps,List.foldl]) (by decide)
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


def matchName (pred : Bool) : ConLeche.Name :=
  (((((ConLeche.Name.str .anonymous "_private").str "Init").str "Prelude").num 0).str "Nat").str
    (if pred then "pred_le" else "zero_le") |>.str "match_1_1"
/-- The declarations share a type and body, but their names are distinct. -/
def matchPoint (i : Nat) (pred : Bool) : Point :=
  ⟨i,matchName pred,0,matchType,.definition matchValue⟩

theorem matchClosedType : Closed 0 matchType := ⟨rfl,rfl,by decide⟩
theorem matchClosedValue : Closed 0 matchValue := ⟨rfl,rfl,by decide⟩

theorem matchStep {reserved : Point → Prop} {before : Context} {i : Nat} {pred : Bool} (s : Slots before)
    (fresh : Fresh before i) (authentic : reserved (matchPoint i pred)) :
    PointStep reserved before (matchPoint i pred) (publishPoint before (matchPoint i pred)) := by
  obtain ⟨k,hk⟩ := matchFormed s
  obtain ⟨inferred,check,conv⟩ := matchChecked s
  refine .admit fresh authentic matchClosedType k hk ?_ ?_
  · intro v h
    obtain rfl := Option.some.inj h
    exact ⟨matchClosedValue,inferred,check,conv⟩
  · intro proof bad; cases bad

end VLean.TermAdmission.NatPropMatch

namespace VLean.TermAdmission.NatPropMatch

-- Compare the two declarations, including their values, with the input stream.
set_option maxRecDepth 100000 in
private def sourceNames : CoreSoundness.Names := ⟨fun i =>
      if i = 0 then ConLeche.natName
      else if i = 1 then ConLeche.natZeroName
      else if i = 2 then ConLeche.natSuccName
      else if i = 11 then ConLeche.natName.str "casesOn"
      else if i = 22 then .str .anonymous "Unit"
      else if i = 23 then (ConLeche.Name.str .anonymous "Unit").str "unit"
      else .anonymous, .num .anonymous⟩

set_option maxRecDepth 100000 in
example :
    ArithmeticCertificateData.declarations.find? (fun d => d.names.contains (matchName false)) =
      some (inputPoint sourceNames (matchPoint 940 false)) := by decide

set_option maxRecDepth 100000 in
example :
    ArithmeticCertificateData.declarations.find? (fun d => d.names.contains (matchName true)) =
      some (inputPoint sourceNames (matchPoint 941 true)) := by decide

end VLean.TermAdmission.NatPropMatch
