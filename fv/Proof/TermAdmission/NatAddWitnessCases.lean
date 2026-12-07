import Proof.TermAdmission.NaturalLiteralExample
import Proof.TermAdmission.EqualityElimination
import Proof.Families.ExampleLevels

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace VLean.TermAdmission.NatAddWitnessCases
open Core Core.Admission Core.Families CoreSoundness
open Core.Recursive (baseFull)
open Core.Families.Example (plug plugCorrect appCheck piCheck bind agrees bindCorrect)
open Core.Families.Example.Natural (N Z S L recType)
open EqualityElimination (lamCheck)

/-- The four exact Nat lookups at slots 0–3. -/
structure NatSlots (Γ : Context) : Prop where
  former : Γ.1.constType 0 0 (.sort L) 0
  zero : Γ.1.constType 1 0 N 0
  succ : Γ.1.constType 2 0 (.pi N N) 0
  recursor : Γ.1.constType 3 1 recType 0

theorem NatSlots.published {Γ : Context} (h : NatSlots Γ) (roles : Roles) (b : Block) :
    NatSlots (published roles Γ b) :=
  ⟨.inl h.former,.inl h.zero,.inl h.succ,.inl h.recursor⟩

theorem NatSlots.point {Γ : Context} (h : NatSlots Γ) (d : Point) : NatSlots (publishPoint Γ d) :=
  ⟨.inl h.former,.inl h.zero,.inl h.succ,.inl h.recursor⟩

theorem natSlotsBefore : NatSlots NaturalLiteral.before :=
  ⟨NaturalLiteral.typedFormer,NaturalLiteral.typedZero,NaturalLiteral.typedSucc,NaturalLiteral.typedRec⟩

theorem fixedConst {Γ : Context} {i : Nat} {t : Expr} (hit : Γ.1.constType i 0 t 0)
    (fv : t.fvb = 0) (lv : exprLpb t = 0) (lc : t.lbr = 0) :
    Core.Check Γ.1 Γ.2 (.const i []) t :=
  baseFull (.check_const i 0 0 [] _ _ rfl hit (.linsts_skip _ _ fv lv) ⟨rfl,lc⟩)

section Cases
variable {Γ : Context}

def u : Level := .param 0
def mTy : Expr := .pi N (.sort u)
def sBody : Expr := .app (.bvar 3) (.app S (.bvar 0))
/-- `Nat.casesOn`'s type. -/
def casesType : Expr :=
  .pi mTy (.pi N (.pi (.app (.bvar 1) Z) (.pi (.pi N sBody) (.app (.bvar 3) (.bvar 2)))))

def m0 : Expr := .fvar 0 mTy
def t1 : Expr := .fvar 1 N
def sTy' : Expr := .pi N (.app m0 (.app S (.bvar 0)))

theorem checkN (slots : NatSlots Γ) : Core.Check Γ.1 Γ.2 N (.sort L) := fixedConst slots.former rfl rfl rfl
theorem checkZ (slots : NatSlots Γ) : Core.Check Γ.1 Γ.2 Z N := fixedConst slots.zero rfl rfl rfl
theorem checkS (slots : NatSlots Γ) : Core.Check Γ.1 Γ.2 S (.pi N N) := fixedConst slots.succ rfl rfl rfl

theorem checkM : Core.Check Γ.1 Γ.2 m0 mTy := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)

theorem appM {x : Expr} (h : Core.Check Γ.1 Γ.2 x N) (cl : x.lbr = 0) :
    Core.Check Γ.1 Γ.2 (.app m0 x) (.sort u) :=
  appCheck (Γ := Γ) (A := N) (B := .sort u) checkM h cl (by decide) ⟨by simp [Expr.lbr,m0,mTy,N,cl],rfl⟩

theorem checkSTy (slots : NatSlots Γ) : Core.Check Γ.1 Γ.2 sTy' (.sort u) := by
  have n1 : Core.Check Γ.1 Γ.2 (.fvar 1 N) N := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
  exact piCheck (Γ := Γ) (A := N) (B := .app m0 (.app S (.bvar 0))) (checkN slots)
    (appM (appCheck (Γ := Γ) (A := N) (B := N) (checkS slots) n1 rfl (by decide) ⟨rfl,rfl⟩) rfl)
    (by familyImaxFact) rfl

theorem casesFormed (slots : NatSlots Γ) : ∃ k, HasSort Γ casesType k := by
  have mSort := piCheck (Γ := Γ) (A := N) (B := .sort u) (checkN slots)
    (baseFull (.check_sort _ ⟨rfl,rfl⟩)) (by familyImaxFact) rfl
  have mt : Core.Check Γ.1 Γ.2 (.app m0 t1) (.sort u) := appM (baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)) rfl
  have mz : Core.Check Γ.1 Γ.2 (.app m0 Z) (.sort u) := appM (checkZ slots) rfl
  have sSort := checkSTy slots
  have c4 := piCheck (Γ := Γ) (A := sTy') (B := .app m0 t1) sSort mt (by familyImaxFact) rfl
  have c3 := piCheck (Γ := Γ) (A := .app m0 Z) (B := .pi sTy' (.app m0 t1)) mz c4 (by familyImaxFact) rfl
  have c2 := piCheck (Γ := Γ) (A := N) (B := .pi (.app m0 Z) (.pi sTy' (.app m0 (.bvar 2)))) (checkN slots) c3
    (by familyImaxFact) rfl
  exact ⟨_,_,piCheck (Γ := Γ) (A := mTy) (B := .pi N (.pi (.app (.bvar 1) Z) (.pi (.pi N sBody) (.app (.bvar 3) (.bvar 2)))))
    mSort c2 (by familyImaxFact) rfl,.inl rfl⟩


/-- `Nat.casesOn`'s value: `Nat.rec` with a branch that ignores the induction hypothesis. -/
def casesValue : Expr :=
  .lam mTy (.lam N (.lam (.app (.bvar 1) Z) (.lam (.pi N sBody)
    (.app (.app (.app (.app (.const 3 [u]) (.bvar 3)) (.bvar 1))
      (.lam N (.lam (.app (.bvar 4) (.bvar 0)) (.app (.bvar 2) (.bvar 1))))) (.bvar 2)))))

def z2 : Expr := .fvar 2 (.app m0 Z)
def s3 : Expr := .fvar 3 sTy'
def n4 : Expr := .fvar 4 N
def minorTy' : Expr := .pi N (.pi (.app m0 (.bvar 0)) (.app m0 (.app S (.bvar 1))))

theorem checkMinor (slots : NatSlots Γ) :
    Core.Check Γ.1 Γ.2 (.lam N (.lam (.app m0 (.bvar 0)) (.app s3 (.bvar 1)))) minorTy' := by
  have n4c : Core.Check Γ.1 Γ.2 n4 N := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
  have sc : Core.Check Γ.1 Γ.2 s3 sTy' := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
  have app : Core.Check Γ.1 Γ.2 (.app s3 n4) (.app m0 (.app S n4)) :=
    appCheck (Γ := Γ) (A := N) (B := .app m0 (.app S (.bvar 0))) sc n4c rfl (by decide) ⟨rfl,rfl⟩
  have inner := lamCheck (Γ := Γ) (D := .app m0 n4) (b := .app s3 n4) (T := .app m0 (.app S n4)) (d := 5) (l := u)
    (appM n4c rfl) app (by decide) ⟨rfl,rfl⟩ (by simp [agrees,Example.bind,m0,s3,n4,S,mTy,sTy',N]) (by decide)
  exact lamCheck (Γ := Γ) (D := N) (b := .lam (.app m0 (.bvar 0)) (.app s3 (.bvar 1))) (d := 4) (l := L)
    (checkN slots) inner (by decide) ⟨rfl,rfl⟩ (by simp [agrees,Example.bind,m0,s3,n4,S,mTy,sTy',N]) (by decide)


theorem checkBody (slots : NatSlots Γ) :
    Core.Check Γ.1 Γ.2 (.app (.app (.app (.app (.const 3 [u]) m0) z2)
      (.lam N (.lam (.app m0 (.bvar 0)) (.app s3 (.bvar 1))))) t1) (.app m0 t1) := by
  have start : Core.Check Γ.1 Γ.2 (.const 3 [u]) (NaturalLiteral.instRecTypeAt u) :=
    baseFull (.check_const 3 1 0 _ _ _ rfl slots.recursor (NaturalLiteral.recLevelsAt u) ⟨rfl,rfl⟩)
  have f1 := appCheck (Γ := Γ) (A := mTy)
    (B := .pi Example.Natural.zType (.pi Example.Natural.sType (.pi N (.app (.bvar 3) (.bvar 0)))))
    start checkM rfl (by decide) ⟨rfl,rfl⟩
  have zc : Core.Check Γ.1 Γ.2 z2 (.app m0 Z) := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
  have f2 := appCheck (Γ := Γ) (A := .app m0 Z) (B := .pi minorTy' (.pi N (.app m0 (.bvar 0)))) f1 zc rfl
    (by decide) ⟨rfl,rfl⟩
  have f3 := appCheck (Γ := Γ) (A := minorTy') (B := .pi N (.app m0 (.bvar 0))) f2 (checkMinor slots) rfl
    (by decide) ⟨rfl,rfl⟩
  exact appCheck (Γ := Γ) (A := N) (B := .app m0 (.bvar 0)) f3 (baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)) rfl
    (by decide) ⟨rfl,rfl⟩


theorem casesChecked (slots : NatSlots Γ) :
    ∃ inferred, Core.Check Γ.1 Γ.2 casesValue inferred ∧ inferred = casesType := by
  have mSort := piCheck (Γ := Γ) (A := N) (B := .sort u) (checkN slots)
    (baseFull (.check_sort _ ⟨rfl,rfl⟩)) (by familyImaxFact) rfl
  have mz : Core.Check Γ.1 Γ.2 (.app m0 Z) (.sort u) := appM (checkZ slots) rfl
  have top : Core.Check Γ.1 Γ.2 casesValue _ :=
    lamCheck (Γ := Γ) (D := mTy) (b := _) (T := _) (d := 0) (l := _) mSort
      (lamCheck (Γ := Γ) (D := N) (b := _) (T := _) (d := 1) (l := L) (checkN slots)
        (lamCheck (Γ := Γ) (D := .app m0 Z) (b := _) (T := _) (d := 2) (l := u) mz
          (lamCheck (Γ := Γ) (D := sTy') (b := _) (T := _) (d := 3) (l := u) (checkSTy slots)
            (checkBody slots) (by decide) ⟨rfl,rfl⟩ (by simp [agrees,Example.bind,m0,s3,n4,S,mTy,sTy',N,t1,z2,Z]) (by decide))
          (by decide) ⟨rfl,rfl⟩ (by simp [agrees,Example.bind,m0,s3,n4,S,mTy,sTy',N,t1,z2,Z]) (by decide))
        (by decide) ⟨rfl,rfl⟩ (by simp [agrees,Example.bind,m0,s3,n4,S,mTy,sTy',N,t1,z2,Z]) (by decide))
      (by decide) ⟨rfl,rfl⟩ (by simp [agrees,Example.bind,m0,s3,n4,S,mTy,sTy',N,t1,z2,Z]) (by decide)
  exact ⟨_,top,rfl⟩


end Cases

/-! The point at index 11 -/

def casesName : ConLeche.Name := ConLeche.natName.str "casesOn"
/-- `Nat.casesOn` at index 11, as a transparent definition. -/
def casesPoint : Point := ⟨11,casesName,1,casesType,.definition casesValue⟩

theorem casesClosedType : Closed 1 casesType := ⟨rfl,rfl,by decide⟩
theorem casesClosedValue : Closed 1 casesValue := ⟨rfl,rfl,by decide⟩

/-- The point step at any prefix carrying the Nat slots, whatever the reserved predicate says of it. -/
theorem casesStep {reserved : Point → Prop} {before : Context} (slots : NatSlots before)
    (fresh : Fresh before 11) (authentic : reserved casesPoint) :
    PointStep reserved before casesPoint (publishPoint before casesPoint) := by
  obtain ⟨k,hk⟩ := casesFormed slots
  obtain ⟨inferred,check,eq⟩ := casesChecked slots
  refine .admit fresh authentic casesClosedType k hk ?_ ?_
  · intro v h
    obtain rfl := Option.some.inj h
    exact ⟨casesClosedValue,inferred,check,.inl eq⟩
  · intro proof bad; cases bad

theorem casesUnprotected : casesName ∉ Reserved.protectedNames := by decide

/-- The step under the history's own reserved predicate. -/
theorem casesStepFor {before : Context} (prior : List Declaration) (slots : NatSlots before)
    (fresh : Fresh before 11) :
    PointStep (fun p => p.name ∈ Reserved.protectedNames → Reserved.pointMatches (canonical prior) p = true)
      before casesPoint (publishPoint before casesPoint) :=
  casesStep slots fresh (fun h => absurd h casesUnprotected)

theorem casesNew {prior : List Declaration}
    (absent : ∀ prev ∈ prior, ∀ old ∈ prev.constants, old.2 ≠ casesName) :
    NewNames prior (.point casesPoint) := by
  intro c hc prev hp old ho
  obtain rfl : c = (11,casesName) := List.mem_singleton.mp hc
  exact (absent prev hp old ho).symm

/-- After the step, index 11 has `Nat.casesOn`'s type at one universe. -/
theorem casesAfter (before : Context) : (publishPoint before casesPoint).1.constType 11 1 casesType 0 :=
  .inr ⟨rfl,rfl,rfl⟩

/-- The slot is free in any context where no entry has index 11, such as the prefix after Nat. -/
theorem casesFresh_of_published {Γ : Context} (roles : Roles) (b : Block) (fresh : Fresh Γ 11)
    (entries : ∀ e ∈ b.entries, e.constant.index ≠ 11) : Fresh (published roles Γ b) 11 := by
  rintro n t q (old | ⟨e,he,eq,_,_⟩)
  · exact fresh n t q old
  · exact entries e he eq

theorem freshPoint {Γ : Context} {i : Nat} (fresh : Fresh Γ i) (d : Point) (ne : d.index ≠ i) :
    Fresh (publishPoint Γ d) i := by
  rintro n t q (old | ⟨eq,_,_⟩)
  · exact fresh n t q old
  · exact ne eq.symm


/-! ## Nat.add.match_1 at index 12 -/

namespace MatchOne
variable {Γ : Context}

def moTy : Expr := .pi N (.pi N (.sort u))
def h1T : Expr := .pi N (.app (.app (.bvar 3) (.bvar 0)) Z)
def h2T : Expr := .pi N (.pi N (.app (.app (.bvar 5) (.bvar 1)) (.app S (.bvar 0))))
/-- `Nat.add.match_1`'s type. -/
def matchType : Expr :=
  .pi moTy (.pi N (.pi N (.pi h1T (.pi h2T (.app (.app (.bvar 4) (.bvar 3)) (.bvar 2))))))
/-- `Nat.add.match_1`'s value: `Nat.casesOn` on the second argument. -/
def matchValue : Expr :=
  .lam moTy (.lam N (.lam N (.lam h1T (.lam h2T
    (.app (.app (.app (.app (.const 11 [u]) (.lam N (.app (.app (.bvar 5) (.bvar 4)) (.bvar 0)))) (.bvar 2))
      (.app (.bvar 1) (.bvar 3))) (.lam N (.app (.app (.bvar 1) (.bvar 4)) (.bvar 0))))))))

def mo : Expr := .fvar 0 moTy
def nn : Expr := .fvar 1 N
def mm : Expr := .fvar 2 N
def h1T' : Expr := .pi N (.app (.app mo (.bvar 0)) Z)
def h2T' : Expr := .pi N (.pi N (.app (.app mo (.bvar 1)) (.app S (.bvar 0))))
def h1 : Expr := .fvar 3 h1T'
def h2 : Expr := .fvar 4 h2T'
def motive' : Expr := .lam N (.app (.app mo nn) (.bvar 0))
def succBranch : Expr := .lam N (.app (.app h2 nn) (.bvar 0))

theorem piDefEq {A S T : Expr} {d : Nat} {mode : Bool} (f1 : (Expr.pi A S).fvb ≤ d) (f2 : (Expr.pi A T).fvb ≤ d)
    (b1 : S.lbr ≤ 1) (b2 : T.lbr ≤ 1) (cl1 : (Expr.pi A S).lbr = 0) (cl2 : (Expr.pi A T).lbr = 0)
    (body : Core.DefEq Γ.1 Γ.2 (plug [.fvar d A] 0 S) (plug [.fvar d A] 0 T) true) :
    Core.DefEq Γ.1 Γ.2 (.pi A S) (.pi A T) mode :=
  baseFull (.defeq_pi _ _ _ _ _ _ d true mode (fun h => (h rfl).elim) f1 f2
    (plugCorrect [.fvar d A] rfl S 0 b1) (plugCorrect [.fvar d A] rfl T 0 b2) (fun _ => body)
    ⟨cl1,cl2,Or.inr rfl⟩)

theorem appCheckC {f x A A' B : Expr} (fn : Core.Check Γ.1 Γ.2 f (.pi A B)) (arg : Core.Check Γ.1 Γ.2 x A')
    (conv : A' ≠ A → Core.DefEq Γ.1 Γ.2 A' A true) (bx : x.lbr = 0) (bb : B.lbr ≤ 1)
    (cl : closedPair (.app f x) (plug [x] 0 B)) : Core.Check Γ.1 Γ.2 (.app f x) (plug [x] 0 B) :=
  baseFull (.check_app _ _ _ _ _ _ _ fn (.inl rfl) arg conv (plugCorrect _ (by simp [arrayLbr,bx]) _ _ bb) cl)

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


theorem succConv :
    Core.DefEq Γ.1 Γ.2 (.pi N (.app (.app mo nn) (.app S (.bvar 0)))) (.pi N (.app motive' (.app S (.bvar 0)))) true :=
  piDefEq (d := 6) (by decide) (by decide) (by decide) (by decide) rfl rfl (toMotive (x := .app S (.fvar 6 N)) rfl)

theorem casesLevels : LInstS casesType [u] casesType := by
  repeat' first
  | exact .linsts_skip _ _ rfl rfl
  | exact .lget_last [] _ _ rfl
  | apply LInstS.linsts_pi <;> try rfl
  | apply LInstS.linsts_app <;> try rfl
  | apply LInstS.linsts_sort <;> try rfl
  | apply LInstLS.linstls_param

theorem checkMotive' (slots : NatSlots Γ) : Core.Check Γ.1 Γ.2 motive' mTy := by
  have moc : Core.Check Γ.1 Γ.2 mo moTy := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
  have nc : Core.Check Γ.1 Γ.2 nn N := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
  have a1 := appCheck (Γ := Γ) (A := N) (B := .pi N (.sort u)) moc nc rfl (by decide) ⟨rfl,rfl⟩
  have a2 := appCheck (Γ := Γ) (A := N) (B := .sort u) a1 (baseFull (.check_fvar _ _ ⟨rfl,rfl⟩) : Core.Check Γ.1 Γ.2 (.fvar 5 N) N)
    rfl (by decide) ⟨rfl,rfl⟩
  exact lamCheck (Γ := Γ) (D := N) (b := .app (.app mo nn) (.bvar 0)) (T := .sort u) (d := 5) (l := L)
    (checkN slots) a2 (by decide) ⟨rfl,rfl⟩ trivial (by decide)

theorem checkSucc (slots : NatSlots Γ) : Core.Check Γ.1 Γ.2 succBranch (.pi N (.app (.app mo nn) (.app S (.bvar 0)))) := by
  have hc : Core.Check Γ.1 Γ.2 h2 h2T' := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
  have nc : Core.Check Γ.1 Γ.2 nn N := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
  have a1 := appCheck (Γ := Γ) (A := N) (B := .pi N (.app (.app mo (.bvar 1)) (.app S (.bvar 0)))) hc nc rfl
    (by decide) ⟨rfl,rfl⟩
  have a2 := appCheck (Γ := Γ) (A := N) (B := .app (.app mo nn) (.app S (.bvar 0))) a1
    (baseFull (.check_fvar _ _ ⟨rfl,rfl⟩) : Core.Check Γ.1 Γ.2 (.fvar 6 N) N) rfl (by decide) ⟨rfl,rfl⟩
  exact lamCheck (Γ := Γ) (D := N) (b := .app (.app h2 nn) (.bvar 0)) (T := .app (.app mo nn) (.app S (.fvar 6 N)))
    (d := 6) (l := L) (checkN slots) a2 (by decide) ⟨rfl,rfl⟩
    (by simp [agrees,mo,nn,S,N,moTy]) (by decide)


theorem matchBody (slots : NatSlots Γ) (hc : Γ.1.constType 11 1 casesType 0) :
    Core.Check Γ.1 Γ.2 (.app (.app (.app (.app (.const 11 [u]) motive') mm) (.app h1 nn)) succBranch)
      (.app motive' mm) := by
  have c0 : Core.Check Γ.1 Γ.2 (.const 11 [u]) casesType :=
    baseFull (.check_const _ _ 0 _ _ _ rfl hc casesLevels ⟨rfl,rfl⟩)
  have c1 := appCheck (Γ := Γ) (A := mTy)
    (B := .pi N (.pi (.app (.bvar 1) Z) (.pi (.pi N sBody) (.app (.bvar 3) (.bvar 2))))) c0 (checkMotive' slots)
    rfl (by decide) ⟨rfl,rfl⟩
  have mc : Core.Check Γ.1 Γ.2 mm N := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
  have c2 := appCheck (Γ := Γ) (A := N)
    (B := .pi (.app motive' Z) (.pi (.pi N (.app motive' (.app S (.bvar 0)))) (.app motive' (.bvar 2)))) c1 mc rfl
    (by decide) ⟨rfl,rfl⟩
  have h1c : Core.Check Γ.1 Γ.2 h1 h1T' := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
  have nc : Core.Check Γ.1 Γ.2 nn N := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
  have h1n := appCheck (Γ := Γ) (A := N) (B := .app (.app mo (.bvar 0)) Z) h1c nc rfl (by decide) ⟨rfl,rfl⟩
  have c3 := appCheckC (Γ := Γ) (A := .app motive' Z) (A' := .app (.app mo nn) Z)
    (B := .pi (.pi N (.app motive' (.app S (.bvar 0)))) (.app motive' mm)) c2 h1n (fun _ => toMotive rfl) rfl
    (by decide) ⟨rfl,rfl⟩
  exact appCheckC (Γ := Γ) (A := .pi N (.app motive' (.app S (.bvar 0))))
    (A' := .pi N (.app (.app mo nn) (.app S (.bvar 0)))) (B := .app motive' mm) c3 (checkSucc slots)
    (fun _ => succConv) rfl (by decide) ⟨rfl,rfl⟩


theorem fromMotive {x : Expr} (lc : x.lbr = 0) :
    Core.DefEq Γ.1 Γ.2 (.app motive' x) (.app (.app mo nn) x) true :=
  baseFull (.defeq_red _ _ _ true true false (betaStep lc) (fun h => nomatch h) (fun _ => rfl)
    (fun _ => .shape_other _ _ [nn,x] (.spine_app _ _ _ [nn] (.spine_app _ _ _ [] (.spine_head _ (fun _ _ h => nomatch h)))) trivial)
    ⟨by simp [Expr.lbr,motive',mo,nn,N,lc],by simp [Expr.lbr,mo,nn,lc],.inr rfl⟩)

theorem matchChecked (slots : NatSlots Γ) (hc : Γ.1.constType 11 1 casesType 0) :
    ∃ inferred, Core.Check Γ.1 Γ.2 matchValue inferred ∧ Converts Γ inferred matchType := by
  have moSort := piCheck (Γ := Γ) (A := N) (B := .pi N (.sort u)) (checkN slots)
    (piCheck (Γ := Γ) (A := N) (B := .sort u) (checkN slots) (baseFull (.check_sort _ ⟨rfl,rfl⟩))
      (by familyImaxFact) rfl) (by familyImaxFact) rfl
  have moc : Core.Check Γ.1 Γ.2 mo moTy := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
  have f1 : Core.Check Γ.1 Γ.2 (.fvar 1 N) N := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
  have f2 : Core.Check Γ.1 Γ.2 (.fvar 2 N) N := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
  have mo1 := appCheck (Γ := Γ) (A := N) (B := .pi N (.sort u)) moc f1 rfl (by decide) ⟨rfl,rfl⟩
  have mo11 := appCheck (Γ := Γ) (A := N) (B := .sort u) mo1 f1 rfl (by decide) ⟨rfl,rfl⟩
  have mo12 := appCheck (Γ := Γ) (A := N) (B := .sort u) mo1 f2 rfl (by decide) ⟨rfl,rfl⟩
  have h1Sort : Core.Check Γ.1 Γ.2 h1T' (.sort u) :=
    piCheck (Γ := Γ) (A := N) (B := .app (.app mo (.bvar 0)) Z) (checkN slots)
      (appCheck (Γ := Γ) (A := N) (B := .sort u) mo1 (checkZ slots) rfl (by decide) ⟨rfl,rfl⟩)
      (by familyImaxFact) rfl
  have h2Sort : Core.Check Γ.1 Γ.2 h2T' (.sort u) :=
    piCheck (Γ := Γ) (A := N) (B := .pi N (.app (.app mo (.bvar 1)) (.app S (.bvar 0)))) (checkN slots)
      (piCheck (Γ := Γ) (A := N) (B := .app (.app mo nn) (.app S (.bvar 0))) (checkN slots)
        (appCheck (Γ := Γ) (A := N) (B := .sort u) mo1 (appCheck (Γ := Γ) (A := N) (B := N) (checkS slots) f2 rfl
          (by decide) ⟨rfl,rfl⟩) rfl (by decide) ⟨rfl,rfl⟩) (by familyImaxFact) rfl)
      (by familyImaxFact) rfl
  have top : Core.Check Γ.1 Γ.2 matchValue _ :=
    lamCheck (Γ := Γ) (D := moTy) (b := _) (T := _) (d := 0) (l := _) moSort
      (lamCheck (Γ := Γ) (D := N) (b := _) (T := _) (d := 1) (l := L) (checkN slots)
        (lamCheck (Γ := Γ) (D := N) (b := _) (T := _) (d := 2) (l := L) (checkN slots)
          (lamCheck (Γ := Γ) (D := h1T') (b := _) (T := _) (d := 3) (l := u) h1Sort
            (lamCheck (Γ := Γ) (D := h2T') (b := _) (T := _) (d := 4) (l := u) h2Sort
              (matchBody slots hc) (by decide) ⟨rfl,rfl⟩
              (by simp [agrees,Example.bind,mo,nn,mm,h1,h2,h1T',h2T',moTy,motive',N,S,Z]) (by decide))
            (by decide) ⟨rfl,rfl⟩
            (by simp [agrees,Example.bind,mo,nn,mm,h1,h2,h1T',h2T',moTy,motive',N,S,Z]) (by decide))
          (by decide) ⟨rfl,rfl⟩
          (by simp [agrees,Example.bind,mo,nn,mm,h1,h2,h1T',h2T',moTy,motive',N,S,Z]) (by decide))
        (by decide) ⟨rfl,rfl⟩
        (by simp [agrees,Example.bind,mo,nn,mm,h1,h2,h1T',h2T',moTy,motive',N,S,Z]) (by decide))
      (by decide) ⟨rfl,rfl⟩
      (by simp [agrees,Example.bind,mo,nn,mm,h1,h2,h1T',h2T',moTy,motive',N,S,Z]) (by decide)
  exact ⟨_,top,.inr (piDefEq (d := 0) (mode := false) (by decide) (by decide) (by decide) (by decide) rfl rfl
    (piDefEq (d := 1) (by decide) (by decide) (by decide) (by decide) rfl rfl
      (piDefEq (d := 2) (by decide) (by decide) (by decide) (by decide) rfl rfl
        (piDefEq (d := 3) (by decide) (by decide) (by decide) (by decide) rfl rfl
          (piDefEq (d := 4) (by decide) (by decide) (by decide) (by decide) rfl rfl
            (fromMotive rfl))))))⟩


theorem matchFormed (slots : NatSlots Γ) : ∃ k, HasSort Γ matchType k := by
  have moSort := piCheck (Γ := Γ) (A := N) (B := .pi N (.sort u)) (checkN slots)
    (piCheck (Γ := Γ) (A := N) (B := .sort u) (checkN slots) (baseFull (.check_sort _ ⟨rfl,rfl⟩))
      (by familyImaxFact) rfl) (by familyImaxFact) rfl
  have moc : Core.Check Γ.1 Γ.2 mo moTy := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
  have nc : Core.Check Γ.1 Γ.2 nn N := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
  have mc : Core.Check Γ.1 Γ.2 mm N := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
  have f1 : Core.Check Γ.1 Γ.2 (.fvar 1 N) N := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
  have f2 : Core.Check Γ.1 Γ.2 (.fvar 2 N) N := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
  have mo1 := appCheck (Γ := Γ) (A := N) (B := .pi N (.sort u)) moc f1 rfl (by decide) ⟨rfl,rfl⟩
  have h1Sort : Core.Check Γ.1 Γ.2 h1T' (.sort u) :=
    piCheck (Γ := Γ) (A := N) (B := .app (.app mo (.bvar 0)) Z) (checkN slots)
      (appCheck (Γ := Γ) (A := N) (B := .sort u) mo1 (checkZ slots) rfl (by decide) ⟨rfl,rfl⟩)
      (by familyImaxFact) rfl
  have h2Sort : Core.Check Γ.1 Γ.2 h2T' (.sort u) :=
    piCheck (Γ := Γ) (A := N) (B := .pi N (.app (.app mo (.bvar 1)) (.app S (.bvar 0)))) (checkN slots)
      (piCheck (Γ := Γ) (A := N) (B := .app (.app mo nn) (.app S (.bvar 0))) (checkN slots)
        (appCheck (Γ := Γ) (A := N) (B := .sort u) mo1 (appCheck (Γ := Γ) (A := N) (B := N) (checkS slots) f2 rfl
          (by decide) ⟨rfl,rfl⟩) rfl (by decide) ⟨rfl,rfl⟩) (by familyImaxFact) rfl)
      (by familyImaxFact) rfl
  have mo2 := appCheck (Γ := Γ) (A := N) (B := .pi N (.sort u)) moc nc rfl (by decide) ⟨rfl,rfl⟩
  have t5 : Core.Check Γ.1 Γ.2 (.app (.app mo nn) mm) (.sort u) :=
    appCheck (Γ := Γ) (A := N) (B := .sort u) mo2 mc rfl (by decide) ⟨rfl,rfl⟩
  have c5 := piCheck (Γ := Γ) (A := h2T') (B := .app (.app mo nn) mm) h2Sort t5 (by familyImaxFact) rfl
  have c4 := piCheck (Γ := Γ) (A := h1T') (B := .pi h2T' (.app (.app mo nn) mm)) h1Sort c5 (by familyImaxFact) rfl
  have c3 := piCheck (Γ := Γ) (A := N) (B := .pi h1T' (.pi h2T' (.app (.app mo nn) (.bvar 2)))) (checkN slots) c4
    (by familyImaxFact) rfl
  have c2 := piCheck (Γ := Γ) (A := N)
    (B := .pi N (.pi h1T' (.pi h2T' (.app (.app mo (.bvar 3)) (.bvar 2))))) (checkN slots) c3 (by familyImaxFact) rfl
  exact ⟨_,_,piCheck (Γ := Γ) (A := moTy)
    (B := .pi N (.pi N (.pi h1T (.pi h2T (.app (.app (.bvar 4) (.bvar 3)) (.bvar 2)))))) moSort c2
    (by familyImaxFact) rfl,.inl rfl⟩

end MatchOne


/-- The name `Nat.add.match_1`. -/
def matchName : ConLeche.Name := (ConLeche.natName.str "add").str "match_1"
/-- `Nat.add.match_1` at index 12, as a transparent definition. -/
def matchPoint : Point := ⟨12,matchName,1,MatchOne.matchType,.definition MatchOne.matchValue⟩

theorem matchClosedType : Closed 1 MatchOne.matchType := ⟨rfl,rfl,by decide⟩
theorem matchClosedValue : Closed 1 MatchOne.matchValue := ⟨rfl,rfl,by decide⟩

/-- The point step for `Nat.add.match_1`, given `Nat.casesOn`'s exact type at index 11. -/
theorem matchStep {reserved : Point → Prop} {before : Context} (slots : NatSlots before)
    (cases : before.1.constType 11 1 casesType 0) (fresh : Fresh before 12) (authentic : reserved matchPoint) :
    PointStep reserved before matchPoint (publishPoint before matchPoint) := by
  obtain ⟨k,hk⟩ := MatchOne.matchFormed slots
  obtain ⟨inferred,check,conv⟩ := MatchOne.matchChecked slots cases
  refine .admit fresh authentic matchClosedType k hk ?_ ?_
  · intro v h
    obtain rfl := Option.some.inj h
    exact ⟨matchClosedValue,inferred,check,conv⟩
  · intro proof bad; cases bad

theorem matchUnprotected : matchName ∉ Reserved.protectedNames := by decide

/-- The step under the history's own reserved predicate. -/
theorem matchStepFor {before : Context} (prior : List Declaration) (slots : NatSlots before)
    (cases : before.1.constType 11 1 casesType 0) (fresh : Fresh before 12) :
    PointStep (fun p => p.name ∈ Reserved.protectedNames → Reserved.pointMatches (canonical prior) p = true)
      before matchPoint (publishPoint before matchPoint) :=
  matchStep slots cases fresh (fun h => absurd h matchUnprotected)

theorem matchNew {prior : List Declaration}
    (absent : ∀ prev ∈ prior, ∀ old ∈ prev.constants, old.2 ≠ matchName) :
    NewNames prior (.point matchPoint) := by
  intro c hc prev hp old ho
  obtain rfl : c = (12,matchName) := List.mem_singleton.mp hc
  exact (absent prev hp old ho).symm

/-- After the step, index 12 has `Nat.add.match_1`'s type at one universe. -/
theorem matchAfter (before : Context) :
    (publishPoint before matchPoint).1.constType 12 1 MatchOne.matchType 0 :=
  .inr ⟨rfl,rfl,rfl⟩

/-- Casing's type stays available after publishing `Nat.add.match_1` (slot 12). -/
theorem casesKept {before : Context} (h : before.1.constType 11 1 casesType 0) :
    (publishPoint before matchPoint).1.constType 11 1 casesType 0 := .inl h

def constIdx : Expr → List Nat
  | .const c _ => [c]
  | .app a b | .lam a b | .pi a b => constIdx a ++ constIdx b
  | .letE t v b => constIdx t ++ constIdx v ++ constIdx b
  | .proj c _ a => c :: constIdx a
  | .fvar _ t => constIdx t
  | _ => []

theorem level_congr {n n' : Names} (hl : n.levelParam = n'.levelParam) (a : Level) : level n a = level n' a := by
  induction a <;> simp_all [level]

theorem term_congr {n n' : Names} (hl : n.levelParam = n'.levelParam) (e : Expr) (idx : Nat → Nat)
    (hc : ∀ c ∈ constIdx e, n.constant c = n'.constant c) : term n idx e = term n' idx e := by
  induction e generalizing idx with
  | const c us => simp [term,hc c (by simp [constIdx]),level_congr hl]
  | app a b iha ihb =>
    simp only [term]
    rw [iha idx (fun c h => hc c (by simp [constIdx,h])),ihb idx (fun c h => hc c (by simp [constIdx,h]))]
  | lam a b iha ihb =>
    simp only [term]
    rw [iha idx (fun c h => hc c (by simp [constIdx,h])),ihb idx (fun c h => hc c (by simp [constIdx,h]))]
  | pi a b iha ihb =>
    simp only [term]
    rw [iha idx (fun c h => hc c (by simp [constIdx,h])),ihb idx (fun c h => hc c (by simp [constIdx,h]))]
  | letE t v b iht ihv ihb =>
    simp only [term]
    rw [iht idx (fun c h => hc c (by simp [constIdx,h])),ihv idx (fun c h => hc c (by simp [constIdx,h])),
      ihb idx (fun c h => hc c (by simp [constIdx,h]))]
  | proj c i a ih =>
    simp only [term]
    rw [hc c (by simp [constIdx]),ih idx (fun c' h => hc c' (by simp [constIdx,h]))]
  | fvar i t ih =>
    simp only [term]
    rw [ih idx (fun c h => hc c (by simpa [constIdx] using h))]
  | sort a => simp [term,level_congr hl]
  | _ => simp [term]


theorem namedTerm_congr {h h' : Reserved.History} (ps : List ConLeche.Name) (e : Expr)
    (hc : ∀ c ∈ constIdx e, h c = h' c) : Reserved.namedTerm h ps e = Reserved.namedTerm h' ps e :=
  term_congr (n := ⟨fun i => (h i).getD .anonymous,fun i => ps[i]?.getD .anonymous⟩)
    (n' := ⟨fun i => (h' i).getD .anonymous,fun i => ps[i]?.getD .anonymous⟩) rfl e id
    (fun c hcm => by simp [hc c hcm])

theorem pointMatches_congr {h h' : Reserved.History} {d : Point} {v : Expr} (hv : d.value = .definition v)
    (hty : ∀ c ∈ constIdx d.type, h c = h' c) (hval : ∀ c ∈ constIdx v, h c = h' c) :
    Reserved.pointMatches h d = Reserved.pointMatches h' d := by
  have ty : ∀ cv, Reserved.matchesType h ⟨d.index,d.name,d.type⟩ d.universes cv =
      Reserved.matchesType h' ⟨d.index,d.name,d.type⟩ d.universes cv := by
    intro cv; simp [Reserved.matchesType,namedTerm_congr _ _ hty]
  have vv : ∀ ps, Reserved.namedTerm h ps v = Reserved.namedTerm h' ps v := fun ps => namedTerm_congr ps v hval
  simp only [Reserved.pointMatches,Reserved.arithmeticPointMatches,hv,ty]
  split <;> first | rfl | (split <;> simp_all [vv]) | simp_all [vv]


/-- A history naming the used slots: Nat, zero, succ and rec at 0–3 and `Nat.casesOn` at 11. -/
def reference : Reserved.History := fun i =>
  if i = 0 then some ConLeche.natName else if i = 1 then some ConLeche.natZeroName
  else if i = 2 then some ConLeche.natSuccName else if i = 3 then some (ConLeche.natName.str "rec")
  else if i = 11 then some casesName else none

set_option maxRecDepth 100000 in
theorem reference_cases : Reserved.pointMatches reference casesPoint = true := by decide

set_option maxRecDepth 100000 in
theorem reference_match : Reserved.pointMatches reference matchPoint = true := by decide

/-- The reserved record of `Nat.casesOn` identifies it under any history naming slots 0–3. -/
theorem casesPointMatches {h : Reserved.History} (n0 : h 0 = some ConLeche.natName)
    (n1 : h 1 = some ConLeche.natZeroName) (n2 : h 2 = some ConLeche.natSuccName)
    (n3 : h 3 = some (ConLeche.natName.str "rec")) : Reserved.pointMatches h casesPoint = true := by
  rw [pointMatches_congr (h' := reference) (v := casesValue) rfl ?_ ?_]
  · exact reference_cases
  all_goals
    intro c hc
    try simp [constIdx,casesPoint,casesType,casesValue,mTy,sBody,N,Z,S,u] at hc
    have : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl <;> simp [reference,n0,n1,n2,n3]

/-- The reserved record of `Nat.add.match_1` identifies it under any history naming slots 0–3 and 11. -/
theorem matchPointMatches {h : Reserved.History} (n0 : h 0 = some ConLeche.natName)
    (n1 : h 1 = some ConLeche.natZeroName) (n2 : h 2 = some ConLeche.natSuccName)
    (n11 : h 11 = some casesName) : Reserved.pointMatches h matchPoint = true := by
  rw [pointMatches_congr (h' := reference) (v := MatchOne.matchValue) rfl ?_ ?_]
  · exact reference_match
  all_goals
    intro c hc
    try simp [constIdx,matchPoint,MatchOne.matchType,MatchOne.matchValue,MatchOne.moTy,MatchOne.h1T,MatchOne.h2T,N,Z,S,u] at hc
    have : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 11 := by omega
    rcases this with rfl | rfl | rfl | rfl <;> simp [reference,n0,n1,n2,n11]

end VLean.TermAdmission.NatAddWitnessCases
