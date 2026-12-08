/- `Nat.beq (succ n) (succ n)` and `Nat.beq n n` agree for a local `n`: both unfold through the exported
structural definition to `proj 0 (Nat.rec … n) n`. -/
import Proof.TermAdmission.NatAddOneUnfold
import Proof.TermAdmission.NatBeqWitnessHelper
import Proof.TermAdmission.NatBeqWitnessPoint
import Proof.TermAdmission.NatReflectsReduction

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace VLean.TermAdmission.NatBeqSucc
open Core Core.Admission Core.Families CoreSoundness
open Core.Recursive (baseFull)
open Core.Families.Example
open Core.Families.Example.Natural (N Z S L U)
open Core.Families.Example (appInfer)
open NatAddOne (inst bc spArgs nth Plain delta redUnfold redTrans stuckLocal nv)
open NatAddGo (RecFacts ZeroFacts)
open Core.Arithmetic Core.Primitive
open NaturalLiteral (zeroLiteral)
open VLean.TermAdmission.NatReflectsReduction (dispatchReduced)

/-- The local the equation is proved for. -/
def n : Expr := nv 2
def sn : Expr := .app S n

def mot : Expr := NatBleHelper.motive
def f25 : Expr := .const 25 []
def beqV : Expr := NatBeqPoint.beqValue

structure Slots (G : Context) : Prop where
  lit : NaturalLiteral.NatColumns G.1
  recf : RecFacts G
  zerof : ZeroFacts G
  pprod : WitnessPProd.Slots G
  beqClass : G.1.natOpClass 26 = 8
  beqValue : G.1.constValue 26 beqV 0
  beqType : G.1.constType 26 0 NatBeqPoint.beqType 0
  helper : Plain G 25 0 NatBeqHelper.helperValue NatBleHelper.helperType
  matcher : Plain G 24 1 NatBeqMatch.matchValue NatBeqMatch.matchType
  brec : Plain G 14 1 NatAddBrecOn.brecVal NatAddBrecOn.brecType
  go : Plain G 13 1 NatAddGo.goValue NatAddGo.goType
  cases : Plain G 11 1 NatAddWitnessCases.casesValue NatAddWitnessCases.casesType
  succElim : G.1.eliminator 2 = false
  goKind : G.1.kind 13 ≠ .ctorSlot
  fam : NatAddGo.FamilyFacts G
  bool : VLean.TermAdmission.NatReflectsReduction.BoolColumns G
  zeroAddr : G.1.natCtorAddress 1 = some false
  boolTrue : G.1.boolCtorAddress 17 = some true
  boolTrueTy : G.1.constType 17 0 BoolWitness.choice 0
  trueClass : G.1.natOpClass 150 = 0
  trueElim : G.1.eliminator 150 = false
  boolInd : G.2.isInd 15 = true
  boolPriv : G.1.slotPrivate 15 = false
  boolData : G.2.indData 15 0 0 2 0

variable {G : Context}

/-- The right side: `Nat.beq (n+1) (n+1)` unfolds to the structural definition. -/
theorem step1 (s : Slots G) :
    Core.Red G.1 G.2 (Primitive.app₂ 26 sn sn) (.app (.app beqV sn) sn) :=
  baseFull (.red_delta_nat_left 26 0 beqV NatBeqPoint.beqType sn sn sn false
    (by rw [s.beqClass]; decide) (by rw [s.beqClass]; decide) s.beqValue s.beqType (.linsts_skip _ _ rfl rfl)
    false (fun h => nomatch h) (fun _ => rfl)
    (baseFull (.stuck_succ 2 n n true rfl s.recf.succClass s.succElim false (fun h => nomatch h) (fun _ => rfl)
      (stuckLocal 2))) ⟨rfl,rfl⟩)

def T2 (x : Expr) : Expr := apps (.const 14 [L]) [mot,x,f25,x]
def Xgo (x : Expr) : Expr := apps (.const 13 [L]) [mot,x,f25]
def T4 (x : Expr) : Expr := .app (.proj 7 0 (Xgo x)) x

theorem step2 : Core.Red G.1 G.2 (.app (.app beqV sn) sn) (T2 sn) :=
  Recursive.betaChainRow (k := 1) rfl rfl

open NatAddOne (brecLevels goLevels casesLevels redUnfoldE iotaSucc)
open NaturalLiteral (shiftedRhsAt)
open CoreSoundness.IotaWitness (spine)

def Xv (x : Expr) : Expr := apps (inst NatAddGo.goValue) [mot,x,f25]
def X2 (x : Expr) : Expr := bc 3 (Xv x)
def X3 (x p : Expr) : Expr := apps (shiftedRhsAt L) ((spArgs (X2 x)).take 3 ++ [p])
def X4 (x p : Expr) : Expr := bc 6 (X3 x p)
def Cx : Expr := nth (X4 sn n) 2
def IH : Expr := nth (X4 sn n) 3

/-- The successor `n+1` is stuck and `n` is safe for it. -/
theorem stuckSucc (s : Slots G) : Core.Recursive.Stuck (Core.Recursive.Full G.1 G.2) sn false :=
  baseFull (.stuck_succ 2 n n true rfl s.recf.succClass s.succElim false (fun h => nomatch h) (fun _ => rfl)
    (stuckLocal 2))

theorem safeSucc (s : Slots G) : Core.Recursive.NatSafe (Core.Recursive.Full G.1 G.2) sn n :=
  baseFull (.nat_safe_stuck (.const 2 []) n (stuckSucc s) ⟨rfl,rfl⟩)

/-! ## The left side -/

theorem lStep1 (s : Slots G) :
    Core.Red G.1 G.2 (Primitive.app₂ 26 n n) (.app (.app beqV n) n) :=
  baseFull (.red_delta_nat_left 26 0 beqV NatBeqPoint.beqType n n n true (by rw [s.beqClass]; decide) (by rw [s.beqClass]; decide) s.beqValue s.beqType
    (.linsts_skip _ _ rfl rfl) false (fun h => nomatch h) (fun _ => rfl) (stuckLocal 2) ⟨rfl,rfl⟩)

theorem lStep2 : Core.Red G.1 G.2 (.app (.app beqV n) n) (T2 n) :=
  Recursive.betaChainRow (k := 1) rfl rfl

theorem rStep34 (s : Slots G) (x : Expr) (hx : x = n ∨ x = sn) : Core.Red G.1 G.2 (T2 x) (T4 x) := by
  have d := delta s.brec (us := [L]) (out := inst NatAddBrecOn.brecVal) rfl brecLevels (by decide) (by decide)
  rcases hx with rfl | rfl <;> exact redUnfold (k := 2) d (by decide) (by closedArgs) rfl rfl

theorem lhsRed (s : Slots G) : Core.Red G.1 G.2 (Primitive.app₂ 26 n n) (T4 n) :=
  redTrans (lStep1 s) (redTrans lStep2 (rStep34 s n (.inl rfl)) rfl rfl) rfl rfl

/-! ## The right side -/

theorem rStep2 : Core.Red G.1 G.2 (.app (.app beqV sn) sn) (T2 sn) :=
  Recursive.betaChainRow (k := 1) rfl rfl

theorem redGo (s : Slots G) : Core.Red G.1 G.2 (Xgo sn) (X4 sn n) := by
  have d := delta s.go (us := [L]) (out := inst NatAddGo.goValue) rfl goLevels (by decide) (by decide)
  have r₁ : Core.Red G.1 G.2 (Xgo sn) (X2 sn) := redUnfold (k := 2) d (by decide) (by closedArgs3) rfl (by decide)
  have r₂ : Core.Red G.1 G.2 (X2 sn) (X3 sn n) :=
    iotaSucc s.recf L (m := nth (X2 sn) 0) (z := nth (X2 sn) 1) (s := nth (X2 sn) 2) (mj := sn) (x := n)
      (safe := n) (ts := []) (by decide) (by decide) (by decide) (by decide) (by decide) (by simp)
      (.inl rfl) (safeSucc s)
  have r₃ : Core.Red G.1 G.2 (X3 sn n) (X4 sn n) := Recursive.betaChainRow (k := 5) rfl (by decide)
  exact redTrans r₁ (redTrans r₂ r₃ (by decide) (by decide)) (by decide) (by decide)

theorem redProjGo (s : Slots G) : Core.Red G.1 G.2 (.proj 7 0 (Xgo sn)) Cx := by
  apply Recursive.deriveFull
  refine .core (.reduce (.red_proj 7 0 (Xgo sn) (X4 sn n) Cx (.inr (redGo s)) ?_ ⟨by decide,by decide⟩))
  have hX4 : X4 sn n = apps (.const 8 [L,L]) (spArgs (X4 sn n)) := by rfl
  rw [hX4]
  exact ⟨8,2,2,0,0,[L,L],spArgs (X4 sn n),s.pprod.fields,by decide,s.pprod.parent,
    IotaWitness.spine 8 [L,L] (spArgs (X4 sn n)),getOfLookup rfl,⟨rfl,⟨0,s.pprod.ind⟩,rfl,s.pprod.univs.symm⟩⟩

def H2 : Expr := bc 3 (apps NatBeqHelper.helperValue [sn,IH,sn])
def H3 : Expr := bc 7 (apps (inst NatBeqMatch.matchValue) (spArgs H2))
def H4 : Expr := bc 4 (apps (inst NatAddWitnessCases.casesValue) (spArgs H3))
def O1 : Expr := apps (shiftedRhsAt L) (((spArgs H4).take 3) ++ [n,nth H4 4])
def O2 : Expr := bc 7 O1
def P4 : Expr := bc 4 (apps (inst NatAddWitnessCases.casesValue) (spArgs O2))
def P1 : Expr := apps (shiftedRhsAt L) (((spArgs P4).take 3) ++ [n,nth P4 4])
def target : Expr := .app (.proj 7 0 IH) n

local macro "instLevels" : tactic => `(tactic|
  repeat' first
  | exact .linsts_skip _ _ rfl rfl
  | exact .lget_last [] _ _ rfl
  | exact .lmax_same _
  | exact .linstls_skip _ _ rfl
  | apply LInstS.linsts_pi <;> try rfl
  | apply LInstS.linsts_app <;> try rfl
  | apply LInstS.linsts_lam <;> try rfl
  | apply LInstS.linsts_proj <;> try rfl
  | apply LInstS.linsts_sort <;> try rfl
  | exact .linsts_const _ _ _ _ rfl (.linstas_snoc [] [] _ _ _ (.linstas_nil _) (.linstls_param 0 _ _ (.lget_last [] _ _ rfl)))
  | apply LInstS.linsts_const <;> try rfl
  | apply LInstLS.linstls_param
  | apply LInstLS.linstls_succ
  | apply LInstLS.linstls_max <;> first | rfl | decide | skip)

theorem matchLevels : LInstS NatBeqMatch.matchValue [L] (inst NatBeqMatch.matchValue) := by
  unfold NatBeqMatch.matchValue
  instLevels

set_option maxHeartbeats 8000000 in
theorem rhsToTarget (s : Slots G) : Core.Red G.1 G.2 (T4 sn) target := by
  have r₁ : Core.Red G.1 G.2 (T4 sn) (.app Cx sn) :=
    baseFull (.red_app _ _ _ (redProjGo s) ⟨by decide,by decide⟩)
  have r₂ : Core.Red G.1 G.2 (.app Cx sn) H2 := by
    have d := delta s.helper (us := []) (out := NatBeqHelper.helperValue) rfl (.linsts_skip _ _ rfl rfl) (by decide) (by decide)
    exact redUnfoldE (k := 2) d (by decide) rfl (by decide) rfl (by decide)
  have r₃ : Core.Red G.1 G.2 H2 H3 := by
    have d := delta s.matcher (us := [L]) (out := inst NatBeqMatch.matchValue) rfl matchLevels (by decide) (by decide)
    exact redUnfoldE (k := 6) d (by decide) rfl (by decide) rfl (by decide)
  have r₄ : Core.Red G.1 G.2 H3 H4 := by
    have d := delta s.cases (us := [L]) (out := inst NatAddWitnessCases.casesValue) rfl casesLevels (by decide) (by decide)
    exact redUnfoldE (k := 3) d (by decide) rfl (by decide) rfl (by decide)
  have r₅ : Core.Red G.1 G.2 H4 O1 :=
    iotaSucc s.recf L (m := nth H4 0) (z := nth H4 1) (s := nth H4 2) (mj := sn) (x := n) (safe := n)
      (ts := [nth H4 4]) (by decide) (by decide) (by decide) (by decide) (by decide) (by simp; decide)
      (.inl rfl) (safeSucc s)
  have r₆ : Core.Red G.1 G.2 O1 O2 := Recursive.betaChainRow (k := 6) rfl (by decide)
  have r₇ : Core.Red G.1 G.2 O2 P4 := by
    have d := delta s.cases (us := [L]) (out := inst NatAddWitnessCases.casesValue) rfl casesLevels (by decide) (by decide)
    exact redUnfoldE (k := 3) d (by decide) rfl (by decide) rfl (by decide)
  have r₈ : Core.Red G.1 G.2 P4 P1 :=
    iotaSucc s.recf L (m := nth P4 0) (z := nth P4 1) (s := nth P4 2) (mj := sn) (x := n) (safe := n)
      (ts := [nth P4 4]) (by decide) (by decide) (by decide) (by decide) (by decide) (by simp; decide)
      (.inl rfl) (safeSucc s)
  have r₉ : Core.Red G.1 G.2 P1 target := Recursive.betaChainRow (k := 9) rfl (by decide)
  exact redTrans r₁ (redTrans r₂ (redTrans r₃ (redTrans r₄ (redTrans r₅ (redTrans r₆ (redTrans r₇ (redTrans r₈ r₉
    (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide))
    (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)

theorem rhsRed (s : Slots G) : Core.Red G.1 G.2 (Primitive.app₂ 26 sn sn) target :=
  redTrans (step1 s) (redTrans rStep2 (redTrans (rStep34 s sn (.inr rfl)) (rhsToTarget s) (by decide) (by decide))
    (by decide) (by decide)) rfl (by decide)

/-! ## The two sides meet -/

theorem ihEq : X2 n = IH := rfl

theorem stuckIH (s : Slots G) : Core.Recursive.Stuck (Core.Recursive.Full G.1 G.2) IH true := by
  apply Recursive.deriveFull
  apply Recursive.FullRow.guard
  refine ⟨.many,.stuck_rec _ n n N 3 0 0 0 2 1
    ⟨by decide,[L],spArgs IH,(spArgs IH).take 3,[],[],0,spine 3 [L] (spArgs IH),s.recf.kindRec,s.recf.privRec,
      s.recf.recData,rfl,.inl rfl⟩
    (stuckLocal 2) ⟨N,[],[],baseFull (.infer_fvar _ _ ⟨rfl,rfl⟩),.inl rfl,spine 0 [] [],s.fam.isInd,s.fam.priv,s.fam.indData⟩
    (by decide)⟩

theorem normalIH (s : Slots G) : Core.Recursive.Normal (Core.Recursive.Full G.1 G.2) IH 1 :=
  baseFull (.normal_stuck _ 1 true (.inl rfl) (stuckIH s))

theorem redGoN (s : Slots G) : Core.Red G.1 G.2 (Xgo n) IH := by
  have d := delta s.go (us := [L]) (out := inst NatAddGo.goValue) rfl goLevels (by decide) (by decide)
  exact redUnfold (k := 2) d (by decide) (by closedArgs3) rfl (by decide)

theorem normalGo (s : Slots G) : Core.Recursive.Normal (Core.Recursive.Full G.1 G.2) (Xgo n) 1 :=
  baseFull (.normal_shape _ 1 (.inl rfl)
    (.shape_const _ 13 [L] [mot,n,f25] (spine 13 [L] [mot,n,f25]) s.go.elim (fun h => (h s.go.cls).elim)
      (fun h => by rw [s.go.cls] at h; cases h)))

theorem normalIH' (s : Slots G) : Core.Recursive.Normal (Core.Recursive.Full G.1 G.2) IH 2 :=
  baseFull (.normal_stuck _ 2 true (.inr rfl) (stuckIH s))

/-- `go` at `n` and the recursor term it unfolds to have equal first projections. -/
theorem projEq (s : Slots G) :
    Core.DefEq G.1 G.2 (.proj 7 0 IH) (.proj 7 0 (Xgo n)) true := by
  have nl : Core.Recursive.Normal (Core.Recursive.Full G.1 G.2) (.proj 7 0 IH) 1 :=
    baseFull (.normal_proj (.proj 7 0 IH) IH (.const 3 [L]) 7 0 [] (spArgs IH) (.spine_head _ (fun _ _ h => nomatch h))
      (normalIH s) (spine 3 [L] (spArgs IH)) (by simp [Core.cheapProjHead,s.recf.kindRec]))
  have nr : Core.Recursive.Normal (Core.Recursive.Full G.1 G.2) (.proj 7 0 (Xgo n)) 1 :=
    baseFull (.normal_proj (.proj 7 0 (Xgo n)) (Xgo n) (.const 13 [L]) 7 0 [] [mot,n,f25] (.spine_head _ (fun _ _ h => nomatch h))
      (normalGo s) (spine 13 [L] [mot,n,f25]) (by simp [Core.cheapProjHead,s.goKind]))
  have fwd : Core.DefEq G.1 G.2 (Xgo n) IH true :=
    baseFull (.defeq_red_ev _ _ _ IH IH N N N .zero true true false false (redGoN s) (fun h => nomatch h)
      (fun _ => rfl) (fun h => nomatch h) (fun h => (h ⟨rfl,rfl⟩).elim) (.inl rfl)
      (.inr ⟨rfl,fun h => h.2.2.1 rfl⟩) (fun _ => normalIH' s) (fun h => nomatch h) (fun h => nomatch h)
      (fun h => nomatch h) (fun _ => rfl) (.inl rfl) (fun h => nomatch h) (fun h => nomatch h)
      ⟨by decide,by decide,.inr rfl⟩)
  have tgt : Core.DefEq G.1 G.2 IH (Xgo n) true := baseFull (.defeq_symm _ _ true true fwd ⟨by decide,by decide,.inr rfl⟩)
  exact baseFull (.defeq_proj 7 0 IH (Xgo n) true true (fun _ => tgt) nl nr ⟨by decide,by decide,.inr rfl⟩)

theorem appEq (s : Slots G) : Core.DefEq G.1 G.2 target (T4 n) true := by
  have na : Core.Recursive.Normal (Core.Recursive.Full G.1 G.2) target 2 :=
    baseFull (.normal_stuck _ 2 true (.inr rfl)
      (baseFull (.stuck_proj target IH IH 7 0 [n] (by decide) (.spine_app _ _ _ [] (.spine_head _ (fun _ _ h => nomatch h)))
        false (fun h => nomatch h) (fun _ => rfl) (stuckIH s))))
  have nb : Core.Recursive.Normal (Core.Recursive.Full G.1 G.2) (T4 n) 2 :=
    baseFull (.normal_stuck _ 2 true (.inr rfl)
      (baseFull (.stuck_proj (T4 n) (Xgo n) IH 7 0 [n] (by decide) (.spine_app _ _ _ [] (.spine_head _ (fun _ _ h => nomatch h)))
        true (fun _ => redGoN s) (fun h => nomatch h) (stuckIH s))))
  exact baseFull (.defeq_app_ev (.proj 7 0 IH) n (.proj 7 0 (Xgo n)) n target (T4 n) true true
    (fun _ => projEq s) (fun h => (h rfl).elim)
    ⟨.inr ⟨rfl,fun h => h.1 rfl⟩,.inr ⟨rfl,fun h => h.1 rfl⟩,fun _ => na,fun _ => nb⟩
    ⟨by decide,by decide,.inr rfl⟩)

/-- `Nat.beq (n+1) (n+1)` converts to `Nat.beq n n`. -/
theorem beqSucc (s : Slots G) :
    Core.DefEq G.1 G.2 (Primitive.app₂ 26 n n) (Primitive.app₂ 26 sn sn) true := by
  have d2 : Core.DefEq G.1 G.2 (Primitive.app₂ 26 sn sn) (T4 n) true :=
    baseFull (.defeq_red _ _ _ true true true (rhsRed s) (fun _ => appEq s) (fun h => nomatch h) (fun h => nomatch h)
      ⟨by decide,by decide,.inr rfl⟩)
  exact baseFull (.defeq_red _ _ _ true true true (lhsRed s)
    (fun _ => baseFull (.defeq_symm _ _ true true d2 ⟨by decide,by decide,.inr rfl⟩))
    (fun h => nomatch h) (fun h => nomatch h) ⟨by decide,by decide,.inr rfl⟩)

/-! ## The zero case -/

def FalseC : Expr := .const 153 []
def TrueC : Expr := .const 150 []
def motB : Expr := .lam BoolWitness.choice (.sort .zero)
/-- `Bool.rec (fun _ => Prop) False True (Nat.beq a b)`. -/
def Mc (a b : Expr) : Expr := apps (.const 18 [.succ .zero]) [motB,FalseC,TrueC,Primitive.app₂ 26 a b]

private def viaLit : ReadFlags := ⟨false,true⟩
private theorem stepsLit {a : Expr} {m : Literal}
    (red : Core.Red G.1 G.2 m.expr a) : viaLit.steps (Core.Red G.1 G.2) a m.expr a := by
  intro b hit
  cases b
  · contradiction
  · exact red
private theorem skipsLit (a : Expr) (m : Literal) : viaLit.skips a m.expr a := by
  intro b hit
  cases b
  · rfl
  · contradiction

theorem redZero (s : Slots G) : Core.Red G.1 G.2 zeroLiteral.expr Z :=
  baseFull (.red_nat_zero zeroLiteral 1 0 _ rfl s.zeroAddr s.recf.nat.zero ⟨rfl,rfl⟩)

theorem beqZero (s : Slots G) : Core.Red G.1 G.2 (Primitive.app₂ 26 Z Z) (.const 17 []) :=
  baseFull (.red_nat_beq_true 26 0 NatBeqPoint.beqType Z Z Z Z zeroLiteral zeroLiteral
    s.beqClass s.beqType viaLit viaLit (stepsLit (redZero s)) (skipsLit _ _) (stepsLit (redZero s)) (skipsLit _ _)
    17 0 BoolWitness.choice s.boolTrue s.boolTrueTy rfl ⟨rfl,rfl⟩)

theorem mZeroRed (s : Slots G) : Core.Red G.1 G.2 (Mc Z Z) TrueC := by
  have h := dispatchReduced s.bool true (major := Primitive.app₂ 26 Z Z) (f := motB) (l := FalseC) (r := TrueC)
    (.inr (beqZero s)) rfl rfl rfl rfl
  exact redTrans h (Recursive.betaChainRow (k := 2) rfl rfl) (by decide) (by decide)

/-- `True` converts to `Bool.rec … (Nat.beq 0 0)`. -/
theorem trueConv (s : Slots G) : Core.DefEq G.1 G.2 TrueC (Mc Z Z) true :=
  baseFull (.defeq_symm _ _ true true
    (baseFull (.defeq_red _ _ _ true true false (mZeroRed s) (fun h => nomatch h) (fun _ => rfl)
      (fun _ => .shape_const _ 150 [] [] (spine 150 [] []) s.trueElim
        (fun h => (h s.trueClass).elim) (fun h => by rw [s.trueClass] at h; cases h))
      ⟨rfl,rfl,.inr rfl⟩)) ⟨rfl,rfl,.inr rfl⟩)

/-! ## `Bool.rec` over the two calls -/

theorem inferBeq (s : Slots G) {a b : Expr} (ia : Core.Infer G.1 G.2 a N) (ib : Core.Infer G.1 G.2 b N)
    (la : a.lbr = 0) (lb : b.lbr = 0) :
    Core.Infer G.1 G.2 (Primitive.app₂ 26 a b) (.const 15 []) := by
  have hf : Core.Infer G.1 G.2 (.const 26 []) NatBeqPoint.beqType :=
    baseFull (.infer_const _ _ 0 _ _ _ rfl s.beqType (.linsts_skip _ _ rfl rfl) ⟨rfl,rfl⟩)
  have f₁ := appInfer (Γ := G) (A := N) (B := .pi N (.const 15 [])) hf la (by decide)
    ⟨by simp [Expr.lbr,la],by simp [Example.plug,Expr.lbr,N,Core.Families.Example.Natural.N]⟩
  exact appInfer (Γ := G) (A := N) (B := .const 15 []) f₁ lb (by decide)
    ⟨by simp [Primitive.app₂,Expr.lbr,la,lb],by simp [Example.plug,Expr.lbr]⟩

theorem inferN (i : Nat) : Core.Infer G.1 G.2 (nv i) N := baseFull (.infer_fvar _ _ ⟨rfl,rfl⟩)

theorem inferSn (s : Slots G) : Core.Infer G.1 G.2 sn N := by
  have hs : Core.Infer G.1 G.2 S (.pi N N) :=
    baseFull (.infer_const _ _ 0 _ _ _ rfl s.recf.nat.succ (.linsts_skip _ _ rfl rfl) ⟨rfl,rfl⟩)
  exact appInfer (Γ := G) (A := N) (B := N) hs rfl (by decide) ⟨rfl,rfl⟩

theorem stuckMc (s : Slots G) {a b m : Expr} (ia : Core.Infer G.1 G.2 (Primitive.app₂ 26 a b) (.const 15 []))
    (red : Core.Red G.1 G.2 (Primitive.app₂ 26 a b) m)
    (st : Core.Recursive.Stuck (Core.Recursive.Full G.1 G.2) m true) (lw : (Mc a b).lbr = 0) :
    Core.Recursive.Stuck (Core.Recursive.Full G.1 G.2) (Mc a b) true := by
  apply Recursive.deriveFull
  apply Recursive.FullRow.guard
  refine ⟨.many,.stuck_rec _ m (Primitive.app₂ 26 a b) (.const 15 []) 18 15 0 0 2 0
    ⟨lw,[.succ .zero],[motB,FalseC,TrueC,Primitive.app₂ 26 a b],[motB,FalseC,TrueC],[],[],0,
      spine 18 [.succ .zero] [motB,FalseC,TrueC,Primitive.app₂ 26 a b],s.bool.kindR,s.bool.privR,s.bool.data,rfl,.inr red⟩
    st ⟨.const 15 [],[],[],ia,.inl rfl,spine 15 [] [],s.boolInd,s.boolPriv,s.boolData⟩ (by decide)⟩

theorem stuckTarget (s : Slots G) : Core.Recursive.Stuck (Core.Recursive.Full G.1 G.2) target true :=
  baseFull (.stuck_proj target IH IH 7 0 [n] (by decide) (.spine_app _ _ _ [] (.spine_head _ (fun _ _ h => nomatch h)))
    false (fun h => nomatch h) (fun _ => rfl) (stuckIH s))

theorem stuckT4 (s : Slots G) : Core.Recursive.Stuck (Core.Recursive.Full G.1 G.2) (T4 n) true :=
  baseFull (.stuck_proj (T4 n) (Xgo n) IH 7 0 [n] (by decide) (.spine_app _ _ _ [] (.spine_head _ (fun _ _ h => nomatch h)))
    true (fun _ => redGoN s) (fun h => nomatch h) (stuckIH s))

/-- `Bool.rec (fun _ => Prop) False True (Nat.beq n n)` converts to the same at `n+1`. -/
theorem mcSucc (s : Slots G) : Core.DefEq G.1 G.2 (Mc n n) (Mc sn sn) true := by
  have na : Core.Recursive.Normal (Core.Recursive.Full G.1 G.2) (Mc n n) 2 :=
    baseFull (.normal_stuck _ 2 true (.inr rfl)
      (stuckMc s (inferBeq s (inferN 2) (inferN 2) rfl rfl) (lhsRed s) (stuckT4 s) (by decide)))
  have nb : Core.Recursive.Normal (Core.Recursive.Full G.1 G.2) (Mc sn sn) 2 :=
    baseFull (.normal_stuck _ 2 true (.inr rfl)
      (stuckMc s (inferBeq s (inferSn s) (inferSn s) rfl rfl) (rhsRed s) (stuckTarget s) (by decide)))
  exact baseFull (.defeq_app_ev (apps (.const 18 [.succ .zero]) [motB,FalseC,TrueC]) (Primitive.app₂ 26 n n)
    (apps (.const 18 [.succ .zero]) [motB,FalseC,TrueC]) (Primitive.app₂ 26 sn sn) (Mc n n) (Mc sn sn) true true
    (fun h => (h rfl).elim) (fun _ => beqSucc s)
    ⟨.inr ⟨rfl,fun h => h.1 rfl⟩,.inr ⟨rfl,fun h => h.1 rfl⟩,fun _ => na,fun _ => nb⟩
    ⟨by decide,by decide,.inr rfl⟩)

end VLean.TermAdmission.NatBeqSucc
