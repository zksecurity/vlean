/- `Nat.add n 1` unfolds to `Nat.succ n` through the exported structural definitions. -/
import Proof.TermAdmission.NatDivisionHelper
import Proof.TermAdmission.NatWitnessOfNat
import Proof.TermAdmission.NatAddWitnessEvidence

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace VLean.TermAdmission.NatAddOne
open Core Core.Admission Core.Families CoreSoundness
open Core.Recursive (baseFull)
open Core.Families.Example
open Core.Families.Example.Natural (N Z S L U recType succBody zeroBody wrap)

def lbeq : Level → Level → Bool
  | .zero,.zero => true
  | .succ a,.succ b => lbeq a b
  | .max a b,.max c d => lbeq a c && lbeq b d
  | .imax a b,.imax c d => lbeq a c && lbeq b d
  | .param i,.param j => i == j
  | _,_ => false

/-- Level `0` instantiated at one, with `max` collapsing equal arguments. -/
def lv : Level → Level
  | .zero => .zero
  | .succ a => .succ (lv a)
  | .max a b => if lbeq (lv a) (lv b) then lv a else .max (lv a) (lv b)
  | .imax a b => .imax (lv a) (lv b)
  | .param 0 => L
  | .param i => .param i

def inst : Expr → Expr
  | .sort l => .sort (lv l)
  | .const c us => .const c (us.map lv)
  | .app a b => .app (inst a) (inst b)
  | .lam a b => .lam (inst a) (inst b)
  | .pi a b => .pi (inst a) (inst b)
  | .proj c i x => .proj c i (inst x)
  | e => e

theorem asRes : LInstAS [NatAddBelow.resultLevel] [L] [L] :=
  .linstas_snoc [] [] _ _ _ (.linstas_nil _) NatAddWitness.belowLevelOne
theorem asUR : LInstAS [U,NatAddBelow.resultLevel] [L] [L,L] :=
  .linstas_snoc [U] [L] _ _ _ (.linstas_snoc [] [] _ _ _ (.linstas_nil _)
    (.linstls_param 0 _ _ (.lget_last [] _ _ rfl))) NatAddWitness.belowLevelOne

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
  | exact .linsts_const _ _ _ _ rfl (.linstas_snoc [_] [_] _ _ _ (.linstas_snoc [] [] _ _ _ (.linstas_nil _) (.linstls_param 0 _ _ (.lget_last [] _ _ rfl))) (.linstls_param 0 _ _ (.lget_last [] _ _ rfl)))
  | exact .linsts_const _ _ _ _ rfl (.linstas_snoc [] [] _ _ _ (.linstas_nil _) (.linstls_param 0 _ _ (.lget_last [] _ _ rfl)))
  | exact .linsts_const _ _ _ _ rfl asRes
  | exact .linsts_const _ _ _ _ rfl asUR
  | apply LInstS.linsts_const <;> try rfl
  | apply LInstLS.linstls_param
  | apply LInstLS.linstls_succ
  | apply LInstLS.linstls_max <;> first | rfl | decide | skip)

theorem brecLevels : LInstS NatAddBrecOn.brecVal [L] (inst NatAddBrecOn.brecVal) := by
  unfold NatAddBrecOn.brecVal
  instLevels

theorem goLevels : LInstS NatAddGo.goValue [L] (inst NatAddGo.goValue) := by
  unfold NatAddGo.goValue NatAddGo.recMotive NatAddGo.zeroMinor NatAddGo.succMinor NatAddGo.mk NatAddGo.prod
    NatAddGo.below NatAddGo.stepType NatAddGo.unitType NatAddGo.unitValue
  instLevels

theorem casesLevels : LInstS NatAddWitnessCases.casesValue [L] (inst NatAddWitnessCases.casesValue) := by
  unfold NatAddWitnessCases.casesValue
  instLevels

theorem matchLevels : LInstS NatAddWitnessCases.MatchOne.matchValue [L] (inst NatAddWitnessCases.MatchOne.matchValue) := by
  unfold NatAddWitnessCases.MatchOne.matchValue
  instLevels

/-! ## Reduction helpers -/

section Helpers
variable {G : Context}

theorem lbrApps : ∀ (args : List Expr) {f : Expr}, f.lbr = 0 → (∀ a ∈ args, a.lbr = 0) → (apps f args).lbr = 0
  | [], _, hf, _ => hf
  | a :: as, f, hf, ha => by
    have h0 := ha a (by simp)
    exact lbrApps as (f := .app f a) (by simp [Expr.lbr,hf,h0]) (fun b hb => ha b (by simp [hb]))

theorem redApps : ∀ (args : List Expr) {f f' : Expr}, Core.Red G.1 G.2 f f' → f.lbr = 0 → f'.lbr = 0 →
    (∀ a ∈ args, a.lbr = 0) → Core.Red G.1 G.2 (apps f args) (apps f' args)
  | [], _, _, r, _, _, _ => r
  | a :: as, f, f', r, hf, hf', ha => by
    have h0 := ha a (by simp)
    have r1 : Core.Red G.1 G.2 (.app f a) (.app f' a) :=
      baseFull (.red_app _ _ _ r ⟨by simp [Expr.lbr,hf,h0],by simp [Expr.lbr,hf',h0]⟩)
    exact redApps as r1 (by simp [Expr.lbr,hf,h0]) (by simp [Expr.lbr,hf',h0]) (fun b hb => ha b (by simp [hb]))

theorem redTrans {a b c : Expr} (h₁ : Core.Red G.1 G.2 a b) (h₂ : Core.Red G.1 G.2 b c)
    (la : a.lbr = 0) (lc : c.lbr = 0) : Core.Red G.1 G.2 a c :=
  baseFull (.red_trans _ _ _ h₁ h₂ ⟨la,lc⟩)

/-- Unfold the head constant of a spine and run the beta steps. -/
theorem redUnfold {c : Nat} {us : List Level} {v t : Expr} {args : List Expr} {k : Nat}
    (d : Core.Red G.1 G.2 (.const c us) v) (hv : v.lbr = 0) (hargs : ∀ a ∈ args, a.lbr = 0)
    (hb : Recursive.betaChain (k+1) (apps v args) = some t) (ht : t.lbr = 0) :
    Core.Red G.1 G.2 (apps (.const c us) args) t :=
  redTrans (redApps args d rfl hv hargs) (Recursive.betaChainRow hb ht) (lbrApps args rfl hargs) ht

end Helpers

/-! ## The exported columns -/

structure Plain (G : Context) (c n : Nat) (v t : Expr) : Prop where
  cls : G.1.natOpClass c = 0
  elim : G.1.eliminator c = false
  value : G.1.constValue c v 0
  decl : G.1.constType c n t 0

structure Slots (G : Context) : Prop where
  lit : NaturalLiteral.NatColumns G.1
  num : NatWitnessOfNat.NumeralSlots G
  recf : NatAddGo.RecFacts G
  zerof : NatAddGo.ZeroFacts G
  pprod : WitnessPProd.Slots G
  addClass : G.1.natOpClass 50 = 1
  addValue : G.1.constValue 50 (NatAddPoint.binaryBrecValue 49) 0
  addType : G.1.constType 50 0 NatAddPoint.addType 0
  helper : Plain G 49 0 NatAddHelper.helperValue NatAddPoint.helperType
  brec : Plain G 14 1 NatAddBrecOn.brecVal NatAddBrecOn.brecType
  go : Plain G 13 1 NatAddGo.goValue NatAddGo.goType
  matcher : Plain G 12 1 NatAddWitnessCases.MatchOne.matchValue NatAddWitnessCases.MatchOne.matchType
  cases : Plain G 11 1 NatAddWitnessCases.casesValue NatAddWitnessCases.casesType

def nv (i : Nat) : Expr := .fvar i N
def one1 : Expr := NatWitnessOfNat.numeral 1
def motA : Expr := NatAddPoint.motive
def addV : Expr := NatAddPoint.binaryBrecValue 49

section Steps
variable {G : Context}

theorem delta {c n : Nat} {v t : Expr} (p : Plain G c n v t) {us : List Level} {out : Expr}
    (hu : us.length = n) (inst : LInstS v us out) (lv : v.lbr = 0) (lo : out.lbr = 0) :
    Core.Red G.1 G.2 (.const c us) out :=
  baseFull (.red_delta c n 0 us v t out hu p.cls p.elim p.value p.decl inst ⟨rfl,lo⟩)

theorem stuckLocal (i : Nat) : Core.Recursive.Stuck (Core.Recursive.Full G.1 G.2) (nv i) true :=
  baseFull (.stuck_fvar _ N i [] rfl (.spine_head _ (fun _ _ h => nomatch h)))

/-- `Nat.add n 1` unfolds to the structural definition applied to the numeral. -/
theorem step1 (s : Slots G) (i : Nat) :
    Core.Red G.1 G.2 (Primitive.app₂ 50 (nv i) one1) (.app (.app addV (nv i)) one1) :=
  baseFull (.red_delta_nat_left 50 0 addV NatAddPoint.addType (nv i) one1 (nv i) true
    (by rw [s.addClass]; decide) (by rw [s.addClass]; decide) s.addValue s.addType (.linsts_skip _ _ rfl rfl)
    false (fun h => nomatch h) (fun _ => rfl) (stuckLocal i) ⟨rfl,rfl⟩)

def T2 (i : Nat) : Expr := apps (.const 14 [L]) [motA,one1,.const 49 [],nv i]
def Xgo : Expr := apps (.const 13 [L]) [motA,one1,.const 49 []]
def T4 (i : Nat) : Expr := .app (.proj 7 0 Xgo) (nv i)

macro "closedArgs3" : tactic => `(tactic|
  (intro a ha; simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
   rcases ha with h | h | h <;> (rw [h]; first | decide | rfl)))

macro "closedArgs" : tactic => `(tactic|
  (intro a ha; simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
   rcases ha with h | h | h | h <;> (rw [h]; first | decide | rfl)))

theorem step2 (i : Nat) :
    Core.Red G.1 G.2 (.app (.app addV (nv i)) one1) (T2 i) :=
  Recursive.betaChainRow (k := 1) rfl rfl

theorem step34 (s : Slots G) (i : Nat) : Core.Red G.1 G.2 (T2 i) (T4 i) := by
  have d := delta s.brec (us := [L]) (out := inst NatAddBrecOn.brecVal) rfl brecLevels (by decide) (by decide)
  exact redUnfold (k := 2) d (by decide) (by closedArgs) rfl rfl

end Steps

/-! ## Nat.rec iota rows with a reducible major premise and trailing arguments -/

section Iota
variable {G : Context}
open NatAddGo (RecFacts ZeroFacts)
open NaturalLiteral (shiftedRhsAt rhsLevelsAt)
open NatAddGo (zeroShiftedAt zeroRhsLevelsAt)
open CoreSoundness.IotaWitness (spine)

theorem iotaSucc (f : RecFacts G) (l : Level) {m z s mj x safe : Expr} {ts : List Expr}
    (cm : m.lbr = 0) (cz : z.lbr = 0) (cs : s.lbr = 0) (cj : mj.lbr = 0) (cx : x.lbr = 0)
    (cts : ∀ a ∈ ts, a.lbr = 0) (hred : mj = .app S x ∨ Core.Red G.1 G.2 mj (.app S x))
    (hsafe : Core.Recursive.NatSafe (Core.Recursive.Full G.1 G.2) (.app S x) safe) :
    Core.Red G.1 G.2 (apps (.const 3 [l]) ([m,z,s,mj] ++ ts)) (apps (shiftedRhsAt l) ([m,z,s,x] ++ ts)) := by
  let row : RecursorRows.Row :=
    ⟨3,2,0,1,[l],[],[m,z,s],[],ts,mj,.app S x,[],[x],wrap succBody,shiftedRhsAt l⟩
  have lbrShifted : (shiftedRhsAt l).lbr = 0 := rfl
  have lbrS : S.lbr = 0 := rfl
  apply Recursive.deriveFull
  apply Recursive.FullRow.iota
  apply Recursive.IotaStep.red_iota_succ _ _ safe row
  · exact ⟨f.kindRec,f.univRec.symm,spine 3 [l] ([m,z,s,mj] ++ ts),f.recData⟩
  · exact hred
  · exact ⟨f.kindCtor,f.privRec,f.privCtor,f.privRhs⟩
  · exact f.succClass
  · exact hsafe
  · exact spine 2 [] [x]
  · refine ⟨rfl,rfl,(by show exprLpb (wrap succBody) ≤ G.2.universeCount 3; rw [f.univRec]; decide),f.recItem,rhsLevelsAt l,?_⟩
    first | rfl | simp [apps,List.foldl_append,row]
  · left
    refine ⟨0,1,0,0,0,0,recType,.app (.bvar 3) (.bvar 0),.sort L,L,f.ctorOf,f.ctorData,
      f.nat.recursor,?_,f.nat.former,.pi_tail_nil _,.lp_succ _⟩
    repeat' first | apply PiTail.pi_tail_step | exact .pi_tail_nil _
  · exact ⟨lbrApps _ (by rfl) (by intro a ha; simp at ha; rcases ha with rfl | rfl | rfl | rfl | h <;> first | assumption | exact cts a h),
      lbrApps _ lbrShifted (by intro a ha; simp at ha; rcases ha with rfl | rfl | rfl | rfl | h <;> first | assumption | exact cts a h)⟩


theorem iotaZero (f : RecFacts G) (zf : ZeroFacts G) (l : Level) {m z s mj : Expr} {ts : List Expr}
    (cm : m.lbr = 0) (cz : z.lbr = 0) (cs : s.lbr = 0) (cj : mj.lbr = 0)
    (cts : ∀ a ∈ ts, a.lbr = 0) (hred : mj = Z ∨ Core.Red G.1 G.2 mj Z) :
    Core.Red G.1 G.2 (apps (.const 3 [l]) ([m,z,s,mj] ++ ts)) (apps (zeroShiftedAt l) ([m,z,s] ++ ts)) := by
  let row : RecursorRows.Row :=
    ⟨3,1,0,0,[l],[],[m,z,s],[],ts,mj,Z,[],[],wrap zeroBody,zeroShiftedAt l⟩
  have lbrShifted : (zeroShiftedAt l).lbr = 0 := rfl
  apply Recursive.deriveFull
  apply Recursive.FullRow.iota
  apply Recursive.IotaStep.red_iota _ _ row
  · exact ⟨f.kindRec,f.univRec.symm,spine 3 [l] ([m,z,s,mj] ++ ts),f.recData⟩
  · exact hred
  · exact ⟨zf.kindCtor,f.privRec,zf.privCtor,zf.privRhs⟩
  · exact fun h => absurd h zf.notSucc
  · exact spine 1 [] []
  · refine ⟨rfl,rfl,(by show exprLpb (wrap zeroBody) ≤ G.2.universeCount 3; rw [f.univRec]; decide),
      zf.recItem,zeroRhsLevelsAt l,?_⟩
    first | rfl | simp [apps,List.foldl_append,row]
  · left
    refine ⟨0,0,0,0,0,0,recType,.app (.bvar 3) (.bvar 0),.sort L,L,zf.ctorOf,zf.ctorData,
      f.nat.recursor,?_,f.nat.former,.pi_tail_nil _,.lp_succ _⟩
    repeat' first | apply PiTail.pi_tail_step | exact .pi_tail_nil _
  · exact ⟨lbrApps _ (by rfl) (by intro a ha; simp at ha; rcases ha with rfl | rfl | rfl | rfl | h <;> first | assumption | exact cts a h),
      lbrApps _ lbrShifted (by intro a ha; simp at ha; rcases ha with rfl | rfl | rfl | h <;> first | assumption | exact cts a h)⟩

end Iota

/-! ## Evaluated terms -/

def bc (k : Nat) (e : Expr) : Expr := (Recursive.betaChain k e).getD e
def spArgs : Expr → List Expr
  | .app f a => spArgs f ++ [a]
  | _ => []
def nth (e : Expr) (k : Nat) : Expr := (spArgs e).getD k (.bvar 0)

def Xv : Expr := apps (inst NatAddGo.goValue) [motA,one1,.const 49 []]
def X2 : Expr := bc 3 Xv
def X3 : Expr := apps (NaturalLiteral.shiftedRhsAt L) ((spArgs X2).take 3 ++ [.natLit 0])
def X4 : Expr := bc 6 X3
def Cx : Expr := nth X4 2
def IH : Expr := nth X4 3

section Product
variable {G : Context}
open NaturalLiteral (shiftedRhsAt)
open CoreSoundness.IotaWitness (spine)

theorem redNumeral (s : Slots G) : Core.Red G.1 G.2 one1 (.app S (.natLit 0)) :=
  redTrans (NatWitnessOfNat.numeralRed s.num 1) (NaturalLiteral.succLawOne s.lit) (by decide) (by decide)

theorem safeOne (s : Slots G) :
    Core.Recursive.NatSafe (Core.Recursive.Full G.1 G.2) (.app S (.natLit 0)) (.natLit 1) :=
  baseFull (.nat_safe_red _ _ (NaturalLiteral.packOne s.lit) ⟨by decide,by decide⟩)

/-- `Nat.brecOn.go` at the numeral one reaches the pair holding the step's application. -/
theorem redGo (s : Slots G) : Core.Red G.1 G.2 Xgo X4 := by
  have d := delta s.go (us := [L]) (out := inst NatAddGo.goValue) rfl goLevels (by decide) (by decide)
  have r₁ : Core.Red G.1 G.2 Xgo X2 := redUnfold (k := 2) d (by decide) (by closedArgs3) rfl (by decide)
  have r₂ : Core.Red G.1 G.2 X2 X3 := by
    have := iotaSucc s.recf L (m := nth X2 0) (z := nth X2 1) (s := nth X2 2) (mj := one1) (x := .natLit 0)
      (safe := .natLit 1) (ts := []) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by simp) (.inr (redNumeral s)) (safeOne s)
    exact this
  have r₃ : Core.Red G.1 G.2 X3 X4 := Recursive.betaChainRow (k := 5) rfl (by decide)
  exact redTrans r₁ (redTrans r₂ r₃ (by decide) (by decide)) (by decide) (by decide)

end Product

end VLean.TermAdmission.NatAddOne
