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
open NatAddGo (zeroShiftedAt)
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


theorem redProjGo (s : Slots G) : Core.Red G.1 G.2 (.proj 7 0 Xgo) Cx := by
  apply Recursive.deriveFull
  refine .core (.reduce (.red_proj 7 0 Xgo X4 Cx (.inr (redGo s)) ?_ ⟨by decide,by decide⟩))
  have hX4 : X4 = apps (.const 8 [L,L]) (spArgs X4) := by rfl
  rw [hX4]
  exact ⟨8,2,2,0,0,[L,L],spArgs X4,s.pprod.fields,by decide,s.pprod.parent,
    IotaWitness.spine 8 [L,L] (spArgs X4),getOfLookup rfl,⟨rfl,⟨0,s.pprod.ind⟩,rfl,s.pprod.univs.symm⟩⟩

def H2 (i : Nat) : Expr := bc 3 (apps NatAddHelper.helperValue [.app S (.natLit 0),IH,nv i])
def H3 (i : Nat) : Expr := bc 5 (apps (inst NatAddWitnessCases.MatchOne.matchValue) (spArgs (H2 i)))
def H4 (i : Nat) : Expr := bc 4 (apps (inst NatAddWitnessCases.casesValue) (spArgs (H3 i)))
def O1 (i : Nat) : Expr := apps (shiftedRhsAt L) (((spArgs (H4 i)).take 3) ++ [.natLit 0,nth (H4 i) 4])
def O2 (i : Nat) : Expr := bc 10 (O1 i)


theorem spArgs_lbr : ∀ e : Expr, e.lbr = 0 → ∀ a ∈ spArgs e, a.lbr = 0
  | .app f a, h => by
    simp only [Expr.lbr,Nat.max_eq_zero_iff] at h
    intro b hb
    simp only [spArgs,List.mem_append,List.mem_singleton] at hb
    rcases hb with hb | rfl
    · exact spArgs_lbr f h.1 b hb
    · exact h.2
  | .bvar _, _ => by simp [spArgs]
  | .fvar _ _, _ => by simp [spArgs]
  | .sort _, _ => by simp [spArgs]
  | .const _ _, _ => by simp [spArgs]
  | .lam _ _, _ => by simp [spArgs]
  | .pi _ _, _ => by simp [spArgs]
  | .letE _ _ _, _ => by simp [spArgs]
  | .proj _ _ _, _ => by simp [spArgs]
  | .natLit _, _ => by simp [spArgs]
  | .strLit _, _ => by simp [spArgs]

theorem redUnfoldE {c : Nat} {us : List Level} {v e t : Expr} {k : Nat}
    (d : Core.Red G.1 G.2 (.const c us) v) (hv : v.lbr = 0) (he : e = apps (.const c us) (spArgs e))
    (le : e.lbr = 0)
    (hb : Recursive.betaChain (k+1) (apps v (spArgs e)) = some t) (ht : t.lbr = 0) :
    Core.Red G.1 G.2 e t := by
  have hargs := spArgs_lbr e le
  rw [he] at le ⊢
  exact redUnfold d hv hargs hb ht

set_option maxHeartbeats 4000000 in
theorem redToS0 (s : Slots G) : Core.Red G.1 G.2 (T4 0) (O2 0) := by
  have hc : IH.lbr = 0 := by decide
  have r₁ : Core.Red G.1 G.2 (T4 0) (.app Cx (nv 0)) :=
    baseFull (.red_app _ _ _ (redProjGo s) ⟨rfl,rfl⟩)
  have r₂ : Core.Red G.1 G.2 (.app Cx (nv 0)) (H2 0) := by
    have d := delta s.helper (us := []) (out := NatAddHelper.helperValue) rfl (.linsts_skip _ _ rfl rfl) (by decide) (by decide)
    exact redUnfoldE (e := .app Cx (nv 0)) (t := H2 0) (k := 2) d (by decide) rfl rfl rfl rfl
  have r₃ : Core.Red G.1 G.2 (H2 0) (H3 0) := by
    have d := delta s.matcher (us := [L]) (out := inst NatAddWitnessCases.MatchOne.matchValue) rfl matchLevels
      (by decide) (by decide)
    exact redUnfoldE (e := H2 0) (t := H3 0) (k := 4) d (by decide) rfl rfl rfl rfl
  have r₄ : Core.Red G.1 G.2 (H3 0) (H4 0) := by
    have d := delta s.cases (us := [L]) (out := inst NatAddWitnessCases.casesValue) rfl casesLevels
      (by decide) (by decide)
    exact redUnfoldE (e := H3 0) (t := H4 0) (k := 3) d (by decide) rfl rfl rfl rfl
  have r₅ : Core.Red G.1 G.2 (H4 0) (O1 0) := by
    have := iotaSucc s.recf L (m := nth (H4 0) 0) (z := nth (H4 0) 1) (s := nth (H4 0) 2) (mj := .app S (.natLit 0))
      (x := .natLit 0) (safe := .natLit 1) (ts := [nth (H4 0) 4]) rfl rfl rfl rfl rfl (by simp; rfl) (.inl rfl) (safeOne s)
    exact this
  have r₆ : Core.Red G.1 G.2 (O1 0) (O2 0) := Recursive.betaChainRow (k := 9) rfl rfl
  exact redTrans r₁ (redTrans r₂ (redTrans r₃ (redTrans r₄ (redTrans r₅ r₆ rfl rfl) rfl rfl) rfl rfl) rfl rfl) rfl rfl


/-! ## The recursive call at zero -/

def Q2 : Expr := bc 3 (apps (zeroShiftedAt L) ((spArgs IH).take 3))
def K0 : Expr := nth Q2 2
def J2 (a : Expr) : Expr := bc 3 (apps NatAddHelper.helperValue (spArgs K0 ++ [a]))
def J3 (a : Expr) : Expr := bc 5 (apps (inst NatAddWitnessCases.MatchOne.matchValue) (spArgs (J2 a)))
def J4 (a : Expr) : Expr := bc 4 (apps (inst NatAddWitnessCases.casesValue) (spArgs (J3 a)))
def J5 (a : Expr) : Expr := apps (zeroShiftedAt L) (((spArgs (J4 a)).take 3) ++ [nth (J4 a) 4])
def J6 (a : Expr) : Expr := bc 5 (J5 a)

theorem redIH (s : Slots G) : Core.Red G.1 G.2 IH Q2 := by
  have := iotaZero s.recf s.zerof L (m := nth IH 0) (z := nth IH 1) (s := nth IH 2) (mj := .natLit 0) (ts := [])
    (by decide) (by decide) (by decide) (by decide) (by simp) (.inr (NaturalLiteral.zeroLaw s.lit))
  exact redTrans this (Recursive.betaChainRow (k := 2) rfl (by decide)) (by decide) (by decide)

theorem redProjIH (s : Slots G) : Core.Red G.1 G.2 (.proj 7 0 IH) K0 := by
  apply Recursive.deriveFull
  refine .core (.reduce (.red_proj 7 0 IH Q2 K0 (.inr (redIH s)) ?_ ⟨by decide,by decide⟩))
  have hQ : Q2 = apps (.const 8 [L,L]) (spArgs Q2) := by rfl
  rw [hQ]
  exact ⟨8,2,2,0,0,[L,L],spArgs Q2,s.pprod.fields,by decide,s.pprod.parent,
    IotaWitness.spine 8 [L,L] (spArgs Q2),getOfLookup rfl,⟨rfl,⟨0,s.pprod.ind⟩,rfl,s.pprod.univs.symm⟩⟩

theorem redZeroPart (s : Slots G) : Core.Red G.1 G.2 (.app (.proj 7 0 IH) (nv 0)) (nv 0) := by
  have r₁ : Core.Red G.1 G.2 (.app (.proj 7 0 IH) (nv 0)) (.app K0 (nv 0)) :=
    baseFull (.red_app _ _ _ (redProjIH s) ⟨by decide,by decide⟩)
  have r₂ : Core.Red G.1 G.2 (.app K0 (nv 0)) (J2 (nv 0)) := by
    have d := delta s.helper (us := []) (out := NatAddHelper.helperValue) rfl (.linsts_skip _ _ rfl rfl) (by decide) (by decide)
    exact redUnfoldE (e := .app K0 (nv 0)) (t := J2 (nv 0)) (k := 2) d (by decide) rfl (by decide) rfl (by decide)
  have r₃ : Core.Red G.1 G.2 (J2 (nv 0)) (J3 (nv 0)) := by
    have d := delta s.matcher (us := [L]) (out := inst NatAddWitnessCases.MatchOne.matchValue) rfl matchLevels
      (by decide) (by decide)
    exact redUnfoldE (e := J2 (nv 0)) (t := J3 (nv 0)) (k := 4) d (by decide) rfl (by decide) rfl (by decide)
  have r₄ : Core.Red G.1 G.2 (J3 (nv 0)) (J4 (nv 0)) := by
    have d := delta s.cases (us := [L]) (out := inst NatAddWitnessCases.casesValue) rfl casesLevels
      (by decide) (by decide)
    exact redUnfoldE (e := J3 (nv 0)) (t := J4 (nv 0)) (k := 3) d (by decide) rfl (by decide) rfl (by decide)
  have r₅ : Core.Red G.1 G.2 (J4 (nv 0)) (J5 (nv 0)) := by
    have := iotaZero s.recf s.zerof L (m := nth (J4 (nv 0)) 0) (z := nth (J4 (nv 0)) 1) (s := nth (J4 (nv 0)) 2)
      (mj := Z) (ts := [nth (J4 (nv 0)) 4]) (by decide) (by decide) (by decide) (by decide) (by simp; decide) (.inl rfl)
    exact this
  have r₆ : Core.Red G.1 G.2 (J5 (nv 0)) (J6 (nv 0)) := Recursive.betaChainRow (k := 4) rfl (by decide)
  have e6 : J6 (nv 0) = nv 0 := by rfl
  rw [e6] at r₆
  exact redTrans r₁ (redTrans r₂ (redTrans r₃ (redTrans r₄ (redTrans r₅ r₆ (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)


theorem redAdd (s : Slots G) : Core.Red G.1 G.2 (Primitive.app₂ 50 (nv 0) one1) (O2 0) :=
  redTrans (step1 s 0) (redTrans (step2 (G := G) 0) (redTrans (step34 s 0) (redToS0 s) rfl (by decide)) rfl (by decide)) rfl (by decide)

theorem addOneZero (s : Slots G) :
    Core.DefEq G.1 G.2 (.app S (nv 0)) (Primitive.app₂ 50 (nv 0) one1) true := by
  have shapeLocal : Core.Shape G.1 (nv 0) := .shape_other _ _ [] (.spine_head _ (fun _ _ h => nomatch h)) trivial
  have argEq : Core.DefEq G.1 G.2 (.app (.proj 7 0 IH) (nv 0)) (nv 0) true :=
    baseFull (.defeq_red _ _ _ true true false (redZeroPart s) (fun h => nomatch h) (fun _ => rfl)
      (fun _ => shapeLocal) ⟨by decide,by decide,.inr rfl⟩)
  have heads : Core.DefEq G.1 G.2 (O2 0) (.app S (nv 0)) true := by
    have e : O2 0 = .app S (.app (.proj 7 0 IH) (nv 0)) := by rfl
    rw [e]
    refine baseFull (.defeq_app_ev S (.app (.proj 7 0 IH) (nv 0)) S (nv 0) (.app S (.app (.proj 7 0 IH) (nv 0))) (.app S (nv 0)) true true (fun h => (h rfl).elim)
      (fun _ => argEq) ?_ ⟨by decide,by decide,.inr rfl⟩)
    have hk : ∀ x, primitiveClass G.1 (.app S x) = 15 := by
      intro x; simp [primitiveClass,S,Core.Families.Example.Natural.S,s.recf.succClass]
    refine ⟨.inr ⟨rfl,?_⟩,.inr ⟨rfl,?_⟩,?_,?_⟩
    · intro h; exact h.2.1 ⟨hk _,hk _⟩
    · intro h; exact h.2.1 ⟨hk _,hk _⟩
    · intro h; rw [hk] at h; omega
    · intro h; rw [hk] at h; omega
  have forward : Core.DefEq G.1 G.2 (Primitive.app₂ 50 (nv 0) one1) (.app S (nv 0)) true :=
    baseFull (.defeq_red _ _ _ true true true (redAdd s) (fun _ => heads) (fun h => nomatch h) (fun h => nomatch h)
      ⟨by decide,by decide,.inr rfl⟩)
  exact baseFull (.defeq_symm _ _ true true forward ⟨by decide,by decide,.inr rfl⟩)

end Product

/-! ## Renaming the local -/

section Renaming
open Renaming (closed)

theorem rnApps (r : Nat → Nat) : ∀ (xs : List Expr) (v : Expr),
    reindex r (apps v xs) = apps (reindex r v) (xs.map (reindex r))
  | [], _ => rfl
  | x :: xs, v => by simp only [apps,List.foldl_cons,List.map_cons]; exact rnApps r xs (.app v x)

theorem rnSp (r : Nat → Nat) : ∀ e : Expr, spArgs (reindex r e) = (spArgs e).map (reindex r)
  | .app f a => by simp [reindex,spArgs,rnSp r f]
  | .bvar _ => rfl
  | .fvar _ _ => rfl
  | .sort _ => rfl
  | .const _ _ => rfl
  | .lam _ _ => rfl
  | .pi _ _ => rfl
  | .letE _ _ _ => rfl
  | .proj _ _ _ => rfl
  | .natLit _ => rfl
  | .strLit _ => rfl

theorem rnOpen (r : Nat → Nat) (v : Expr) (k : Nat) : ∀ e : Expr,
    reindex r (Recursive.openOne v k e) = Recursive.openOne (reindex r v) k (reindex r e)
  | .bvar i => by by_cases h : i = k <;> simp [Recursive.openOne,reindex,h]
  | .fvar _ _ => rfl
  | .sort _ => rfl
  | .const _ _ => rfl
  | .app a b => by simp [Recursive.openOne,reindex,rnOpen r v k a,rnOpen r v k b]
  | .lam a b => by simp [Recursive.openOne,reindex,rnOpen r v k a,rnOpen r v (k+1) b]
  | .pi a b => by simp [Recursive.openOne,reindex,rnOpen r v k a,rnOpen r v (k+1) b]
  | .letE t a b => by simp [Recursive.openOne,reindex,rnOpen r v k t,rnOpen r v k a,rnOpen r v (k+1) b]
  | .proj c i x => by simp [Recursive.openOne,reindex,rnOpen r v k x]
  | .natLit _ => rfl
  | .strLit _ => rfl

theorem bsApp {f x : Expr} (h : ∀ a b, f ≠ .lam a b) :
    Recursive.betaStep (.app f x) = (Recursive.betaStep f).map (fun g => .app g x) := by
  cases f <;> first | rfl | exact absurd rfl (h _ _)

theorem rnNonLam (r : Nat → Nat) {f : Expr} (h : ∀ a b, f ≠ .lam a b) : ∀ a b, reindex r f ≠ .lam a b := by
  cases f <;> simp [reindex] at * 

theorem rnBetaStep (r : Nat → Nat) : ∀ e : Expr,
    Recursive.betaStep (reindex r e) = (Recursive.betaStep e).map (reindex r)
  | .app f x => by
    by_cases hf : ∃ a b, f = .lam a b
    · obtain ⟨a,b,rfl⟩ := hf
      simp [Recursive.betaStep,reindex,rnOpen]
    · have hf' : ∀ a b, f ≠ .lam a b := fun a b h => hf ⟨a,b,h⟩
      rw [reindex,bsApp (rnNonLam r hf'),bsApp hf',rnBetaStep r f,Option.map_map,Option.map_map]
      rfl
  | .bvar _ => rfl
  | .fvar _ _ => rfl
  | .sort _ => rfl
  | .const _ _ => rfl
  | .lam _ _ => rfl
  | .pi _ _ => rfl
  | .letE _ _ _ => rfl
  | .proj _ _ _ => rfl
  | .natLit _ => rfl
  | .strLit _ => rfl

theorem rnBetaChain (r : Nat → Nat) : ∀ (k : Nat) (e : Expr),
    Recursive.betaChain k (reindex r e) = (Recursive.betaChain k e).map (reindex r)
  | 0, e => rfl
  | k+1, e => by
    simp only [Recursive.betaChain,rnBetaStep]
    cases h : Recursive.betaStep e with
    | none => rfl
    | some mid =>
      simp only [Option.map_some,Option.bind_some,Renaming.lbr]
      by_cases hc : e.lbr = 0 ∧ mid.lbr = 0
      · simp [hc,rnBetaChain r k mid]
      · simp [hc]

theorem rnBc (r : Nat → Nat) (k : Nat) (e : Expr) : bc k (reindex r e) = reindex r (bc k e) := by
  unfold bc
  rw [rnBetaChain]
  cases Recursive.betaChain k e <;> rfl

end Renaming

/-! ## Any local -/

section General
variable {G : Context}
open NaturalLiteral (shiftedRhsAt)
open NatAddGo (zeroShiftedAt RecFacts ZeroFacts)

def rn (i : Nat) (e : Expr) : Expr := reindex (fun _ => i) e

theorem lbr_rn (i : Nat) (e : Expr) : (rn i e).lbr = e.lbr := Renaming.lbr _ e

theorem rn_closed (i : Nat) {e : Expr} (h : e.fvb = 0) : rn i e = e := Renaming.closed _ e h

theorem rn_nv (i : Nat) : rn i (nv 0) = nv i := rfl

theorem redUnfoldRn (i : Nat) {c : Nat} {us : List Level} {v e0 t0 : Expr} {k : Nat}
    (d : Core.Red G.1 G.2 (.const c us) v) (hv : v.lbr = 0) (hvf : v.fvb = 0)
    (he0 : e0 = apps (.const c us) (spArgs e0)) (le0 : e0.lbr = 0)
    (hb0 : Recursive.betaChain (k+1) (apps v (spArgs e0)) = some t0) (ht0 : t0.lbr = 0) :
    Core.Red G.1 G.2 (rn i e0) (rn i t0) := by
  refine redUnfoldE (k := k) d hv ?_ (by rw [lbr_rn]; exact le0) ?_ (by rw [lbr_rn]; exact ht0)
  · unfold rn
    rw [rnSp]
    have h2 := congrArg (reindex fun _ => i) he0
    rw [rnApps] at h2
    exact h2
  · unfold rn
    rw [rnSp]
    have : apps v ((spArgs e0).map (reindex fun _ => i)) = reindex (fun _ => i) (apps v (spArgs e0)) := by
      rw [rnApps, Renaming.closed _ v hvf]
    rw [this,rnBetaChain,hb0]
    rfl

theorem redBetaRn (i : Nat) {e0 t0 : Expr} {k : Nat} (hb : Recursive.betaChain (k+1) e0 = some t0)
    (ht : t0.lbr = 0) : Core.Red G.1 G.2 (rn i e0) (rn i t0) :=
  Recursive.betaChainRow (k := k) (by unfold rn; rw [rnBetaChain,hb]; rfl) (by rw [lbr_rn]; exact ht)


theorem iotaSuccRn (f : RecFacts G) (i : Nat) (l : Level) {e0 o0 m z s mj x safe : Expr} {ts : List Expr}
    (he : e0 = apps (.const 3 [l]) ([m,z,s,mj] ++ ts)) (ho : o0 = apps (shiftedRhsAt l) ([m,z,s,x] ++ ts))
    (cm : m.lbr = 0) (cz : z.lbr = 0) (cs : s.lbr = 0) (cj : mj.lbr = 0) (cx : x.lbr = 0)
    (cts : ∀ a ∈ ts, a.lbr = 0) (hmj : mj.fvb = 0) (hx : x.fvb = 0) (hsh : (shiftedRhsAt l).fvb = 0)
    (hred : mj = .app S x ∨ Core.Red G.1 G.2 mj (.app S x))
    (hsafe : Core.Recursive.NatSafe (Core.Recursive.Full G.1 G.2) (.app S x) safe) :
    Core.Red G.1 G.2 (rn i e0) (rn i o0) := by
  subst he ho
  unfold rn
  rw [rnApps,rnApps]
  have h := iotaSucc f l (m := reindex (fun _ => i) m) (z := reindex (fun _ => i) z) (s := reindex (fun _ => i) s)
    (mj := mj) (x := x) (safe := safe) (ts := ts.map (reindex fun _ => i))
    (by rw [Renaming.lbr]; exact cm) (by rw [Renaming.lbr]; exact cz) (by rw [Renaming.lbr]; exact cs) cj cx
    (by intro a ha; simp only [List.mem_map] at ha; obtain ⟨b,hb,rfl⟩ := ha; rw [Renaming.lbr]; exact cts b hb)
    hred hsafe
  have e1 : reindex (fun _ => i) mj = mj := Renaming.closed _ mj hmj
  have e2 : reindex (fun _ => i) x = x := Renaming.closed _ x hx
  have e3 : reindex (fun _ => i) (shiftedRhsAt l) = shiftedRhsAt l := Renaming.closed _ _ hsh
  simp only [List.map_cons,List.map_nil,List.map_append,e1,e2,e3,List.cons_append,List.nil_append]
  simpa [reindex] using h

theorem iotaZeroRn (f : RecFacts G) (zf : ZeroFacts G) (i : Nat) (l : Level) {e0 o0 m z s mj : Expr} {ts : List Expr}
    (he : e0 = apps (.const 3 [l]) ([m,z,s,mj] ++ ts)) (ho : o0 = apps (zeroShiftedAt l) ([m,z,s] ++ ts))
    (cm : m.lbr = 0) (cz : z.lbr = 0) (cs : s.lbr = 0) (cj : mj.lbr = 0)
    (cts : ∀ a ∈ ts, a.lbr = 0) (hmj : mj.fvb = 0) (hsh : (zeroShiftedAt l).fvb = 0)
    (hred : mj = Z ∨ Core.Red G.1 G.2 mj Z) :
    Core.Red G.1 G.2 (rn i e0) (rn i o0) := by
  subst he ho
  unfold rn
  rw [rnApps,rnApps]
  have h := iotaZero f zf l (m := reindex (fun _ => i) m) (z := reindex (fun _ => i) z) (s := reindex (fun _ => i) s)
    (mj := mj) (ts := ts.map (reindex fun _ => i))
    (by rw [Renaming.lbr]; exact cm) (by rw [Renaming.lbr]; exact cz) (by rw [Renaming.lbr]; exact cs) cj
    (by intro a ha; simp only [List.mem_map] at ha; obtain ⟨b,hb,rfl⟩ := ha; rw [Renaming.lbr]; exact cts b hb)
    hred
  have e1 : reindex (fun _ => i) mj = mj := Renaming.closed _ mj hmj
  have e3 : reindex (fun _ => i) (zeroShiftedAt l) = zeroShiftedAt l := Renaming.closed _ _ hsh
  simp only [List.map_cons,List.map_nil,List.map_append,e1,e3,List.cons_append,List.nil_append]
  simpa [reindex] using h


theorem eT4 (i : Nat) : T4 i = rn i (T4 0) := by
  have : rn i Xgo = Xgo := rn_closed i (by decide)
  simp only [T4,rn,reindex] at this ⊢
  rw [this]; rfl

theorem eCx (i : Nat) : Expr.app Cx (nv i) = rn i (.app Cx (nv 0)) := by
  have : rn i Cx = Cx := rn_closed i (by decide)
  simp only [rn,reindex] at this ⊢
  rw [this]; rfl

theorem eO2 (i : Nat) : rn i (O2 0) = .app S (.app (.proj 7 0 IH) (nv i)) := by
  have h : O2 0 = .app S (.app (.proj 7 0 IH) (nv 0)) := by rfl
  have : rn i IH = IH := rn_closed i (by decide)
  rw [h]
  simp only [rn,reindex] at this ⊢
  rw [this]; rfl

theorem redToSGen (s : Slots G) (i : Nat) : Core.Red G.1 G.2 (T4 i) (rn i (O2 0)) := by
  have r₁ : Core.Red G.1 G.2 (T4 i) (.app Cx (nv i)) :=
    baseFull (.red_app _ _ _ (redProjGo s) ⟨rfl,rfl⟩)
  have r₂ : Core.Red G.1 G.2 (rn i (.app Cx (nv 0))) (rn i (H2 0)) := by
    have d := delta s.helper (us := []) (out := NatAddHelper.helperValue) rfl (.linsts_skip _ _ rfl rfl) (by decide) (by decide)
    exact redUnfoldRn i (k := 2) d (by decide) (by decide) rfl (by decide) rfl (by decide)
  have r₃ : Core.Red G.1 G.2 (rn i (H2 0)) (rn i (H3 0)) := by
    have d := delta s.matcher (us := [L]) (out := inst NatAddWitnessCases.MatchOne.matchValue) rfl matchLevels
      (by decide) (by decide)
    exact redUnfoldRn i (k := 4) d (by decide) (by decide) rfl (by decide) rfl (by decide)
  have r₄ : Core.Red G.1 G.2 (rn i (H3 0)) (rn i (H4 0)) := by
    have d := delta s.cases (us := [L]) (out := inst NatAddWitnessCases.casesValue) rfl casesLevels
      (by decide) (by decide)
    exact redUnfoldRn i (k := 3) d (by decide) (by decide) rfl (by decide) rfl (by decide)
  have r₅ : Core.Red G.1 G.2 (rn i (H4 0)) (rn i (O1 0)) :=
    iotaSuccRn s.recf i L (m := nth (H4 0) 0) (z := nth (H4 0) 1) (s := nth (H4 0) 2) (mj := .app S (.natLit 0))
      (x := .natLit 0) (safe := .natLit 1) (ts := [nth (H4 0) 4]) rfl rfl (by decide) (by decide) (by decide)
      (by decide) (by decide) (by simp; decide) (by decide) (by decide) (by decide) (.inl rfl) (safeOne s)
  have r₆ : Core.Red G.1 G.2 (rn i (O1 0)) (rn i (O2 0)) := redBetaRn i (k := 9) rfl (by decide)
  rw [eCx] at r₁
  have c : ∀ e : Expr, e.lbr = 0 → (rn i e).lbr = 0 := fun e h => by rw [lbr_rn]; exact h
  refine redTrans r₁ (redTrans r₂ (redTrans r₃ (redTrans r₄ (redTrans r₅ r₆ (c _ (by decide)) (c _ (by decide)))
    (c _ (by decide)) (c _ (by decide))) (c _ (by decide)) (c _ (by decide))) (c _ (by decide)) (c _ (by decide))) rfl (c _ (by decide))

end General

end VLean.TermAdmission.NatAddOne
