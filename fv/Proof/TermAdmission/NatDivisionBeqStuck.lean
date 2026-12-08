/- `Nat.beq` at a stuck local application: `Nat.beq (f a) m` reduces to a stuck projection, so the
   `Bool.rec` over it is normal. Used by the exported `noConfusion_of_Nat`, whose locals are
   `α : Sort u`, `f : α → Nat`, `a b : α` at indices 0 to 3. -/
import Proof.TermAdmission.NatDivisionBeqSucc

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 4000000
namespace VLean.TermAdmission.NatBeqStuck
open Core Core.Admission Core.Families CoreSoundness
open Core.Recursive (baseFull)
open Core.Families.Example
open Core.Families.Example.Natural (N Z S L U)
open Core.Families.Example (appInfer)
open VLean.TermAdmission.NatBeqSucc (Slots mot f25 beqV Xgo Mc)
open NatAddOne (inst bc spArgs nth Plain delta redUnfold redTrans)
open NatAddOne (brecLevels goLevels)
open CoreSoundness.IotaWitness (spine)

def alpha : Expr := .fvar 0 (.sort (.param 0))
def fv : Expr := .fvar 1 (.pi alpha N)
def av : Expr := .fvar 2 alpha
def bv : Expr := .fvar 3 alpha
def fa : Expr := .app fv av
def fb : Expr := .app fv bv

def T2' (x y : Expr) : Expr := apps (.const 14 [L]) [mot,x,f25,y]
def T4' (x y : Expr) : Expr := .app (.proj 7 0 (Xgo x)) y
def Xv' (x : Expr) : Expr := apps (inst NatAddGo.goValue) [mot,x,f25]
def IH' (x : Expr) : Expr := NatAddOne.bc 3 (Xv' x)

variable {G : Context}

theorem stuckFa : Core.Recursive.Stuck (Core.Recursive.Full G.1 G.2) fa true :=
  baseFull (.stuck_fvar fa (.pi alpha N) 1 [av] (by decide) (.spine_app _ _ _ [] (.spine_head _ (fun _ _ h => nomatch h))))

theorem inferFa : Core.Infer G.1 G.2 fa N := by
  have hf : Core.Infer G.1 G.2 fv (.pi alpha N) := baseFull (.infer_fvar _ _ ⟨rfl,rfl⟩)
  exact appInfer (Γ := G) (A := alpha) (B := N) hf (by decide) (by decide) ⟨by decide,by decide⟩

theorem inferFb : Core.Infer G.1 G.2 fb N := by
  have hf : Core.Infer G.1 G.2 fv (.pi alpha N) := baseFull (.infer_fvar _ _ ⟨rfl,rfl⟩)
  exact appInfer (Γ := G) (A := alpha) (B := N) hf (by decide) (by decide) ⟨by decide,by decide⟩

theorem redGo (s : Slots G) : Core.Red G.1 G.2 (Xgo fa) (IH' fa) := by
  have d := delta s.go (us := [L]) (out := inst NatAddGo.goValue) rfl goLevels (by decide) (by decide)
  exact redUnfold (k := 2) d (by decide) (by closedArgs3) rfl (by decide)

theorem stuckIH (s : Slots G) : Core.Recursive.Stuck (Core.Recursive.Full G.1 G.2) (IH' fa) true := by
  apply Recursive.deriveFull
  apply Recursive.FullRow.guard
  refine ⟨.many,.stuck_rec _ fa fa N 3 0 0 0 2 1
    ⟨by decide,[L],spArgs (IH' fa),(spArgs (IH' fa)).take 3,[],[],0,spine 3 [L] (spArgs (IH' fa)),s.recf.kindRec,
      s.recf.privRec,s.recf.recData,rfl,.inl rfl⟩
    stuckFa ⟨N,[],[],inferFa,.inl rfl,spine 0 [] [],s.fam.isInd,s.fam.priv,s.fam.indData⟩ (by decide)⟩

theorem lhsRed_a (s : Slots G) : Core.Red G.1 G.2 (Primitive.app₂ 26 fa fa) (T4' fa fa) := by
  have r₁ : Core.Red G.1 G.2 (Primitive.app₂ 26 fa fa) (.app (.app beqV fa) fa) :=
    baseFull (.red_delta_nat_left 26 0 beqV NatBeqPoint.beqType fa fa fa true
      (by rw [s.beqClass]; decide) (by rw [s.beqClass]; decide) s.beqValue s.beqType (.linsts_skip _ _ rfl rfl)
      false (fun h => nomatch h) (fun _ => rfl) stuckFa ⟨by decide,by decide⟩)
  have r₂ : Core.Red G.1 G.2 (.app (.app beqV fa) fa) (T2' fa fa) :=
    Recursive.betaChainRow (k := 1) rfl rfl
  have d := delta s.brec (us := [L]) (out := inst NatAddBrecOn.brecVal) rfl brecLevels (by decide) (by decide)
  have r₃ : Core.Red G.1 G.2 (T2' fa fa) (T4' fa fa) :=
    redUnfold (k := 2) d (by decide) (by closedArgs) rfl rfl
  exact redTrans r₁ (redTrans r₂ r₃ (by decide) (by decide)) (by decide) (by decide)

theorem stuckT4_a (s : Slots G) : Core.Recursive.Stuck (Core.Recursive.Full G.1 G.2) (T4' fa fa) true :=
  baseFull (.stuck_proj (T4' fa fa) (Xgo fa) (IH' fa) 7 0 [fa] (by decide)
    (.spine_app _ _ _ [] (.spine_head _ (fun _ _ h => nomatch h))) true (fun _ => redGo s) (fun h => nomatch h) (stuckIH s))

theorem stuckMc_a (s : Slots G) : Core.Recursive.Stuck (Core.Recursive.Full G.1 G.2) (Mc fa fa) true :=
  NatBeqSucc.stuckMc s (NatBeqSucc.inferBeq s inferFa inferFa rfl rfl) (lhsRed_a s) (stuckT4_a s) (by decide)

theorem normalMc_a (s : Slots G) : Core.Recursive.Normal (Core.Recursive.Full G.1 G.2) (Mc fa fa) 2 :=
  baseFull (.normal_stuck _ 2 true (.inr rfl) (stuckMc_a s))

theorem lhsRed_b (s : Slots G) : Core.Red G.1 G.2 (Primitive.app₂ 26 fa fb) (T4' fa fb) := by
  have r₁ : Core.Red G.1 G.2 (Primitive.app₂ 26 fa fb) (.app (.app beqV fa) fb) :=
    baseFull (.red_delta_nat_left 26 0 beqV NatBeqPoint.beqType fa fb fa true
      (by rw [s.beqClass]; decide) (by rw [s.beqClass]; decide) s.beqValue s.beqType (.linsts_skip _ _ rfl rfl)
      false (fun h => nomatch h) (fun _ => rfl) stuckFa ⟨by decide,by decide⟩)
  have r₂ : Core.Red G.1 G.2 (.app (.app beqV fa) fb) (T2' fa fb) :=
    Recursive.betaChainRow (k := 1) rfl rfl
  have d := delta s.brec (us := [L]) (out := inst NatAddBrecOn.brecVal) rfl brecLevels (by decide) (by decide)
  have r₃ : Core.Red G.1 G.2 (T2' fa fb) (T4' fa fb) :=
    redUnfold (k := 2) d (by decide) (by closedArgs) rfl rfl
  exact redTrans r₁ (redTrans r₂ r₃ (by decide) (by decide)) (by decide) (by decide)

theorem stuckT4_b (s : Slots G) : Core.Recursive.Stuck (Core.Recursive.Full G.1 G.2) (T4' fa fb) true :=
  baseFull (.stuck_proj (T4' fa fb) (Xgo fa) (IH' fa) 7 0 [fb] (by decide)
    (.spine_app _ _ _ [] (.spine_head _ (fun _ _ h => nomatch h))) true (fun _ => redGo s) (fun h => nomatch h) (stuckIH s))

theorem stuckMc_b (s : Slots G) : Core.Recursive.Stuck (Core.Recursive.Full G.1 G.2) (Mc fa fb) true :=
  NatBeqSucc.stuckMc s (NatBeqSucc.inferBeq s inferFa inferFb rfl rfl) (lhsRed_b s) (stuckT4_b s) (by decide)

theorem normalMc_b (s : Slots G) : Core.Recursive.Normal (Core.Recursive.Full G.1 G.2) (Mc fa fb) 2 :=
  baseFull (.normal_stuck _ 2 true (.inr rfl) (stuckMc_b s))

end VLean.TermAdmission.NatBeqStuck
