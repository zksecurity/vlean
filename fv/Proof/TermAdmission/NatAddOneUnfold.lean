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
open Core.Families.Example.Natural (N Z S L U)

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

end VLean.TermAdmission.NatAddOne
