import Proof.K.Nested.Infer.Rows
import Proof.K.Nested.Compare
import Proof.K.Nested.View.Block

/-! One representation of the five stage bundles
(`docs/nested-public/contract.md` §0, "Bundles").

The certificate reads its judgments at a `StageBundle`. The inference and
the comparison families each have a record of their own for the same data.
Both records are obtained here from one stage bundle, and agree on names,
stage, formals and view. The five bundles of the certificate are then
selected by the bundle index `b`, and related to the stage and
parameter-list codes that the normalization and view buses carry. -/

set_option autoImplicit false
namespace VLean.K.Nested.Typing
open Swirl Core Core.Families Core.Families.Nested Core.Families.Nested.PublicCheck
open CoreSoundness (Names)

/-! ### The two records -/

/-- The inference family's record of a stage bundle. -/
abbrev inferenceBundle (source : Environment) (large : Bool) (S : StageBundle) : Infer.Bundle :=
  ⟨source, S.stage, S.formals, S.view, large⟩

/-- The comparison family's record of the same stage bundle. -/
abbrev comparisonBundle (source : Environment) (large : Bool) (S : StageBundle) : Compare.Bundle :=
  Compare.certificateBundle source S.stage S.formals S.view large

/-- The names of the certificate's common level representation. -/
def levelNames (large : Bool) : Names :=
  { indexNames with
    levelParam := fun i => if large && i == 0 then motiveName else indexNames.levelParam (i - large.toNat) }

theorem inference_names (source : Environment) (large : Bool) (S : StageBundle) :
    (inferenceBundle source large S).names = levelNames large := rfl

theorem comparison_names (source : Environment) (large : Bool) (S : StageBundle) :
    (comparisonBundle source large S).names = levelNames large := rfl

theorem psCode_eq (b : F) : Infer.psCode b = Compare.psCode b := rfl

theorem stageCode_eq (b : F) : Infer.stageCode b = Compare.stageCode b := rfl

theorem stageCode_low {b : F} (low : b.val ≤ 2) :
    (Compare.stageCode b).val = b.val ∧ Compare.psCode b = 0 := by
  have code : Compare.psCode b = 0 := by simp [Compare.psCode, low]
  exact ⟨by rw [Compare.stageCode, code]; congr 1; grind, code⟩

theorem stageCode_high {b : F} (high : 3 ≤ b.val) :
    (Compare.stageCode b).val + 1 = b.val ∧ Compare.psCode b = 1 := by
  have code : Compare.psCode b = 1 := by simp [Compare.psCode, show ¬ b.val ≤ 2 by omega]
  refine ⟨?_, code⟩
  rw [Compare.stageCode, code, Fin.val_sub]
  have := b.isLt
  change (2013265921 - 1 + b.val) % 2013265921 + 1 = b.val
  omega

/-! ### The five bundles -/

variable {before : Context} {groups : List SourceGroup}

/-- The stage bundle selected by a bundle index. -/
def bundleAt (roles : Roles) (src : Sources before groups) (p : PublicBlock) (w : RelaxedWitness) :
    Nat → StageBundle
  | 0 => beforeBundle src p
  | 1 => formerBundle roles src p
  | 2 => ctorRowBundle roles src p
  | 3 => ctorRecBundle roles src p
  | _ => rulesBundle roles src p w

/-- The universe names selected by a parameter-list code. -/
def codeFormals (p : PublicBlock) (ps : F) : List ConLeche.Name :=
  if ps = 0 then formals p.original.numUniverses else recursorFormals p.original

/-- A bundle index and its two codes select the same stage, names and view. -/
theorem bundleAt_codes (roles : Roles) (src : Sources before groups) (p : PublicBlock)
    (w : RelaxedWitness) (b : F) :
    bundleAt roles src p w b.val =
      ⟨View.stageContext before p roles (Compare.stageCode b).val, codeFormals p (Compare.psCode b),
        View.introView src p w (Compare.stageCode b).val⟩ := by
  rcases Nat.lt_or_ge 2 b.val with high | low
  · obtain ⟨stage, code⟩ := stageCode_high high
    rw [code]
    obtain ⟨n, hn⟩ : ∃ n, b.val = n + 3 := ⟨b.val - 3, by omega⟩
    have same : (Compare.stageCode b).val = n + 2 := by omega
    rw [same, hn]
    cases n <;> rfl
  · obtain ⟨stage, code⟩ := stageCode_low low
    rw [code, stage]
    have cases : b.val = 0 ∨ b.val = 1 ∨ b.val = 2 := by omega
    rcases cases with h | h | h <;> rw [h] <;> rfl

theorem bundleAt_stage (roles : Roles) (src : Sources before groups) (p : PublicBlock)
    (w : RelaxedWitness) (b : F) :
    (bundleAt roles src p w b.val).stage =
      View.stageContext before p roles (Compare.stageCode b).val := by
  rw [bundleAt_codes]

theorem bundleAt_formals (roles : Roles) (src : Sources before groups) (p : PublicBlock)
    (w : RelaxedWitness) (b : F) :
    (bundleAt roles src p w b.val).formals = codeFormals p (Compare.psCode b) := by
  rw [bundleAt_codes]

theorem bundleAt_view (roles : Roles) (src : Sources before groups) (p : PublicBlock)
    (w : RelaxedWitness) (b : F) :
    (bundleAt roles src p w b.val).view = View.introView src p w (Compare.stageCode b).val := by
  rw [bundleAt_codes]

end VLean.K.Nested.Typing
