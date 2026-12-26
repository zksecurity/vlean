import Proof.EndToEnd.Solution
import Proof.EndToEnd.QueryBound
import Proof.EndToEnd.Static.Decoded
import Proof.EndToEnd.Static.Checks.Part12
import Proof.EndToEnd.Static.Checks.Part13
import Proof.EndToEnd.Static.Checks.Part14
import Batteries.Tactic.OpenPrivate

/-! The static checks accept the production key. So the soundness theorem
needs no premise about a successful check.

The numbered files prove consecutive ranges of the distinct checks in the
order of the two records. They form three import chains to limit the number
of memory-intensive kernel evaluations that Lake can start at once. -/

set_option autoImplicit false

namespace VLean.EndToEnd
namespace StaticChecks
open private Test atom combine known validate Test.ok from Proof.EndToEnd.Static

private theorem combine_ok {p q : Prop} {f : Test (p → q)} {x : Test p}
    (hf : Test.ok f = true) (hx : Test.ok x = true) :
    Test.ok (combine f x) = true := and_true hf hx

private theorem known_ok {p : Prop} (proof : p) : Test.ok (known proof) = true := rfl
private theorem atom_ok {b : Bool} (h : b = true) : Test.ok (atom b) = true := h

open Lean Meta Elab Certify K.Load.Quotation in
/-- Follow the tree of tests that `validate` builds, with the theorem about
each check at its leaf. -/
local elab "combine_checks" : term => do
  let key := mkConst ``K.Loaded.key
  let mut checked : Std.HashMap Lean.Expr Lean.Expr := {}
  for (e, i) in (← leaves (mkApp (mkConst ``StaticChecks) key)).zipIdx do
    checked := checked.insert e (mkConst (checkName i))
  let rec go (fuel : Nat) (t : Lean.Expr) : MetaM Lean.Expr := do
    let fuel + 1 := fuel | throwError "static check nesting exceeds the limit"
    let p := t.getAppArgs[0]!
    if t.isAppOf ``known then return mkApp2 (mkConst ``known_ok) p t.appArg!
    if t.isAppOf ``atom then
      let some h := checked[p]? | throwError "no theorem for{indentExpr p}"
      return mkApp2 (mkConst ``atom_ok) p h
    if t.isAppOf ``combine then
      let #[arg, q, f, x] := t.getAppArgs | throwError "expected two tests{indentExpr t}"
      return mkApp6 (mkConst ``combine_ok) arg q f x (← go fuel f) (← go fuel x)
    throwError "expected a test{indentExpr t}"
  let some t ← unfoldDefinition? (mkApp2 (mkConst ``validate) key (mkConst ``Checked.decoded))
    | throwError "expected the tree of tests"
  go 256 t.headBeta

set_option maxRecDepth 100000 in
private theorem ok : Test.ok (validate K.Loaded.key Checked.decoded) = true := combine_checks

/-- The production key decodes and passes all static checks. -/
theorem validated : load.isSome = true := load_isSome Checked.decoded ok

end StaticChecks

universe u

/-- The tighter sum bound for the exported system, at every distinct pair budget. -/
theorem production_sound_sum : ∃ sys, production = some sys ∧ Soundness.{u} sys :=
  production_of_validated.{u} StaticChecks.validated

open scoped ENNReal

/-- 124-bit linear soundness after extraction, for every finite witness tree. -/
theorem production_sound :
    ∃ sys, production = some sys ∧
      ∀ (V : Type u) [ConLeche.SetTheory V] (a : Prover) (q : Nat),
        letI : MeasurableSpace (Option Claim) := ⊤
        𝒟[game sys a q] {result | ∃ c, result = some c ∧ ¬ HasModel V c} ≤ (q : ℝ≥0∞) / 2 ^ 124 := by
  obtain ⟨sys, loaded, sound⟩ := production_sound_sum.{u}
  exact ⟨sys, loaded, fun V _ a q => (sound V a q).trans (errorBound_linear q)⟩

end VLean.EndToEnd

#print axioms VLean.EndToEnd.StaticChecks.validated
#print axioms VLean.EndToEnd.production_sound
#print axioms VLean.EndToEnd.production_sound_sum
