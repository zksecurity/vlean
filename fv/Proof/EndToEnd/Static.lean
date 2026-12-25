import Proof.EndToEnd.ScheduledHistory
import Proof.EndToEnd.Selection.Support
import Lean.Elab.Tactic

/-! The static checks for the production kernel, with a proof of exactly
what a successful run establishes. They depend on the verification key
alone, before a permutation, prover or claim has been chosen. -/

set_option autoImplicit false
namespace VLean.EndToEnd
open Swirl (OracleCircuit)
open K.Generated (decodeCheckedKernel candidateSlots)

structure StaticChecks (key : OracleCircuit) : Prop where
  admission : AdmissionChecks key
  support : Selection.SupportChecks key

namespace StaticChecks

/-- A Boolean test with its interpretation. -/
private structure Test (p : Prop) where
  ok : Bool
  sound : ok = true → p

private def known {p : Prop} (proof : p) : Test p := ⟨true, fun _ => proof⟩
private def atom (b : Bool) : Test (b = true) := ⟨b, id⟩
private def combine {p q : Prop} (f : Test (p → q)) (x : Test p) : Test q :=
  ⟨f.ok && x.ok, fun pass =>
    let both := Bool.and_eq_true_iff.mp pass
    f.sound both.1 (x.sound both.2)⟩

/- Apply the introduction rule for each record to the tests for its
fields. A leaf must be a Boolean equality or the supplied decoding
equation. The result is a term built from known, atom and combine.
In particular, extending a record also extends its executable check. -/
open Lean Meta in
private def assemble (decoded : Lean.Expr) (goal : Lean.Expr) : MetaM Lean.Expr := do
  let done ← inferType decoded
  let rec build (fuel : Nat) (p : Lean.Expr) : MetaM Lean.Expr := do
    match fuel with
    | 0 => throwError "cyclic or excessively deep static check at {p}"
    | fuel + 1 =>
      if p == done then return mkApp2 (mkConst ``known) p decoded
      if p.isAppOfArity ``Eq 3 then
        unless p.appArg!.isConstOf ``Bool.true do throwError "unexpected check {p}"
        return mkApp (mkConst ``atom) p.appFn!.appArg!
      let .const name _ := p.getAppFn | throwError "expected a record at {p}"
      let .inductInfo info ← getConstInfo name | throwError "expected a record at {p}"
      let [ctor] := info.ctors | throwError "expected one constructor at {p}"
      let intro := mkAppN (mkConst ctor) p.getAppArgs
      let mut ty ← inferType intro
      let mut test := mkApp2 (mkConst ``known) ty intro
      for _ in [:ty.getForallArity] do
        let .forallE _ arg body _ := ty | throwError "expected a field at {ty}"
        if body.hasLooseBVars then throwError "dependent field of {p}"
        test := mkApp4 (mkConst ``combine) arg body test (← build fuel arg)
        ty := body
      return test
  build 32 goal

open Lean Elab Tactic in
local elab "assembleChecks " decoded:ident : tactic => withMainContext do
  let goal ← getMainGoal
  let p ← goal.getType
  let proof ← assemble (← Meta.getFVarFromUserName decoded.getId) p.appArg!
  goal.assign proof
  replaceMainGoal []

set_option maxHeartbeats 2000000 in
private def validate (key : OracleCircuit) (decoded : decodeCheckedKernel candidateSlots = some key) :
    Test (StaticChecks key) := by
  assembleChecks decoded

/-- Keep the case split separate from the decoder. This lets the kernel
rewrite by the decoding theorem without evaluating the export a second time. -/
private def loadFrom (candidate : Option OracleCircuit)
    (check : ∀ key, candidate = some key → Test (StaticChecks key)) :
    Option { key // StaticChecks key } :=
  match (generalizing := false) decoded : candidate with
  | none => none
  | some key =>
    let checks := check key decoded
    if ok : checks.ok then some ⟨key, checks.sound ok⟩ else none

private theorem loadFrom_ok {candidate : Option OracleCircuit}
    (check : ∀ key, candidate = some key → Test (StaticChecks key)) {key : OracleCircuit}
    (decoded : candidate = some key) (ok : (check key decoded).ok = true) :
    (loadFrom candidate check).isSome = true := by
  subst candidate
  simp only [loadFrom, ok, ↓reduceDIte, Option.isSome_some]

/-- Decode the production export once, then run all static checks on that key.
The result carries a kernel proof for each field of both inventories. -/
def load : Option { key // StaticChecks key } :=
  loadFrom (decodeCheckedKernel candidateSlots) validate

theorem load_isSome {key : OracleCircuit}
    (decoded : decodeCheckedKernel candidateSlots = some key)
    (ok : (validate key decoded).ok = true) : load.isSome = true :=
  loadFrom_ok validate decoded ok

end StaticChecks
end VLean.EndToEnd
