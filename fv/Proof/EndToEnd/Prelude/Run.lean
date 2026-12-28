import Proof.EndToEnd.Prelude.Blocks1
import Proof.EndToEnd.Prelude.Blocks2
import Proof.EndToEnd.Prelude.Blocks3
import Proof.EndToEnd.Prelude.Blocks4
import Proof.EndToEnd.Prelude.Values1
import Proof.EndToEnd.Prelude.Values2
import Proof.EndToEnd.Prelude.Values3
import Proof.EndToEnd.Prelude.Values4
import Proof.EndToEnd.Prelude.Facts.Div
import Proof.EndToEnd.Prelude.Facts.Mod2
import Proof.EndToEnd.Prelude.Facts.Gcd
import Proof.EndToEnd.Prelude.Facts.Land4
import Proof.EndToEnd.Prelude.Facts.Lor5
import Proof.EndToEnd.Prelude.Facts.Xor5
import Proof.EndToEnd.Prelude.Facts.ShiftRight
import Proof.TermAdmission.StringCertificatePrelude

/-! The steps joined. The specification accepts the certificate's 449
declarations in order, so the environment they install has a model. -/

set_option autoImplicit false
namespace VLean.EndToEnd.Prelude
open ConLeche ConLeche.Model VLean.TermAdmission

/-- The environments and declarations of an accepted run, step by step. -/
inductive Run : List Declaration → Env → Env → Prop where
  | nil (env : Env) : Run [] env env
  | cons {d : Declaration} {ds : List Declaration} {env next last : Env}
      (step : Step env d next) (rest : Run ds next last) : Run (d :: ds) env last

theorem Run.fold {ds : List Declaration} {env last : Env} (run : Run ds env last) :
    ds.foldlM (checkDecl .verified (pureOps .verified) pins) env = .ok last := by
  induction run with
  | nil => rfl
  | cons step _ ih =>
    unfold Step at step
    rw [List.foldlM_cons, step]
    exact ih

open Lean Elab Term in
/-- The run through all declarations, `step_0` to the last. -/
elab "stream_run%" : term => do
  let n := stream.length
  let mut e := mkApp (mkConst ``Run.nil) (mkConst (Stream.nameAt "env" n))
  for k in [0:n] do
    let i := n - 1 - k
    e ← Meta.mkAppM ``Run.cons #[mkConst (Stream.nameAt "step" i), e]
  return e

set_option maxRecDepth 100000 in
theorem stream_run : Run stream Env.empty StringCertificate.environment := stream_run%

/-- The specification's checker accepts the certificate. -/
theorem stream_accepted :
    checkDeclsPure .verified (pureOps .verified) pins stream = .ok StringCertificate.environment :=
  stream_run.fold

theorem modeled (V : Type _) [SetTheory V] : ∃ m : EnvModel V StringCertificate.environment, LfpCover m [] :=
  (checkDeclsPure_inv (indTier (V := V)) stream_accepted).model

end VLean.EndToEnd.Prelude
