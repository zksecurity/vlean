/- The accepted stream determines its records. Quote that stream's
installed data for efficient proof-side lookups, and check the quotation
against the pure installation fold. -/
import Proof.ArithmeticCertificate.Accepted
import Proof.TermAdmission.NatShiftLeftPrelude
import Proof.TermAdmission.ArithmeticClassReplay
import ConLeche.Verify.Cached.MainC

set_option autoImplicit false
namespace VLean.TermAdmission.CertificatePrelude
open ConLeche ConLeche.Model

open Lean in
elab "certificateEnvironment%" : term =>
  return Lean.toExpr (streamEnv ArithmeticCertificateData.declarations.toList)

set_option maxRecDepth 100000 in
def environment : Env := certificateEnvironment%

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem environmentStructure :
    let installed := streamEnv ArithmeticCertificateData.declarations.toList
    installed.consts = environment.consts ∧ installed.tables = environment.tables := by
  decide

private theorem environment_eq : streamEnv ArithmeticCertificateData.declarations.toList = environment := by
  obtain ⟨cs,ts⟩ := environmentStructure
  cases h : streamEnv ArithmeticCertificateData.declarations.toList with
  | mk c t =>
    rw [h] at cs ts
    cases he : environment with
    | mk ec et =>
      rw [he] at cs ts
      cases cs
      cases ts
      rfl

/-- Acceptance alone determines the installed environment, without an
expected environment in the public hypothesis. -/
theorem acceptedEnvironment (checked : ArithmeticCertificate.Accepted) :
    ArithmeticCertificate.run = .ok environment := by
  unfold ArithmeticCertificate.Accepted at checked
  cases h : ArithmeticCertificate.run with
  | error err => simp [h,Except.isOk,Except.toBool] at checked
  | ok e =>
    have reads := Cached.checkDecls_env (justify := none)
      (show Cached.checkDeclsWith .verified [ArithmeticCertificateData.pin] 4096
        ArithmeticCertificateData.declarations none = .ok e from h)
    change e = streamEnv ArithmeticCertificateData.declarations.toList at reads
    rw [reads,environment_eq]

theorem modeled (V : Type _) [SetTheory V] (accepted : ArithmeticCertificate.Accepted) :
    ∃ m : EnvModel V environment, LfpCover m [] :=
  (Cached.checkDecls_inv (pins := [ArithmeticCertificateData.pin])
    (ds := ArithmeticCertificateData.declarations) (maxNatSize := 4096)
    (acceptedEnvironment accepted)).model

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem authenticated : pointRecordsOK environment = true := by decide

set_option maxRecDepth 100000 in
private theorem copied : NatShiftLeftPrelude.environment.consts.all (fun ci =>
    environment.find? ci.name == some ci &&
    environment.findTable? ci.name == NatShiftLeftPrelude.environment.findTable? ci.name) = true := by decide

theorem keepsShift : Keeps NatShiftLeftPrelude.environment environment ∧
    KeepsTables NatShiftLeftPrelude.environment environment := by
  have data {k : Name} {ci : ConstantInfo} (found : NatShiftLeftPrelude.environment.find? k = some ci) :=
    Env.find?_name found ▸ List.all_eq_true.mp copied ci (Env.find?_mem found)
  constructor
  · intro k ci found
    exact beq_iff_eq.mp (Bool.and_eq_true_iff.mp (data found)).1
  · intro k hit
    obtain ⟨ci,found⟩ := Option.isSome_iff_exists.mp hit
    exact beq_iff_eq.mp (Bool.and_eq_true_iff.mp (data found)).2

theorem classReads (pin : ArithmeticClassPin) (arithmetic : pin ≠ .hpow) :
    pin.Reads environment := by
  cases pin <;> first | contradiction | exact ArithmeticClassPin.reads_of_OK (by decide)

end VLean.TermAdmission.CertificatePrelude
