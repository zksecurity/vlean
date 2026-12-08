/- The pure installation fold determines the environment on acceptance.
Only this proof module quotes the installed records and projection tables. -/
import Spec.StringCertificate.Accepted
import Proof.TermAdmission.CertificatePrelude

set_option autoImplicit false
namespace VLean.TermAdmission.StringCertificate
open ConLeche ConLeche.Model

open Lean in
elab "stringCertificateEnvironment%" : term =>
  return Lean.toExpr (streamEnv
    (ArithmeticCertificateData.declarations ++ StringCertificateData.declarations).toList)

set_option maxRecDepth 100000 in
def environment : Env := stringCertificateEnvironment%

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem environmentStructure :
    let installed := streamEnv (ArithmeticCertificateData.declarations ++ StringCertificateData.declarations).toList
    installed.consts = environment.consts ∧ installed.tables = environment.tables := by
  decide

private theorem environment_eq :
    streamEnv (ArithmeticCertificateData.declarations ++ StringCertificateData.declarations).toList = environment := by
  obtain ⟨cs,ts⟩ := environmentStructure
  cases h : streamEnv (ArithmeticCertificateData.declarations ++ StringCertificateData.declarations).toList with
  | mk c t =>
    rw [h] at cs ts
    cases he : environment with
    | mk ec et =>
      rw [he] at cs ts
      cases cs
      cases ts
      rfl

theorem acceptedEnvironment (checked : Accepted) : run = .ok environment := by
  unfold Accepted at checked
  cases h : run with
  | error err => simp [h,Except.isOk,Except.toBool] at checked
  | ok e =>
    have reads := Cached.checkDecls_env (justify := none)
      (show Cached.checkDeclsWith .verified [ArithmeticCertificateData.pin] 4096
        (ArithmeticCertificateData.declarations ++ StringCertificateData.declarations) none = .ok e from h)
    change e = streamEnv (ArithmeticCertificateData.declarations ++ StringCertificateData.declarations).toList at reads
    rw [reads,environment_eq]

theorem modeled (V : Type _) [SetTheory V] (accepted : Accepted) :
    ∃ m : EnvModel V environment, LfpCover m [] :=
  (Cached.checkDecls_inv (pins := [ArithmeticCertificateData.pin])
    (ds := ArithmeticCertificateData.declarations ++ StringCertificateData.declarations) (maxNatSize := 4096)
    (acceptedEnvironment accepted)).model

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem authenticated : pointRecordsOK environment = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem copied : CertificatePrelude.environment.consts.all (fun ci =>
    environment.find? ci.name == some ci &&
    environment.findTable? ci.name == CertificatePrelude.environment.findTable? ci.name) = true := by decide

theorem keepsArithmetic : Keeps CertificatePrelude.environment environment ∧
    KeepsTables CertificatePrelude.environment environment := by
  have data {k : Name} {ci : ConstantInfo} (found : CertificatePrelude.environment.find? k = some ci) :=
    Env.find?_name found ▸ List.all_eq_true.mp copied ci (Env.find?_mem found)
  constructor
  · intro k ci found
    exact beq_iff_eq.mp (Bool.and_eq_true_iff.mp (data found)).1
  · intro k hit
    obtain ⟨ci,found⟩ := Option.isSome_iff_exists.mp hit
    exact beq_iff_eq.mp (Bool.and_eq_true_iff.mp (data found)).2

end VLean.TermAdmission.StringCertificate
