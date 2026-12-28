import Proof.EndToEnd.Prelude.Table
import ConLeche.Verify.Cached.PureRun

/-! The checks of definitions, theorems and axioms over a tabled knot. These
declarations run every check in the environment they extend, so the core
record at that environment stands for the checker's entry points. The checks
only fail when an entry point fails, so an accepting run over a smaller
record is an accepting run of the specification. -/

set_option autoImplicit false
namespace VLean.EndToEnd.Prelude
open ConLeche Lean.Order

make_twins checkDecl using
  bvarBound_eq fvarRange_eq bvarB_eq fvarB_eq hasFvar_eq instantiate1_eq instantiateList_eq abstract1_eq
  getAppFn_eq nameDecEq_eq levelDecEq_eq exprDecEq_eq findConst_eq wscopedB_eq fvarLeaves_eq leqCore_eq

/-- The entry points of a core record, whatever environment is asked for. -/
def ops (env : Env) (r : CoreFns) : CheckerOps CheckM where
  inferType _ d e := r.infer d e
  isDefEq _ d a b := r.defeq d a b
  ensureSort _ d e := ensureSort r env d e
  whnf _ d e := r.whnf d e

section
variable {γ : Sort _} [PartialOrder γ] (env : Env) (r : γ → CoreFns) (hr : monotone r)
include hr

@[partial_fixpoint_monotone]
theorem ops_infer (e' d e) : monotone fun x => (ops env (r x)).inferType e' d e :=
  CoreFns.monotone_infer_app r hr d e
@[partial_fixpoint_monotone]
theorem ops_defeq (e' d a b) : monotone fun x => (ops env (r x)).isDefEq e' d a b :=
  CoreFns.monotone_defeq_app r hr d a b
@[partial_fixpoint_monotone]
theorem ops_ensureSort (e' d e) : monotone fun x => (ops env (r x)).ensureSort e' d e :=
  ensureSort.record_monotone _ _ hr env d e
@[partial_fixpoint_monotone]
theorem ops_whnf (e' d e) : monotone fun x => (ops env (r x)).whnf e' d e :=
  CoreFns.monotone_whnf_app r hr d e

@[partial_fixpoint_monotone]
theorem checkConstantVal_mono (E cv b₁ b₂ b₃) :
    monotone fun x => checkConstantVal (ops env (r x)) E cv b₁ b₂ b₃ := by
  unfold checkConstantVal
  repeat' (first | monotonicity | assumption)

@[partial_fixpoint_monotone]
theorem checkDefnVal_mono (E cv v h) : monotone fun x => checkDefnVal (ops env (r x)) E cv v h := by
  unfold checkDefnVal
  repeat' (first | monotonicity | assumption)

@[partial_fixpoint_monotone]
theorem checkThmVal_mono (E cv v) : monotone fun x => checkThmVal (ops env (r x)) E cv v := by
  unfold checkThmVal
  repeat' (first | monotonicity | assumption)

@[partial_fixpoint_monotone]
theorem checkTypePins_mono (E ps) : monotone fun x => checkTypePins (ops env (r x)) E ps := by
  induction ps <;> unfold checkTypePins <;> repeat' (first | monotonicity | assumption)

@[partial_fixpoint_monotone]
theorem checkDivModCerts_mono (E c v ss ps) :
    monotone fun x => checkDivModCerts (ops env (r x)) E c v ss ps := by
  induction ss generalizing ps <;> cases ps <;> unfold checkDivModCerts <;>
    repeat' (first | monotonicity | assumption | apply_assumption)

@[partial_fixpoint_monotone]
theorem checkDivModPinAt_mono (E c v p) :
    monotone fun x => checkDivModPinAt (ops env (r x)) E c v p := by
  unfold checkDivModPinAt
  repeat' (first | monotonicity | assumption)

@[partial_fixpoint_monotone]
theorem checkDivModPinLoop_mono (E c v ps tried) :
    monotone fun x => checkDivModPinLoop (ops env (r x)) E c v ps tried := by
  induction ps generalizing tried <;> unfold checkDivModPinLoop <;>
    repeat' (first | monotonicity | assumption | apply_assumption)

@[partial_fixpoint_monotone]
theorem checkDivModPin_mono (ps E E' c) :
    monotone fun x => checkDivModPin (ops env (r x)) ps E E' c := by
  unfold checkDivModPin
  repeat' (first | monotonicity | assumption)

@[partial_fixpoint_monotone]
theorem certifyNatEqs_mono (E es) :
    monotone fun x => certifyNatEqs ((ops env (r x)).isDefEq E) es := by
  induction es <;> unfold certifyNatEqs <;> repeat' (first | monotonicity | assumption)

end

/-- Declarations whose check stays in the environment it extends. -/
def isValue : Declaration → Bool
  | .defnDecl .. | .thmDecl .. | .axiomDecl .. => true
  | _ => false

theorem checkDecl_mono {γ : Sort _} [PartialOrder γ] (env : Env) (r : γ → CoreFns) (hr : monotone r)
    (ps E) {d : Declaration} (value : isValue d = true) :
    monotone fun x => checkDecl .verified (ops env (r x)) ps E d := by
  cases d <;> simp only [isValue, Bool.false_eq_true] at value <;> unfold checkDecl checkDeclKind <;>
    repeat' (first | monotonicity | assumption)

/-! At the real knot these are the specification's entry points. -/

section
variable (env : Env)

/-- `ops` at the real knot. -/
abbrev real : CheckerOps CheckM := ops env (pureFns .verified false env)

private theorem typePins_real (ps) :
    checkTypePins (real env) env ps = checkTypePins (pureOps .verified) env ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih => unfold checkTypePins; rw [ih]; rfl

private theorem certs_real (c v ss ps) :
    checkDivModCerts (real env) env c v ss ps = checkDivModCerts (pureOps .verified) env c v ss ps := by
  induction ss generalizing ps with
  | nil => cases ps <;> rfl
  | cons s ss ih =>
    cases ps with
    | nil => rfl
    | cons p ps => unfold checkDivModCerts; rw [ih]; rfl

private theorem pinLoop_real (c v ps tried) :
    checkDivModPinLoop (real env) env c v ps tried = checkDivModPinLoop (pureOps .verified) env c v ps tried := by
  induction ps generalizing tried with
  | nil => rfl
  | cons p ps ih =>
    unfold checkDivModPinLoop checkDivModPinAt
    simp only [ih, typePins_real, certs_real]
    rfl

private theorem natEqs_real (es) :
    certifyNatEqs ((real env).isDefEq env) es = certifyNatEqs ((pureOps .verified).isDefEq env) es := rfl

theorem checkDecl_real (ps) {d : Declaration} (value : isValue d = true) :
    checkDecl .verified (real env) ps env d = checkDecl .verified (pureOps .verified) ps env d := by
  cases d <;> simp only [isValue, Bool.false_eq_true] at value <;>
    simp only [checkDecl, checkDeclKind, checkDivModPin, pinLoop_real, natEqs_real] <;> rfl

end

/-- Whether a run succeeds. -/
def accepts {α : Type} (x : CheckM α) : Bool :=
  match x with
  | .ok _ => true
  | .error _ => false

/-- The declaration's check over the tabled knot. -/
noncomputable def checks (pins : List NatOpPinSet) (env : Env) (t : Table) (d : Declaration) : Bool :=
  isValue d && accepts (Twin.ConLeche.checkDecl .verified (ops env (tabled env t rounds false)) pins env d)

/-- An accepting tabled check is an accepting step of the specification,
and the step pushes the declaration's own constants. -/
theorem checkDecl_ok {pins : List NatOpPinSet} {env : Env} {t : Table} {d : Declaration}
    (ht : t.Holds env) (h : checks pins env t d = true) :
    checkDecl .verified (pureOps .verified) pins env d =
      .ok (env.pushDelta (declConstants d) (declTables d)) := by
  obtain ⟨value, h⟩ := Bool.and_eq_true_iff.mp h
  rw [← Twin.ConLeche.checkDecl.eq] at h
  cases run : checkDecl .verified (ops env (tabled env t rounds false)) pins env d with
  | error e => rw [run] at h; cases h
  | ok E =>
    have ok : checkDecl .verified (real env) pins env d = .ok E := ok_of_below
      (checkDecl_mono env (fun r => r) (fun _ _ h => h) pins env value _ _ (tabled_below ht rounds false)) run
    rw [checkDecl_real env pins value] at ok
    rw [ok, ← Cached.checkDecl_pushes ok]

end VLean.EndToEnd.Prelude
