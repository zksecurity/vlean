/- Reference environment for the remaining certificate-backed Nat operations.
The exact export is read only here on the proof side. The compiler-generated
records are finite data. Any model construction using this environment
must separately discharge the stated checker result. -/
import Proof.TermAdmission.NatShiftLeftPrelude
import Proof.TermAdmission.ArithmeticClassReplay
import ConLeche.Verify.Cached.MainC

set_option autoImplicit false
namespace VLean.TermAdmission.CertificatePrelude
open ConLeche ConLeche.Frontend ConLeche.Model

/-- The records the pin's certificates, statements and type pins reach. -/
private def wanted (ps : NatOpPinSet) (c : Name) : List Name :=
  let consts (e : ConLeche.Expr) : Array Name := (usedConstsGo {} #[] e).2
  let stmts := (divModCertStmts c).foldl
    (fun acc (hs, e) => hs.foldl (fun a h => a ++ consts h) acc ++ consts e) #[]
  (#[c] ++ (divModCertProofs ps c).foldl (fun a p => a ++ consts p) #[] ++ stmts ++
    (natOpDeps c).toArray ++ consts (divModDeclPin ps c) ++
    ((divModTypePins ps c).map (·.1)).toArray).toList

private def normalized (d : Declaration) : Declaration :=
  if d.names.contains iffName then d else
  match StructuralPrelude.positional d with
  | .defnDecl cv value hint =>
    match VLean.Core.Admission.Reserved.record cv.name with
    | some (.defnDecl pinned _ pinnedHint) =>
      .defnDecl (cv.atLps pinned.levelParams)
        (value.instantiateLevelParams cv.levelParams (pinned.levelParams.map .param)) pinnedHint
    | _ => .defnDecl cv value hint
  | c => c

private def inputs (cs : List Name) : Except (CheckError × Nat) (List Declaration) := do
  let base := StructuralPrelude.declarations ++ NatShiftLeftPrelude.declarations
  let existing := base.flatMap Declaration.names
  let raw ← parseExportD (include_str "../../../tests/lean/NatArithmetic.ndjson")
  let mut need := cs.flatMap (wanted natOpPinSet_v1)
  let mut selected := #[]
  for d in raw.decls.reverse do
    if d.names.any need.contains && !(d.names.any existing.contains) then
      selected := selected.push d
      need := d.usedConsts.toList ++ need
  return base ++ selected.reverse.toList.map normalized

private def alignTypePins (raw target : List ConstantInfo) (ps : List (Name × ConLeche.Expr)) : List (Name × ConLeche.Expr) :=
  ps.map fun (n,t) =>
    match raw.find? (fun ci => ci.name == n), target.find? (fun ci => ci.name == n) with
    | some original, some stored =>
      let o := original.toConstantVal
      let v := stored.toConstantVal
      (n, t.instantiateLevelParams o.levelParams (v.levelParams.map .param))
    | _, _ => (n,t)

/-- The approved v4.36 variant with the type pin's level parameter names
aligned to the reference declarations. Neither the declaration pins nor
the certificate proof terms are changed. -/
private def aligned (raw target : List ConstantInfo) : NatOpPinSet :=
  let align := alignTypePins raw target
  let pin := natOpPinSet_v1
  { pin with
    divTypePins := align pin.divTypePins
    modTypePins := align pin.modTypePins
    gcdTypePins := align pin.gcdTypePins
    landTypePins := align pin.landTypePins
    lorTypePins := align pin.lorTypePins
    xorTypePins := align pin.xorTypePins
    shiftLeftTypePins := align pin.shiftLeftTypePins
    shiftRightTypePins := align pin.shiftRightTypePins }

private def rawExport := parseExportD (include_str "../../../tests/lean/NatArithmetic.ndjson")

private def checkInput : Except (CheckError × Nat) (List NatOpPinSet × Array Declaration) := do
  let ds ← inputs natDivModNames
  let raw ← rawExport
  return ([aligned (raw.decls.toList.flatMap declConstants) (ds.flatMap declConstants)], ds.toArray)

/-- The checked computation whose successful result is needed before
using this environment as a source of arithmetic laws. -/
def run : Except (CheckError × Nat) Env :=
  match checkInput with
  | .error e => .error e
  | .ok (pins, ds) => Cached.checkDecls .verified pins 4096 ds

open Lean in
elab "certificateEnvironment%" : term => do
  let .ok E := run | throwError "the cached checker rejects the arithmetic certificate prelude"
  return Lean.toExpr E

set_option maxRecDepth 100000 in
def environment : Env := certificateEnvironment%

/-- The runtime-selected candidate enters the proof only after its exact
checker result has been proved. -/
theorem modeled (V : Type _) [SetTheory V] (accepted : run = .ok environment) :
    ∃ m : EnvModel V environment, LfpCover m [] := by
  unfold run at accepted
  generalize checkInput = result at accepted
  cases result with
  | error err => contradiction
  | ok pair =>
    obtain ⟨pins,ds⟩ := pair
    exact (Cached.checkDecls_inv (pins := pins) (ds := ds) (maxNatSize := 4096) accepted).model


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

theorem classReads (pin : ArithmeticClassPin) : pin.Reads environment := by
  cases pin <;> exact ArithmeticClassPin.reads_of_OK (by decide)

end VLean.TermAdmission.CertificatePrelude
