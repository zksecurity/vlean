import ConLeche.Frontend.ExportC
import ConLeche.Kernel.CheckDecl
import Proof.Families.NestedPublicBridge
import Lean

/- The parser quotes exports as Lean data. The kernel checks the stage
computations, independently of the parser and the functional harness. -/
open ConLeche
open VLean.FamilySoundness.NestedPublicBridge
open VLean.Families.NestedClassAgreement (classAgreement_of_recStage)

elab "exported_records% " path:str : term => do
  let .ok parsed := Frontend.parseExportD (← IO.FS.readFile path.getString)
    | throwError "could not decode the Lean export"
  let .ok term := Lean.Parser.runParserCategory (← Lean.getEnv) `term
      (reprStr parsed.decls.toList)
    | throwError "could not quote the export's declaration constructors"
  Lean.Elab.Term.elabTerm term (some (Lean.mkApp (Lean.mkConst ``List [.zero])
    (Lean.mkConst ``Declaration)))

set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 8000000
set_option cbv.maxSteps 8000000

attribute [local cbv_eval] Std.HashMap.getElem?_insert mkFEnv_find? mkFEnv_findTable?
  Expr.bvarB_eq Expr.fvarB_eq Std.HashMap.isEmpty_insert whnfCore_unfold whnf_unfold
  inferTypeCore_unfold inferTypeIO_unfold isDefEqCore_unfold

namespace ClassAgreementExamples

def layers : List Declaration :=
  exported_records% "experiments/nested-class-agreement/Layers.ndjson"

def twoKeys : List Declaration :=
  exported_records% "experiments/nested-class-agreement/PositiveControl.ndjson"

def checkPrefix (ds : List Declaration) : CheckM Env :=
  checkDeclsPure .verified (pureOps .verified) [] ds.dropLast

def prefixEnv (ds : List Declaration) : Env := (checkPrefix ds).toOption.getD .empty

def records (ds : List Declaration) : List ConstantInfo :=
  match ds.getLast? with
  | some (.indDecl rs _) => rs
  | _ => []

def shape (ds : List Declaration) : BlockShape :=
  (readBlock 0 (records ds)).toOption.getD default

def reduce (ds : List Declaration) : CheckM (List MemberShape) :=
  reduceMembers (pureOps .verified) (prefixEnv ds) (shape ds).nP (shape ds).members

def members (ds : List Declaration) : List MemberShape := (reduce ds).toOption.getD []

def pass (ds : List Declaration) : CheckM (BlockPass Env) :=
  let p := { shape ds with members := members ds }
  checkBlockPass (pureOps .verified) (prefixEnv ds) p (blockIsRec p)

def passed (ds : List Declaration) : BlockPass Env :=
  (pass ds).toOption.getD {
    env₁ := .empty, p := default, kinds := [], params := [],
    rd := default, cls := [], tbl := #[] }

def recStage (ds : List Declaration) (q : BlockPass Env) :
    CheckM (List (ConstantVal × TargetMajor × List Expr)) :=
  checkBlockRec (pureOps .verified) (consBlockCtors q.p.nP q.p.ctorGroups q.env₁)
    q.p (blockNestedBit q.p q.kinds) q.params q.tbl.toList q.rd q.cls (records ds)

/-- In contrast to the all-entries comparison, this only requires agreement
at the rows selected by con-leche for each particular class. -/
theorem agreementOfStages (ds : List Declaration)
    (read : readBlock 0 (records ds) = .ok (shape ds))
    (reduction : reduce ds = .ok (members ds))
    (success : match pass ds with
      | .error _ => False
      | .ok q => ∃ out, recStage ds q = .ok out) :
    BlockClassAgreement (prefixEnv ds) 0 (records ds) := by
  intro p ms q hp hm hq
  have eq := Except.ok.inj (hp.symm.trans read)
  subst p
  have eq := Except.ok.inj (hm.symm.trans reduction)
  subst ms
  have actual : pass ds = .ok q := hq
  rw [actual] at success
  obtain ⟨_,hr⟩ := success
  exact classAgreement_of_recStage hr

theorem layersPrefix : checkPrefix layers = .ok (prefixEnv layers) := by cbv

theorem layersAgreement : BlockClassAgreement (prefixEnv layers) 0 (records layers) := by
  apply agreementOfStages _ (by cbv) (by cbv)
  rw [show pass layers = .ok (passed layers) by cbv]
  exact ⟨(recStage layers (passed layers)).toOption.getD [],by cbv⟩

theorem twoKeysPrefix : checkPrefix twoKeys = .ok (prefixEnv twoKeys) := by cbv

theorem twoKeysAgreement : BlockClassAgreement (prefixEnv twoKeys) 0 (records twoKeys) := by
  apply agreementOfStages _ (by cbv) (by cbv)
  rw [show pass twoKeys = .ok (passed twoKeys) by cbv]
  exact ⟨(recStage twoKeys (passed twoKeys)).toOption.getD [],by cbv⟩

#print axioms layersAgreement
#print axioms twoKeysAgreement

end ClassAgreementExamples
