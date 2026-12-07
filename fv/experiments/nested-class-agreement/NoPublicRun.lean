import ConLeche.Frontend.ExportC
import ConLeche.Kernel.CheckDecl
import Proof.Families.NestedPublicRunObstruction
import Lean

/- The exported data is elaborated as ordinary constructor terms. The parser
does not prove the theorem. The kernel checks the subsequent cbv reductions. -/
open ConLeche ConLeche.Semantics
set_option autoImplicit false

elab "exported_records% " path:str : term => do
  let contents ← IO.FS.readFile path.getString
  let .ok parsed := Frontend.parseExportD contents
    | throwError "could not decode the Lean export"
  let .ok term := Lean.Parser.runParserCategory (← Lean.getEnv) `term
      (reprStr parsed.decls.toList)
    | throwError "could not quote the export's declaration constructors"
  Lean.Elab.Term.elabTerm term (some (Lean.mkApp (Lean.mkConst ``List [.zero])
    (Lean.mkConst ``Declaration)))

set_option maxRecDepth 10000
set_option maxHeartbeats 8000000
set_option cbv.maxSteps 8000000

def exported : List Declaration :=
  exported_records% "experiments/nested-class-agreement/Counterexample.ndjson"

def prefixEnv : Env :=
  (checkDeclsPure .verified (pureOps .verified) [] (exported.take 3)).toOption.getD .empty

def records : List ConstantInfo :=
  match (exported[3]? : Option ConLeche.Declaration) with
  | some (ConLeche.Declaration.indDecl rs _) => rs
  | _ => []

def shapeOf (rs : List ConstantInfo) : BlockShape := (readBlock 0 rs).toOption.getD default

def shape : BlockShape := shapeOf records

def reduceAt (p : BlockShape) : CheckM (List MemberShape) :=
  reduceMembers (m := CheckM) (pureOps .verified) prefixEnv p.nP p.members

def passAt (p₀ : BlockShape) : CheckM (BlockPass Env) :=
  let p := { p₀ with members := (reduceAt p₀).toOption.getD [] }
  checkBlockPass (pureOps .verified) prefixEnv p (blockIsRec p)

def rejection : CheckError :=
  .invalid ("generated recursor: field 0 of W.mk does not land at its inductive " ++
    "hypothesis's class at every node of the positivity check (official: invalid recursor)")

attribute [local cbv_eval] Std.HashMap.getElem?_insert mkFEnv_find? mkFEnv_findTable?
  Expr.bvarB_eq Expr.fvarB_eq Std.HashMap.isEmpty_insert whnfCore_unfold whnf_unfold
  inferTypeCore_unfold inferTypeIO_unfold isDefEqCore_unfold

theorem prefixAccepted :
    checkDeclsPure .verified (pureOps .verified) [] (exported.take 3) = .ok prefixEnv := by cbv

theorem declaredBlock :
    exported[3]? = some (ConLeche.Declaration.indDecl records 0) := by cbv

theorem publicRecordNames :
    records.map ConstantInfo.name = [
      .str .anonymous "T", .str (.str .anonymous "T") "node",
      .str (.str .anonymous "T") "rec_1", .str (.str .anonymous "T") "rec_2",
      .str (.str .anonymous "T") "rec"] := by cbv

theorem shapeRead : readBlock 0 records = .ok shape := by cbv

def RecursorFailure (rs : List ConstantInfo) : Prop :=
    match passAt (shapeOf rs) with
    | .error _ => False
    | .ok q => checkBlockRec (m := CheckM) (pureOps .verified)
        (consBlockCtors q.p.nP q.p.ctorGroups q.env₁) q.p (blockNestedBit q.p q.kinds)
        q.params q.tbl.toList q.rd q.cls rs = .error rejection

theorem exactFailure : RecursorFailure records := by cbv

private theorem noRun (rs : List ConstantInfo)
    (reduction : reduceAt (shapeOf rs) = .ok ((reduceAt (shapeOf rs)).toOption.getD []))
    (failure : RecursorFailure rs) : ¬ ∃ after, BlockRun prefixEnv rs (shapeOf rs) after := by
  unfold RecursorFailure at failure
  cases hp : passAt (shapeOf rs) with
  | error err => rw [hp] at failure; exact False.elim failure
  | ok q =>
    rw [hp] at failure
    exact VLean.Families.NestedPublicRun.noRunOfRecursorError reduction hp failure

theorem noPublicRun : ¬ ∃ after, BlockRun prefixEnv records shape after := by
  exact noRun records (by cbv) exactFailure

/-- The circuit's publication order, with the original recursor first. -/
def publicationOrder : List ConstantInfo :=
  match records with
  | [former, ctor, rec₁, rec₂, rec] => [former, ctor, rec, rec₁, rec₂]
  | other => other

theorem publicationShapeRead :
    readBlock 0 publicationOrder = .ok (shapeOf publicationOrder) := by cbv

theorem publicationOrderFailure : RecursorFailure publicationOrder := by cbv

theorem noPublicRunInPublicationOrder :
    ¬ ∃ after, BlockRun prefixEnv publicationOrder (shapeOf publicationOrder) after := by
  exact noRun publicationOrder (by cbv) publicationOrderFailure

#print axioms noPublicRun
#print axioms noPublicRunInPublicationOrder
