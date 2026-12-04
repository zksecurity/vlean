import Proof.CoreSoundness.RecursiveFull

/- The family constructors before parameterizing the rows, from f187e636. Keeping
these induction views in Proof lets the kernel check the migration in both directions. -/
set_option autoImplicit false
namespace VLean.CoreSoundness.Recursive.Migration
open VLean.Core
open VLean.Core.Recursive (Fact BaseRow Derivation)
namespace PriorChecked
open VLean.Core.StructureRows
inductive StructureStep (env : Environment) (ds : ProjectionRows.Declarations) (facts : Fact → Prop) : Fact → Prop where
  | defeq_struct (a b ta tb family : Expr) (ind k : Nat) (us : List Level) (params fields : List Expr)
      (strict mode : Bool) (head : DeltaFree env a) (constructor : Constructor ds b ind k us params fields)
      (leftType : Core.Recursive.Infer facts a ta) (rightType : Core.Recursive.Infer facts b tb) (types : ta ≠ tb → Core.Recursive.DefEq facts ta tb strict)
      (projections : EtaFields (Core.Recursive.DefEq facts) ind a false fields) (leftNormal : Core.Recursive.Normal facts a 2) (rightNormal : Core.Recursive.Normal facts b 2)
      (reduceType : ta = family ∨ Core.Recursive.Red facts ta family)
      (vs : List Level) (ps : List Expr) (familyHead : Spine family (.const ind vs) ps)
      (arity : vs.length = ds.universeCount ind)
      (levels : us = vs ∨ LevelEqArray us vs)
      (arguments : ParameterPairs (fun x y => ∃ m, Core.Recursive.DefEq facts x y m) params ps)
      (output : DefEqOutput a b strict mode) : StructureStep env ds facts (.defeq a b mode)
  | defeq_unit (a b ty family other : Expr) (ind k q : Nat) (us : List Level) (params : List Expr)
      (strict mode : Bool) (leftHead : DeltaFree env a) (rightHead : DeltaFree env b)
      (arity : ds.universeCount ind = us.length) (head : Spine family (.const ind us) params)
      (ctor : ds.ctorOf k ind 0) (leftType : Core.Recursive.Infer facts a ty) (step : ty = family ∨ Core.Recursive.Red facts ty family)
      (decl : ds.indData ind params.length 0 1 0) (ctorData : ds.ctorData k params.length 0 q)
      (rightType : Core.Recursive.Infer facts b other) (types : family ≠ other → Core.Recursive.DefEq facts family other strict)
      (leftNormal : Core.Recursive.Normal facts a 2) (rightNormal : Core.Recursive.Normal facts b 2)
      (typedLambda : b.isLam = true → other.isPi = true → Core.Recursive.Check facts b other)
      (output : DefEqOutput a b strict mode) : StructureStep env ds facts (.defeq a b mode)

inductive ProjectionStep (ds : ProjectionRows.Declarations) (facts : Fact → Prop) : Fact → Prop where
  | red_proj (c i : Nat) (x major out : Expr) (step : x = major ∨ Core.Recursive.Red facts x major)
      (row : FieldView ds c i major out) (closed : closedPair (.proj c i x) out) :
      ProjectionStep ds facts (.red (.proj c i x) out)
  | red_proj_string (c i : Nat) (x expanded major out : Expr) (str : String)
      (literal : x = .strLit str ∨ Core.Recursive.Red facts x (.strLit str)) (expand : Core.Recursive.StringExpansion facts str expanded)
      (step : expanded = major ∨ Core.Recursive.Red facts expanded major) (row : FieldView ds c i major out)
      (closed : closedPair (.proj c i x) out) : ProjectionStep ds facts (.red (.proj c i x) out)

inductive Row (env : Environment) (ds : ProjectionRows.Declarations) (facts : Fact → Prop) : Fact → Prop where
  | base {f : Fact} (rule : BaseRow env checkedBase facts f) : Row env ds facts f
  | structureEq {f : Fact} (rule : StructureStep env ds facts f) : Row env ds facts f
  | reduce {f : Fact} (rule : ProjectionStep ds facts f) : Row env ds facts f
  | check_proj (c i : Nat) (x out : Expr)
      (row : ProjectionView env ds (Core.Recursive.Check facts) (Core.Recursive.Infer facts) (Core.Recursive.Red facts) c i x out)
      (closed : closedPair (.proj c i x) out) : Row env ds facts (.check (.proj c i x) out)
  | infer_proj (c i : Nat) (x out : Expr)
      (row : ProjectionView env ds (Core.Recursive.Infer facts) (Core.Recursive.Infer facts) (Core.Recursive.Red facts) c i x out)
      (closed : closedPair (.proj c i x) out) : Row env ds facts (.infer (.proj c i x) out)

inductive EtaStep (ds : ProjectionRows.Declarations) (facts : Fact → Prop) : Expr → Expr → Prop where
  | eta_major (a b ty family : Expr) (ind k : Nat) (us : List Level) (params fields : List Expr)
      (constructor : StructureRows.Constructor ds b ind k us params fields)
      (head : Spine family (.const ind us) params) (type : Core.Recursive.Infer facts a ty) (step : ty = family ∨ Core.Recursive.Red facts ty family)
      (projections : StructureRows.EtaFields (Core.Recursive.DefEq facts) ind a true fields)
      (data : StructureRows.EtaData (Core.Recursive.Infer facts) (Core.Recursive.Red facts) family)
      (arity : us.length = ds.universeCount ind) : EtaStep ds facts a b

inductive IotaStep (s : Environment) (ds : RecursorRows.Declarations) (facts : Fact → Prop) :
    IotaKind → Expr → Expr → Prop where
  | red_iota (e out : Expr) (w : RecursorRows.Row) (pre : RecursorRows.Prefix s ds e w)
      (step : w.major = w.reduced ∨ Core.Recursive.Red facts w.major w.reduced) (pub : RecursorRows.Public s ds w)
      (succ : s.natOpClass w.ctorSlot = 15 → ∃ n, w.major = .natLit n)
      (ctor : RecursorRows.CtorSpine w) (fire : RecursorRows.Fire ds w out)
      (data : FiringCase s ds facts w) (closed : closedPair e out) : IotaStep s ds facts .ordinary e out
  | red_iota_succ (e out safe : Expr) (w : RecursorRows.Row) (pre : RecursorRows.Prefix s ds e w)
      (step : w.major = w.reduced ∨ Core.Recursive.Red facts w.major w.reduced) (pub : RecursorRows.Public s ds w)
      (succ : s.natOpClass w.ctorSlot = 15) (safety : Core.Recursive.NatSafe facts w.reduced safe)
      (ctor : RecursorRows.CtorSpine w) (fire : RecursorRows.Fire ds w out)
      (data : FiringCase s ds facts w) (closed : closedPair e out) : IotaStep s ds facts .succ e out
  | red_iota_string (e out expanded : Expr) (str : String) (w : RecursorRows.Row)
      (pre : RecursorRows.Prefix s ds e w) (literal : w.major = .strLit str ∨ Core.Recursive.Red facts w.major (.strLit str))
      (expansion : Core.Recursive.StringExpansion facts str expanded) (step : expanded = w.reduced ∨ Core.Recursive.Red facts expanded w.reduced)
      (pub : RecursorRows.Public s ds w) (ctor : RecursorRows.CtorSpine w) (fire : RecursorRows.Fire ds w out)
      (data : FiringCase s ds facts w) (closed : closedPair e out) : IotaStep s ds facts .string e out

  | red_iota_eta (e out eta : Expr) (w : RecursorRows.Row) (pre : RecursorRows.Prefix s ds e w)
      (step : w.major = eta ∨ Core.Recursive.Red facts w.major eta) (expansion : EtaStep ds.toDeclarations facts eta w.reduced)
      (neutral : Core.Recursive.Stuck facts eta true) (pub : RecursorRows.Public s ds w) (ctor : RecursorRows.CtorSpine w)
      (fire : RecursorRows.Fire ds w out)
      (data : FiringCase s ds facts w) (closed : closedPair e out) : IotaStep s ds facts .eta e out

  | red_iota_k (e out : Expr) (w : RecursorRows.Row) (pre : RecursorRows.Prefix s ds e w)
      (pub : RecursorRows.Public s ds w) (ctor : RecursorRows.CtorSpine w)
      (recK : ds.recK w.recSlot (w.ctorPrefix ++ w.fields).length w.provider) (first : w.item = 0)
      (ty family : Expr) (c : Nat) (is : List Expr) (type : Core.Recursive.Infer facts w.major ty)
      (step : ty = family ∨ Core.Recursive.Red facts ty family) (eq : w.major ≠ w.reduced → Core.Recursive.DefEq facts w.major w.reduced true)
      (ind : ds.isInd c = true) (ord : ds.ctorOf w.ctorSlot c 0)
      (head : Spine family (.const c w.ctorLevels) ((w.ctorPrefix ++ w.fields) ++ is))
      (indices : is.length = w.indices.length) (noFields : w.fields.length = 0)
      (fire : RecursorRows.Fire ds w out)
      (q : Nat) (data : ds.ctorData w.ctorSlot w.ctorPrefix.length w.fields.length q)
      (rt rest : Expr) (decl : s.constType w.recSlot w.levels.length rt w.provider)
      (tele : PiTail rt (w.prefix.length + w.indices.length + 1) rest)
      (sort : Expr) (inferProp : Core.Recursive.Infer facts ty sort) (prop : ∃ l, (sort = .sort l ∨ Core.Recursive.Red facts sort (.sort l)) ∧ l.isZero = true)
      (closed : closedPair e out) : IotaStep s ds facts .k e out


inductive LiftStep (source : Environment) (inputs : Fact → Prop) : Expr → Expr → Prop where
  | red_quot_lift (w : QuotientRows.Row) (u v : Level) (e out : Expr)
      (recHead : QuotientRows.Head source w.elim w.recProvider .lift)
      (ctorHead : QuotientRows.Head source w.ctor w.ctorProvider .mk)
      (arity : w.first = [u])
      (levels : w.first = w.ctorLevels ∨ LevelEqArray w.first w.ctorLevels)
      (params : QuotientRows.Parameters (Core.Recursive.DefEq inputs) w)
      (fire : QuotientRows.Fire (Core.Recursive.Red inputs) w (w.first ++ [v]) 5 e out)
      (representative : Pos u ∨ ∃ a t, Get w.prefix 0 a ∧ Core.Recursive.Check inputs w.x t ∧
        (t ≠ a → ∃ mode, Core.Recursive.DefEq inputs t a mode))
      (closed : closedPair e out) : LiftStep source inputs e out

inductive FullRow (s : Environment) (ds : RecursorRows.Declarations) (inputs : Fact → Prop) : Fact → Prop where
  | core {f : Fact} (row : Row s ds.toDeclarations inputs f) : FullRow s ds inputs f
  | iota {k : IotaKind} {e t : Expr} (row : IotaStep s ds inputs k e t) : FullRow s ds inputs (.red e t)

  | lift {e t : Expr} (row : LiftStep s inputs e t) : FullRow s ds inputs (.red e t)
  | ind {e t : Expr} (row : QuotientRows.Reduction s (Core.Recursive.Red inputs) (Core.Recursive.DefEq inputs) .ind e t) :
      FullRow s ds inputs (.red e t)

  | guard {w : Expr} {flag : Bool} (row : RecursorRows.Guard s ds (VLean.Core.Recursive.buses ds inputs) w flag) :
      FullRow s ds inputs (.stuck w flag)

end PriorChecked
variable {s : Environment} {ds : RecursorRows.Declarations} {inputs : Fact → Prop}
variable {pds : ProjectionRows.Declarations} {a b : Expr} {flag : Bool} {f : Fact}

theorem checkedCoreRow : PriorChecked.Row s pds inputs f ↔ CoreRow s pds inputs f := by
  constructor
  · intro h
    cases h with
    | base r => exact .base r
    | check_proj c i x t r cl => exact .check_proj c i x t (projectionView.mpr r) cl
    | infer_proj c i x t r cl => exact .infer_proj c i x t (projectionView.mpr r) cl
    | reduce r =>
      cases r
      case red_proj => apply Core.Recursive.RowWith.reduce; apply ProjectionRows.ReductionWith.red_proj <;> first | assumption | (apply fieldView.mpr; assumption)
      case red_proj_string => apply Core.Recursive.RowWith.reduce; apply ProjectionRows.ReductionWith.red_proj_string <;> first | assumption | (apply fieldView.mpr; assumption)
    | structureEq r =>
      cases r
      case defeq_struct =>
        apply Core.Recursive.RowWith.structureEq
        apply StructureRows.EqualityWith.defeq_struct <;> first | assumption | exact ⟨_,_,_,by assumption,by assumption,by assumption,by assumption,by assumption⟩
      case defeq_unit => apply Core.Recursive.RowWith.structureEq; apply StructureRows.EqualityWith.defeq_unit <;> assumption
  · intro h
    cases h with
    | base r => exact .base r
    | check_proj c i x t r cl => exact .check_proj c i x t (projectionView.mp r) cl
    | infer_proj c i x t r cl => exact .infer_proj c i x t (projectionView.mp r) cl
    | reduce r =>
      cases r
      case red_proj => apply PriorChecked.Row.reduce; apply PriorChecked.ProjectionStep.red_proj <;> first | assumption | (apply fieldView.mp; assumption)
      case red_proj_string => apply PriorChecked.Row.reduce; apply PriorChecked.ProjectionStep.red_proj_string <;> first | assumption | (apply fieldView.mp; assumption)
    | structureEq r =>
      cases r
      case defeq_unit => apply PriorChecked.Row.structureEq; apply PriorChecked.StructureStep.defeq_unit <;> assumption
      case defeq_struct =>
        rename_i checked _ _ _ _ _ _ _ _
        obtain ⟨family,vs,ps,step,sp,ar,lv,params⟩ := checked
        apply PriorChecked.Row.structureEq
        apply PriorChecked.StructureStep.defeq_struct <;> assumption

private theorem eta : PriorChecked.EtaStep pds inputs a b ↔ EtaExpansionRow pds inputs a b := by
  constructor <;> intro h <;> cases h
  · apply StructureRows.EtaMajorWith.eta_major <;> assumption
  · apply PriorChecked.EtaStep.eta_major <;> assumption

private theorem iota {kind : IotaKind} : PriorChecked.IotaStep s ds inputs kind a b ↔ IotaStep s ds inputs kind a b := by
  constructor <;> intro h <;> cases h
  · apply RecursorRows.ReductionWith.red_iota <;> assumption
  · apply RecursorRows.ReductionWith.red_iota_succ <;> assumption
  · apply RecursorRows.ReductionWith.red_iota_string <;> assumption
  · apply RecursorRows.ReductionWith.red_iota_eta <;> first | assumption | (apply eta.mp; assumption)
  · apply RecursorRows.ReductionWith.red_iota_k <;> first | assumption | exact ⟨_,by assumption,_,_,by assumption,by assumption,_,by assumption,by assumption⟩
  · apply PriorChecked.IotaStep.red_iota <;> assumption
  · apply PriorChecked.IotaStep.red_iota_succ <;> assumption
  · apply PriorChecked.IotaStep.red_iota_string <;> assumption
  · apply PriorChecked.IotaStep.red_iota_eta <;> first | assumption | (apply eta.mpr; assumption)
  · rename_i extra _ _ _
    obtain ⟨q,cd,rt,tail,decl,tele,sort,ip,hp⟩ := extra
    apply PriorChecked.IotaStep.red_iota_k <;> assumption

private theorem lift : PriorChecked.LiftStep s inputs a b ↔ LiftStep s inputs a b := by
  constructor <;> intro h <;> cases h
  · apply QuotientRows.ReductionWith.red_quot_lift <;> assumption
  · apply PriorChecked.LiftStep.red_quot_lift <;> assumption

theorem checkedFullRow : PriorChecked.FullRow s ds inputs f ↔ FullRow s ds inputs f := by
  constructor <;> intro h <;> cases h
  case mp.core r => exact .core (checkedCoreRow.mp r)
  case mpr.core r => exact .core (checkedCoreRow.mpr r)
  case mp.iota r => exact .iota (iota.mp r)
  case mpr.iota r => exact .iota (iota.mpr r)
  case mp.lift r => exact .lift (lift.mp r)
  case mpr.lift r => exact .lift (lift.mpr r)
  all_goals first | (apply Core.Recursive.FullRowWith.guard; assumption) | (apply PriorChecked.FullRow.guard; assumption)
                  | (apply Core.Recursive.FullRowWith.ind; assumption) | (apply PriorChecked.FullRow.ind; assumption)

private theorem derivations {old new : (Fact → Prop) → Fact → Prop} (rows : ∀ inputs f, old inputs f → new inputs f)
    {f : Fact} (h : Derivation old f) : Derivation new f := by
  induction h with | step inputs row _ ih => exact .step inputs (rows inputs _ row) ih

theorem checkedFull : Derivation (PriorChecked.FullRow s ds) f ↔ Full s ds f :=
  ⟨derivations (fun _ _ => checkedFullRow.mp),derivations (fun _ _ => checkedFullRow.mpr)⟩


namespace PriorCircuit
namespace Projection
open VLean.Core.ProjectionRows (Declarations Result)
def TypeRow (env : Environment) (ds : Declarations) (typing infer red : Expr → Expr → Prop)
    (c i : Nat) (x out : Expr) : Prop :=
  ∃ (ty family ctorTy shifted : Expr) (k nf q : Nat) (recFlag : Nat) (us : List Level)
    (params indices fields : List Expr), us.length = ds.universeCount c ∧ i < nf ∧
    ds.ctorOf k c 0 ∧ Spine family (.const c us) (params ++ indices) ∧ fields.length = i ∧
    LInstS ctorTy us shifted ∧ typing x ty ∧ (ty = family ∨ red ty family) ∧
    ds.indData c params.length indices.length 1 recFlag ∧ ds.ctorData k params.length nf q ∧
    env.constType k us.length ctorTy q ∧ Result infer red c x family shifted (params ++ fields) params.length out

inductive Typing (env : Environment) (ds : Declarations) (check infer red : Expr → Expr → Prop) :
    Bool → Expr → Expr → Prop where
  | check_proj (c i : Nat) (x out : Expr) (row : TypeRow env ds check infer red c i x out)
      (closed : closedPair (.proj c i x) out) : Typing env ds check infer red true (.proj c i x) out
  | infer_proj (c i : Nat) (x out : Expr) (row : TypeRow env ds infer infer red c i x out)
      (closed : closedPair (.proj c i x) out) : Typing env ds check infer red false (.proj c i x) out

def FieldRow (ds : Declarations) (c i : Nat) (major out : Expr) : Prop :=
  ∃ (k np nf j q : Nat) (us : List Level) (args : List Expr), ds.ctorData k np nf q ∧
    i < nf ∧ ds.ctorOf k c j ∧ Spine major (.const k us) args ∧ Get args (np + i) out

inductive Reduction (ds : Declarations) (red : Expr → Expr → Prop) (expansion : String → Expr → Prop) :
    Expr → Expr → Prop where
  | red_proj (c i : Nat) (x major out : Expr) (step : x = major ∨ red x major)
      (row : FieldRow ds c i major out) (closed : closedPair (.proj c i x) out) :
      Reduction ds red expansion (.proj c i x) out
  | red_proj_string (c i : Nat) (x expanded major out : Expr) (s : String)
      (literal : x = .strLit s ∨ red x (.strLit s)) (expand : expansion s expanded)
      (step : expanded = major ∨ red expanded major) (row : FieldRow ds c i major out)
      (closed : closedPair (.proj c i x) out) : Reduction ds red expansion (.proj c i x) out
end Projection
namespace Structure
open VLean.Core.ProjectionRows (Declarations)
open VLean.Core.StructureRows (Constructor EtaFields EtaData DeltaFree)
inductive EtaMajor (ds : Declarations) (eq : Expr → Expr → Bool → Prop)
    (infer red : Expr → Expr → Prop) : Expr → Expr → Prop where
  | eta_major (a b ty family : Expr) (ind k : Nat) (us : List Level) (params fields : List Expr)
      (constructor : Constructor ds b ind k us params fields) (head : Spine family (.const ind us) params)
      (type : infer a ty) (step : ty = family ∨ red ty family)
      (projections : EtaFields eq ind a true fields) (data : EtaData infer red family) :
      EtaMajor ds eq infer red a b
inductive Equality (env : Environment) (ds : Declarations) (eq : Expr → Expr → Bool → Prop)
    (infer red : Expr → Expr → Prop) (normal : Expr → Nat → Prop) : Expr → Expr → Bool → Prop where
  | defeq_struct (a b ta tb : Expr) (ind k : Nat) (us : List Level) (params fields : List Expr)
      (strict mode : Bool) (head : DeltaFree env a) (constructor : Constructor ds b ind k us params fields)
      (leftType : infer a ta) (rightType : infer b tb) (types : ta ≠ tb → eq ta tb strict)
      (projections : EtaFields eq ind a false fields) (leftNormal : normal a 2) (rightNormal : normal b 2)
      (output : DefEqOutput a b strict mode) : Equality env ds eq infer red normal a b mode
  | defeq_unit (a b ty family other : Expr) (ind k q : Nat) (us : List Level) (params : List Expr)
      (strict mode : Bool) (leftHead : DeltaFree env a) (rightHead : DeltaFree env b)
      (arity : ds.universeCount ind = us.length) (head : Spine family (.const ind us) params)
      (ctor : ds.ctorOf k ind 0) (leftType : infer a ty) (step : ty = family ∨ red ty family)
      (decl : ds.indData ind params.length 0 1 0) (ctorData : ds.ctorData k params.length 0 q)
      (rightType : infer b other) (types : family ≠ other → eq family other strict)
      (leftNormal : normal a 2) (rightNormal : normal b 2)
      (output : DefEqOutput a b strict mode) : Equality env ds eq infer red normal a b mode
end Structure
namespace Iota
open VLean.Core.RecursorRows (Declarations Buses Row Prefix Public CtorSpine Fire)
def KMajor (ds : Declarations) (j : Buses) (w : RecursorRows.Row) : Prop :=
  ds.recK w.recSlot (w.ctorPrefix ++ w.fields).length w.provider ∧ w.item = 0 ∧
  ∃ (ty family : Expr) (ind : Nat) (is : List Expr), j.infer w.major ty ∧
    (ty = family ∨ j.red ty family) ∧ (w.major ≠ w.reduced → j.eq w.major w.reduced true) ∧
    ds.isInd ind = true ∧ ds.ctorOf w.ctorSlot ind 0 ∧
    Spine family (.const ind w.ctorLevels) ((w.ctorPrefix ++ w.fields) ++ is) ∧ is.length = w.indices.length

inductive Reduction (env : Environment) (ds : Declarations) (j : Buses) : Expr → Expr → Prop where
  | red_iota (e out : Expr) (w : RecursorRows.Row) (pre : Prefix env ds e w)
      (step : w.major = w.reduced ∨ j.red w.major w.reduced) (pub : Public env ds w)
      (succ : env.natOpClass w.ctorSlot = 15 → ∃ n, w.major = .natLit n)
      (ctor : CtorSpine w) (fire : Fire ds w out) (closed : closedPair e out) : Reduction env ds j e out
  | red_iota_succ (e out safe : Expr) (w : RecursorRows.Row) (pre : Prefix env ds e w)
      (step : w.major = w.reduced ∨ j.red w.major w.reduced) (pub : Public env ds w)
      (succ : env.natOpClass w.ctorSlot = 15) (safety : j.natSafe w.reduced safe)
      (ctor : CtorSpine w) (fire : Fire ds w out) (closed : closedPair e out) : Reduction env ds j e out
  | red_iota_k (e out : Expr) (w : RecursorRows.Row) (pre : Prefix env ds e w) (pub : Public env ds w)
      (ctor : CtorSpine w) (major : KMajor ds j w) (noFields : w.fields.length = 0)
      (fire : Fire ds w out) (closed : closedPair e out) : Reduction env ds j e out
  | red_iota_eta (e out eta : Expr) (w : RecursorRows.Row) (pre : Prefix env ds e w)
      (step : w.major = eta ∨ j.red w.major eta) (expansion : j.etaMajor eta w.reduced)
      (neutral : j.stuck eta true) (pub : Public env ds w) (ctor : CtorSpine w)
      (fire : Fire ds w out) (closed : closedPair e out) : Reduction env ds j e out
  | red_iota_string (e out expanded : Expr) (s : String) (w : RecursorRows.Row) (pre : Prefix env ds e w)
      (literal : w.major = .strLit s ∨ j.red w.major (.strLit s))
      (expansion : j.stringExpansion s expanded) (step : expanded = w.reduced ∨ j.red expanded w.reduced)
      (pub : Public env ds w) (ctor : CtorSpine w) (fire : Fire ds w out) (closed : closedPair e out) :
      Reduction env ds j e out
end Iota
namespace Quotient
open VLean.Core.QuotientRows (Row Head Parameters Fire)
inductive Reduction (env : Environment)
    (red : Expr → Expr → Prop) (eq : Expr → Expr → Bool → Prop) : QuotPin → Expr → Expr → Prop where
  | red_quot_lift (w : QuotientRows.Row) (v : Level) (e out : Expr) (recHead : Head env w.elim w.recProvider .lift)
      (ctorHead : Head env w.ctor w.ctorProvider .mk) (arity : w.first.length = 1)
      (levels : w.first = w.ctorLevels ∨ LevelEqArray w.first w.ctorLevels)
      (params : Parameters eq w) (fire : Fire red w (w.first ++ [v]) 5 e out)
      (closed : closedPair e out) : Reduction env red eq .lift e out
  | red_quot_ind (w : QuotientRows.Row) (e out : Expr) (recHead : Head env w.elim w.recProvider .ind)
      (ctorHead : Head env w.ctor w.ctorProvider .mk) (arity : w.first.length = 1)
      (levels : w.first = w.ctorLevels ∨ LevelEqArray w.first w.ctorLevels)
      (params : Parameters eq w) (fire : Fire red w w.first 4 e out)
      (closed : closedPair e out) : Reduction env red eq .ind e out
end Quotient
open VLean.Core.Recursive (Red Check Infer DefEq Normal NatSafe StringExpansion Stuck transcribedBase)
inductive ProjectionRow (env : Environment) (ds : ProjectionRows.Declarations)
    (facts : Fact → Prop) : Fact → Prop where
  | reduction {e out : Expr} (row : Projection.Reduction ds (Core.Recursive.Red facts) (Core.Recursive.StringExpansion facts) e out) :
      ProjectionRow env ds facts (.red e out)
  | check {e t : Expr} (row : Projection.Typing env ds (Core.Recursive.Check facts) (Core.Recursive.Infer facts) (Core.Recursive.Red facts) true e t) :
      ProjectionRow env ds facts (.check e t)
  | infer {e t : Expr} (row : Projection.Typing env ds (Core.Recursive.Check facts) (Core.Recursive.Infer facts) (Core.Recursive.Red facts) false e t) :
      ProjectionRow env ds facts (.infer e t)

inductive Row (env : Environment) (ds : ProjectionRows.Declarations) (inputs : Fact → Prop) : Fact → Prop where
  | base {f : Fact} (rule : BaseRow env transcribedBase inputs f) : Row env ds inputs f
  | projection {f : Fact} (rule : ProjectionRow env ds inputs f) : Row env ds inputs f

  | structureEq {a b : Expr} {mode : Bool}
      (rule : Structure.Equality env ds (Core.Recursive.DefEq inputs) (Core.Recursive.Infer inputs) (Core.Recursive.Red inputs) (Core.Recursive.Normal inputs) a b mode) :
      Row env ds inputs (.defeq a b mode)
def buses (ds : RecursorRows.Declarations) (facts : Fact → Prop) : RecursorRows.Buses where
  red := Core.Recursive.Red facts
  infer := Core.Recursive.Infer facts
  eq := Core.Recursive.DefEq facts
  stuck := Core.Recursive.Stuck facts
  natSafe := Core.Recursive.NatSafe facts
  etaMajor := Structure.EtaMajor ds.toDeclarations (Core.Recursive.DefEq facts) (Core.Recursive.Infer facts) (Core.Recursive.Red facts)
  stringExpansion := Core.Recursive.StringExpansion facts

inductive FullRow (s : Environment) (ds : RecursorRows.Declarations) (inputs : Fact → Prop) : Fact → Prop where
  | core {f : Fact} (row : Row s ds.toDeclarations inputs f) : FullRow s ds inputs f
  | iota {e t : Expr} (row : Iota.Reduction s ds (buses ds inputs) e t) :
      FullRow s ds inputs (.red e t)

  | quotient {k : QuotPin} {e t : Expr}
      (row : Quotient.Reduction s (Core.Recursive.Red inputs) (Core.Recursive.DefEq inputs) k e t) : FullRow s ds inputs (.red e t)

  | guard {w : Expr} {flag : Bool} (row : RecursorRows.Guard s ds (buses ds inputs) w flag) :
      FullRow s ds inputs (.stuck w flag)
end PriorCircuit
namespace CircuitProof
open PriorCircuit
private theorem typeRow {grade infer red : Expr → Expr → Prop} {c i : Nat} :
    Projection.TypeRow s pds grade infer red c i a b ↔
    ProjectionRows.TypeRowWith (fun _ _ _ _ _ _ => True) s pds grade infer red c i a b := by
  simp [Projection.TypeRow,ProjectionRows.TypeRowWith]

private theorem field {c i : Nat} : Projection.FieldRow pds c i a b ↔
    ProjectionRows.FieldRowWith (fun _ _ _ _ _ _ => True) pds c i a b := by
  simp [Projection.FieldRow,ProjectionRows.FieldRowWith]

private theorem structureEq {eq : Expr → Expr → Bool → Prop} {infer red : Expr → Expr → Prop} {norm : Expr → Nat → Prop} :
    Structure.Equality s pds eq infer red norm a b flag ↔
      ∃ kind, StructureRows.StructureEquality s pds eq infer red norm kind a b flag := by
  constructor
  · intro h
    cases h
    · refine ⟨.struct,?_⟩; apply StructureRows.EqualityWith.defeq_struct <;> first | assumption | trivial
    · refine ⟨.unit,?_⟩; apply StructureRows.EqualityWith.defeq_unit <;> first | assumption | trivial
  · rintro ⟨_,h⟩
    cases h
    · apply Structure.Equality.defeq_struct <;> assumption
    · apply Structure.Equality.defeq_unit <;> assumption

private theorem projection {red : Expr → Expr → Prop} {ex : String → Expr → Prop} :
    Projection.Reduction pds red ex a b ↔ ∃ kind, ProjectionRows.FieldReduction pds red ex kind a b := by
  constructor
  · intro h
    cases h
    · refine ⟨.field,?_⟩; apply ProjectionRows.ReductionWith.red_proj <;> first | assumption | (apply field.mp; assumption)
    · refine ⟨.string,?_⟩; apply ProjectionRows.ReductionWith.red_proj_string <;> first | assumption | (apply field.mp; assumption)
  · rintro ⟨_,h⟩
    cases h
    · apply Projection.Reduction.red_proj <;> first | assumption | (apply field.mpr; assumption)
    · apply Projection.Reduction.red_proj_string <;> first | assumption | (apply field.mpr; assumption)

theorem coreRow : PriorCircuit.Row s pds inputs f ↔ Core.Recursive.CoreRow s pds inputs f := by
  constructor <;> intro h
  · cases h with
    | base r => exact .base r
    | structureEq r => obtain ⟨_,row⟩ := structureEq.mp r; exact .structureEq row
    | projection r =>
      cases r with
      | reduction r => obtain ⟨_,row⟩ := projection.mp r; exact .reduce row
      | check r => cases r; apply Core.Recursive.RowWith.check_proj <;> first | assumption | (apply typeRow.mp; assumption)
      | infer r => cases r; apply Core.Recursive.RowWith.infer_proj <;> first | assumption | (apply typeRow.mp; assumption)
  · cases h with
    | base r => exact .base r
    | structureEq r => exact .structureEq (structureEq.mpr ⟨_,r⟩)
    | reduce r => exact .projection (.reduction (projection.mpr ⟨_,r⟩))
    | check_proj c i x t r cl => exact .projection (.check (.check_proj c i x t (typeRow.mpr r) cl))
    | infer_proj c i x t r cl => exact .projection (.infer (.infer_proj c i x t (typeRow.mpr r) cl))

private theorem eta : (PriorCircuit.buses ds inputs).etaMajor a b ↔ (Core.Recursive.buses ds inputs).etaMajor a b := by
  constructor <;> intro h <;> cases h
  · apply StructureRows.EtaMajorWith.eta_major <;> first | assumption | trivial
  · apply Structure.EtaMajor.eta_major <;> assumption

private theorem iota : Iota.Reduction s ds (PriorCircuit.buses ds inputs) a b ↔
    RecursorRows.IotaReduction s ds (Core.Recursive.buses ds inputs) a b := by
  constructor
  · intro h
    cases h
    case red_iota =>
      refine ⟨.ordinary,?_⟩
      apply RecursorRows.ReductionWith.red_iota <;> first | assumption | trivial
    case red_iota_succ =>
      refine ⟨.succ,?_⟩
      apply RecursorRows.ReductionWith.red_iota_succ <;> first | assumption | trivial
    case red_iota_k =>
      rename_i h _ _ _
      obtain ⟨rk,item,ty,fam,c,is,it,step,eq,ind,ord,sp,len⟩ := h
      refine ⟨.k,?_⟩
      apply RecursorRows.ReductionWith.red_iota_k <;> first | assumption | trivial
    case red_iota_eta =>
      refine ⟨.eta,?_⟩
      apply RecursorRows.ReductionWith.red_iota_eta <;> first | assumption | trivial | (apply eta.mp; assumption)
    case red_iota_string =>
      refine ⟨.string,?_⟩
      apply RecursorRows.ReductionWith.red_iota_string <;> first | assumption | trivial
  · rintro ⟨_,h⟩
    cases h
    case red_iota =>
      apply Iota.Reduction.red_iota <;> assumption
    case red_iota_succ =>
      apply Iota.Reduction.red_iota_succ <;> assumption
    case red_iota_k =>
      apply Iota.Reduction.red_iota_k <;> first | assumption | exact ⟨by assumption,by assumption,_,_,_,_,by assumption,by assumption,by assumption,by assumption,by assumption,by assumption,by assumption⟩
    case red_iota_eta =>
      apply Iota.Reduction.red_iota_eta <;> first | assumption | (apply eta.mpr; assumption)
    case red_iota_string =>
      apply Iota.Reduction.red_iota_string <;> assumption

private theorem quotient {k : QuotPin} {red : Expr → Expr → Prop} {eq : Expr → Expr → Bool → Prop} :
    PriorCircuit.Quotient.Reduction s red eq k a b ↔ QuotientRows.Reduction s red eq k a b := by
  constructor
  · intro h
    cases h with
    | @red_quot_lift w v _ _ re mk len lv ps fire cl =>
      obtain ⟨u,ar⟩ := (singletonArity _).mpr len
      exact .red_quot_lift w u v _ _ re mk ar lv ps fire trivial cl
    | red_quot_ind => apply QuotientRows.ReductionWith.red_quot_ind <;> assumption
  · intro h
    cases h with
    | @red_quot_lift w u v _ _ re mk ar lv ps fire _ cl =>
      exact .red_quot_lift w v _ _ re mk ((singletonArity _).mp ⟨u,ar⟩) lv ps fire cl
    | red_quot_ind => apply PriorCircuit.Quotient.Reduction.red_quot_ind <;> assumption

private theorem guard : RecursorRows.Guard s ds (PriorCircuit.buses ds inputs) a flag ↔
    RecursorRows.Guard s ds (Core.Recursive.buses ds inputs) a flag := by
  constructor <;> rintro ⟨tag,h⟩ <;> refine ⟨tag,?_⟩ <;> cases h <;>
    first | (apply RecursorRows.GuardAt.stuck_rec <;> assumption)
          | (apply RecursorRows.GuardAt.stuck_rec_one <;> assumption)
          | (apply RecursorRows.GuardAt.stuck_rec_opaque <;> assumption)

theorem fullRow : PriorCircuit.FullRow s ds inputs f ↔ Core.Recursive.FullRow s ds inputs f := by
  constructor <;> intro h
  · cases h with
    | core r => exact .core (coreRow.mp r)
    | iota r =>
      obtain ⟨_,r⟩ := iota.mp r
      exact .iota r
    | quotient r =>
      have q := quotient.mp r
      cases q with
      | red_quot_lift => apply Core.Recursive.FullRowWith.lift; apply QuotientRows.ReductionWith.red_quot_lift <;> assumption
      | red_quot_ind => apply Core.Recursive.FullRowWith.ind; apply QuotientRows.ReductionWith.red_quot_ind <;> assumption
    | guard r => exact .guard (guard.mp r)
  · cases h with
    | core r => exact .core (coreRow.mpr r)
    | iota r => exact .iota (iota.mpr ⟨_,r⟩)
    | lift r => exact .quotient (quotient.mpr r)
    | ind r => exact .quotient (quotient.mpr r)
    | guard r => exact .guard (guard.mpr r)

end CircuitProof
theorem circuitFull : Derivation (PriorCircuit.FullRow s ds) f ↔ Core.Recursive.Full s ds f :=
  ⟨derivations (fun _ _ => CircuitProof.fullRow.mp),derivations (fun _ _ => CircuitProof.fullRow.mpr)⟩

end VLean.CoreSoundness.Recursive.Migration
