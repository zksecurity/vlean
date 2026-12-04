/-
Projection cursor, result, typing and reduction rows.
Rust: rule/projection.rs Rule::projection_cursor, Rule::projection_result,
Rule::projection_type and Rule::projection_reduction; rule/string.rs Rule::string_major;
rule.rs Rule::typing and Rule::reduction.
Inspected at commit 389aed5b5bdb9a10866cd2b34c4df5e8040c3b5c.
Assume validated rows, ranged arithmetic and prefix-ordered argument lists.
Declaration and recursive buses are inputs. Provider equality preserves a required
shared rank. Optional reads allow equality after decoding distinct identifiers.
Recursive contains the projection guards and congruence row. Substitution contains the
four projection substitution rows. Both projection typing grades and both reductions
use the shared recursive buses.
-/
import Spec.Rules.Strings
import Spec.Rules.LevelOrder
set_option autoImplicit false
namespace VLean.Core.ProjectionRows

structure Declarations where
  -- Slot.u in the validated slot table. The IndData recursion field is raw.
  universeCount : Nat → Nat
  ctorOf : Nat → Nat → Nat → Prop
  indData : Nat → Nat → Nat → Nat → Nat → Prop
  ctorData : Nat → Nat → Nat → Nat → Prop

-- projection_sort obtains a sort from inference and an optional reduction.
def SortFlag (infer red : Expr → Expr → Prop) (e : Expr) (proof : Bool) : Prop :=
  ∃ (ty : Expr) (l : Level), infer e ty ∧ (ty = .sort l ∨ red ty (.sort l)) ∧ l.isZero = proof

inductive Cursor (infer red : Expr → Expr → Prop) (c : Nat) (x : Expr) (np : Nat)
    (prop : Bool) (t : Expr) : List Expr → Expr → Prop where
  -- rule/projection.rs Rule::projection_cursor("cursor-nil")
  | proj_cursor_nil : Cursor infer red c x np prop t [] t
  -- rule/projection.rs Rule::projection_cursor("cursor-param")
  | proj_cursor_param (p : List Expr) (arg a b out : Expr)
      (previous : Cursor infer red c x np prop t p (.pi a b)) (param : p.length < np)
      (inst : Inst b [arg] 0 out) : Cursor infer red c x np prop t (p ++ [arg]) out
  -- rule/projection.rs Rule::projection_cursor("cursor-proof")
  | proj_cursor_proof (p : List Expr) (a b out : Expr)
      (previous : Cursor infer red c x np prop t p (.pi a b)) (field : np ≤ p.length)
      (isProp : prop = true) (domain : SortFlag infer red a true)
      (inst : Inst b [.proj c (p.length - np) x] 0 out) :
      Cursor infer red c x np prop t (p ++ [.proj c (p.length - np) x]) out
  -- rule/projection.rs Rule::projection_cursor("cursor-field")
  | proj_cursor_field (p : List Expr) (a b out : Expr)
      (previous : Cursor infer red c x np prop t p (.pi a b)) (field : np ≤ p.length)
      (independent : prop = true → b.lbr = 0) (inst : Inst b [.proj c (p.length - np) x] 0 out) :
      Cursor infer red c x np prop t (p ++ [.proj c (p.length - np) x]) out

inductive Result (infer red : Expr → Expr → Prop) (c : Nat) (x family t : Expr)
    (args : List Expr) (np : Nat) : Expr → Prop where
  -- rule/projection.rs Rule::projection_result(true) for "result-proof"
  | proj_result_proof (a b : Expr) (sort : SortFlag infer red family true)
      (cursor : Cursor infer red c x np true t args (.pi a b)) (field : SortFlag infer red a true) :
      Result infer red c x family t args np a
  -- rule/projection.rs Rule::projection_result(false) for "result-data"
  | proj_result_data (a b : Expr) (sort : SortFlag infer red family false)
      (cursor : Cursor infer red c x np false t args (.pi a b)) : Result infer red c x family t args np a

-- projection_type checks the universe count, field index, constructor ordinal,
-- family spine, and number of fields before the selected one. LInstS substitutes
-- into the constructor template. The selected grade types the major and an optional
-- reduction exposes the family. IndData gives the parameter and index counts.
-- Provider q supplies both the field count in CtorData and the template in
-- ConstType. Result walks the parameters and earlier fields to the selected type.
abbrev TypeCondition := Nat → Nat → Expr → List Level → List Expr → List Expr → Prop

def TypeRowWith (guard : TypeCondition) (env : Environment) (ds : Declarations) (typing infer red : Expr → Expr → Prop)
    (c i : Nat) (x out : Expr) : Prop :=
  ∃ (ty family ctorTy shifted : Expr) (k nf q : Nat) (recFlag : Nat) (us : List Level)
    (params indices fields : List Expr), us.length = ds.universeCount c ∧ i < nf ∧
    ds.ctorOf k c 0 ∧ Spine family (.const c us) (params ++ indices) ∧ fields.length = i ∧
    LInstS ctorTy us shifted ∧ typing x ty ∧ (ty = family ∨ red ty family) ∧
    ds.indData c params.length indices.length 1 recFlag ∧ ds.ctorData k params.length nf q ∧
    env.constType k us.length ctorTy q ∧ Result infer red c x family shifted (params ++ fields) params.length out ∧
    guard c i ctorTy us params indices

-- projection_reduction checks the selected field; the full constructor arity is not checked.
abbrev FieldCondition := Nat → Nat → Nat → Nat → List Level → List Expr → Prop

def FieldRowWith (guard : FieldCondition) (ds : Declarations) (c i : Nat) (major out : Expr) : Prop :=
  ∃ (k np nf j q : Nat) (us : List Level) (args : List Expr), ds.ctorData k np nf q ∧
    i < nf ∧ ds.ctorOf k c j ∧ Spine major (.const k us) args ∧ Get args (np + i) out ∧ guard c j np nf us args

inductive ReductionKind where
  | field | string

inductive ReductionWith (guard : FieldCondition) (ds : Declarations) (red : Expr → Expr → Prop) (expansion : String → Expr → Prop) :
    ReductionKind → Expr → Expr → Prop where
  -- rule/projection.rs Rule::projection_reduction(false), rule.rs Rule::conclusion
  | red_proj (c i : Nat) (x major out : Expr) (step : x = major ∨ red x major)
      (row : FieldRowWith guard ds c i major out) (closed : closedPair (.proj c i x) out) :
      ReductionWith guard ds red expansion .field (.proj c i x) out
  -- rule/projection.rs Rule::projection_reduction(true), rule/string.rs Rule::string_major, rule.rs Rule::conclusion
  | red_proj_string (c i : Nat) (x expanded major out : Expr) (s : String)
      (literal : x = .strLit s ∨ red x (.strLit s)) (expand : expansion s expanded)
      (step : expanded = major ∨ red expanded major) (row : FieldRowWith guard ds c i major out)
      (closed : closedPair (.proj c i x) out) : ReductionWith guard ds red expansion .string (.proj c i x) out

abbrev Reduction := ReductionWith (fun _ _ _ _ _ _ => True)

end VLean.Core.ProjectionRows
