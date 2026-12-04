import Spec.CoreSoundness.Model
import Spec.Rules.ProjectionRows

set_option autoImplicit false
namespace VLean.CoreSoundness
open VLean.Core

structure ProjectionAgreement (ds : ProjectionRows.Declarations) (names : Names)
    (env : ConLeche.Env) : Prop where
  -- IndData identifies an unindexed single-constructor family. CtorOf and CtorData
  -- identify its constructor and arities. Slot.u supplies the table's universe count.
  tableLookup : ∀ c k np nf q recFlag, ds.indData c np 0 1 recFlag → ds.ctorOf k c 0 →
    ds.ctorData k np nf q → ∃ tbl, env.findTable? (names.constant c) = some tbl ∧
      tbl.ctor = names.constant k ∧ tbl.numParams = np ∧ tbl.numFields = nf ∧
      tbl.levelParams.length = ds.universeCount c

-- The two projection reduction rows share the field selection after major preparation.
def ProjectionField (ds : ProjectionRows.Declarations) (c i : Nat) (major out : Expr) : Prop :=
  ∃ (k np nf q recFlag : Nat) (us : List Level) (args : List Expr),
    ds.ctorData k np nf q ∧ i < nf ∧
    -- added: select constructor ordinal zero in CtorOf.
    ds.ctorOf k c 0 ∧ Spine major (.const k us) args ∧
    Get args (np + i) out ∧
    -- added: the projection table exists for an unindexed family with one constructor.
    ds.indData c np 0 1 recFlag ∧
    -- added: the argument array saturates the constructor.
    args.length = np + nf ∧
    -- added: the constructor levels have the family's universe arity.
    us.length = ds.universeCount c

inductive ProjectionReduction (s : Environment) (ds : ProjectionRows.Declarations) : Expr → Expr → Prop where
  | red_proj (c i : Nat) (x major out : Expr) (step : x = major ∨ Red s x major)
      (row : ProjectionField ds c i major out) (closed : closedPair (.proj c i x) out) :
      ProjectionReduction s ds (.proj c i x) out
  | red_proj_string (c i : Nat) (x expanded major out : Expr) (str : String)
      (literal : x = .strLit str ∨ Red s x (.strLit str)) (expand : StringExpansion s str expanded)
      (step : expanded = major ∨ Red s expanded major) (row : ProjectionField ds c i major out)
      (closed : closedPair (.proj c i x) out) : ProjectionReduction s ds (.proj c i x) out

end VLean.CoreSoundness
