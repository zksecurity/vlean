/- Read the installed projection table at the unindexed single-constructor family. -/
import Proof.CoreSoundness.Agreements.Environment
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

end VLean.CoreSoundness
