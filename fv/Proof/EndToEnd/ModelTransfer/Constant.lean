import Proof.TermAdmission.PublicSupport

/-! Match a modeled constant to a consumer constant at the level of the
public con-leche clauses. The universe parameters are paired by position.
A constant-name renaming acts on the entire record, including rule terms. -/

set_option autoImplicit false
namespace VLean.EndToEnd
open ConLeche TermAdmission TermAdmission.PublicRename

/-- Canonical representatives for the two pieces of export metadata that
can differ across this boundary without affecting `ModelOf`. -/
def eraseModelMetadata : ConstantInfo → ConstantInfo
  | .defnInfo cv value _ => .defnInfo cv value .abbrev
  | .indInfo cv _ => .indInfo cv {}
  | k => k

theorem modelOf_eraseModelMetadata {V : Type _} [SetTheory V]
    (model : Name → List Nat → V) (k : ConstantInfo) :
    ModelOf model (eraseModelMetadata k) ↔ ModelOf model k := by
  cases k <;> rfl

/-- Equate the two records after mapping names from the history to the
consumer, with a separate positional universe renaming for this constant.
Keep the declaration kind, the type, any definition body, and the entire
ordered recursor rule list, including constructor names, field counts and
right-hand sides. -/
structure ConstantMatch (names : Name → Name) (source target : ConstantInfo) : Prop where
  levelsDefined : LevelsDefined source
  sourceDistinct : source.toConstantVal.levelParams.Nodup
  targetDistinct : target.toConstantVal.levelParams.Nodup
  arity : source.toConstantVal.levelParams.length = target.toConstantVal.levelParams.length
  record : eraseModelMetadata (renameConstantInfo names
      (renameParams source.toConstantVal.levelParams target.toConstantVal.levelParams) source) =
    eraseModelMetadata target

/-- Transfer the complete `ModelOf` clause. The recursor case of
`modelOf_rename` transports each `RuleHolds` via its generated ι equation.
The renaming fixes the implicit references to equality and literal constructors. -/
theorem ConstantMatch.modelOf_iff {V : Type _} [SetTheory V] {names : Name → Name}
    {source target : ConstantInfo} {model consumer : Name → List Nat → V}
    (matchRecord : ConstantMatch names source target)
    (eqFixed : names eqName = eqName) (litFixed : LitFixed names)
    (reads : ReadsAs names model consumer) :
    ModelOf consumer target ↔ ModelOf model source := by
  have inj : ParamsInj
      (renameParams source.toConstantVal.levelParams target.toConstantVal.levelParams) source :=
    fun _ hp _ hq same =>
      renameParams_injective matchRecord.sourceDistinct matchRecord.targetDistinct
        matchRecord.arity hp hq same
  rw [← modelOf_eraseModelMetadata consumer target, ← matchRecord.record,
    modelOf_eraseModelMetadata]
  exact modelOf_rename _ eqFixed litFixed reads source matchRecord.levelsDefined inj

#print axioms ConstantMatch.modelOf_iff

end VLean.EndToEnd
