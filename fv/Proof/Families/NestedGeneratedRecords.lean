import Spec.TermAdmission.Reserved
import Proof.Families.NestedLiteralWhnf

/-!
# The generated Nat and string records, as the nested helpers read them

The authenticated Nat and string records (`Reserved.generatedPoints`, `Reserved.generatedFamilies`) add
points and families to `Reserved.pointMatches` and `Reserved.blockMatches`. The nested helpers that
case on `Reserved.record` and `Reserved.familyRecord` read these positive facts of the tables, each a
finite check of the names:

* no generated family is named by a `Nat` operation, and none by a wrapper role name;
* no generated point is named `Nat.succ`, `Nat.zero` or `autoParam`;
* no generated family has a wrapper role name for its former or a constructor.
-/

set_option autoImplicit false
set_option maxRecDepth 100000
namespace VLean.FamilySoundness.NestedGeneratedRecords
open VLean.Core.Admission ConLeche VLean.Families.NestedLiteralWhnf

/-- The four wrapper role names. -/
def RoleName (k : ConLeche.Name) : Prop :=
  k = ConLeche.outParamName ∨ k = ConLeche.semiOutParamName ∨ k = ConLeche.optParamName ∨
    k = ConLeche.autoParamName

theorem generatedPoints_succ : (Reserved.generatedPoints.lookup natSuccName).isNone = true := by decide
theorem generatedPoints_zero : (Reserved.generatedPoints.lookup natZeroName).isNone = true := by decide
theorem generatedPoints_auto :
    (Reserved.generatedPoints.lookup ConLeche.autoParamName).isNone = true := by decide

theorem generatedFamilies_quot : (Reserved.generatedFamilies.lookup ConLeche.quotName).isNone = true := by decide
theorem generatedFamilies_natZero : (Reserved.generatedFamilies.lookup natZeroName).isNone = true := by decide

theorem generatedFamilies_natOp {k : ConLeche.Name} (h : NatOpName k) :
    Reserved.generatedFamilies.lookup k = none := by
  have : (Reserved.generatedFamilies.lookup k).isNone = true := by
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      decide
  simpa using this

theorem generatedFamilies_formers :
    Reserved.generatedFamilies.all (fun q =>
      q.1 != ConLeche.outParamName && q.1 != ConLeche.semiOutParamName &&
        q.1 != ConLeche.optParamName && q.1 != ConLeche.autoParamName &&
        q.2.former.1 != ConLeche.outParamName && q.2.former.1 != ConLeche.semiOutParamName &&
        q.2.former.1 != ConLeche.optParamName && q.2.former.1 != ConLeche.autoParamName &&
        q.2.constructors.all fun ct => ct.1 != ConLeche.outParamName &&
          ct.1 != ConLeche.semiOutParamName && ct.1 != ConLeche.optParamName &&
          ct.1 != ConLeche.autoParamName) = true := by decide

end VLean.FamilySoundness.NestedGeneratedRecords
