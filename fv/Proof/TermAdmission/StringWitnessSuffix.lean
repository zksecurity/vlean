/- The final String declarations and literal rows of the exact admitted history.
   The preceding map and flatMap stages are joined by the concrete history. -/
import Proof.TermAdmission.StringWitnessEncode
import Proof.StringCertificate.Coverage
import Proof.Families.NestedLiteralRules

set_option autoImplicit false
namespace VLean.TermAdmission.StringWitnessSuffix
open Core Core.Admission Core.Families
open Core.Families.Example.Natural (L)
open StringWitness (ofListPoint)

structure FinalTypes (G : Context) : Prop where
  char : G.1.constType 201 0 (.sort L) 0
  list : G.1.constType 200 1 Example.ListStringSlots.formerType 0
  bytes : G.1.constType 203 0 (.sort L) 0
  eq : G.1.constType 170 1 QuotientPackage.eqType 0
  utf8 : G.1.constType 363 0 StringWitnessEncode.type 0

def vf := StringWitnessValidity.block
def sf := WitnessStringFamilies.block false

theorem validityStep {G : Context} {roles : Roles} {ann : Nat → Option Nat} (s : FinalTypes G)
    (bytes : ann 203 = none) (list : ann 200 = none) (eq : ann 170 = none) :
    FamilyStep roles ann G vf (published roles G vf) :=
  StringWitnessValidity.familyStep _ _ ⟨s.bytes,s.list,s.char,s.eq,s.utf8⟩ bytes list eq

theorem stringStep {G : Context} {roles : Roles} {ann : Nat → Option Nat}
    (bytes : G.1.constType 203 0 (.sort L) 0)
    (valid : G.1.constType 204 0 StringWitnessValidity.formerType 0)
    (noByte : ann 203 = none) (noValid : ann 204 = none) :
    FamilyStep roles ann G sf (published roles G sf) :=
  WitnessStringFamilies.familyStep _ _ ⟨bytes,valid⟩ noByte noValid

theorem validation {G : Context} (s : FinalTypes G)
    (v : G.1.constType 204 0 StringWitnessValidity.formerType 0) : StringWitnessEncode.Validation G :=
  ⟨s.list,s.char,s.utf8,v⟩

theorem literalRows {G : Context} (s : StringWitness.LiteralSlots G) :
    Core.Check G.1 G.2 (.strLit "λ") StringWitness.stringType ∧
    Core.Infer G.1 G.2 (.strLit "λ") StringWitness.stringType ∧
    Core.Recursive.StringExpansion (Core.Recursive.Full G.1 G.2) "λ" StringWitness.expanded ∧
    Core.DefEq G.1 G.2 (.strLit "λ") StringWitness.expanded true :=
  ⟨StringWitness.lambdaChecks s,StringWitness.lambdaInfers s,
    StringWitness.lambdaExpands s,StringWitness.lambdaEqual s⟩

end VLean.TermAdmission.StringWitnessSuffix
