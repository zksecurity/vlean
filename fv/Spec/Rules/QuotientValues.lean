/-
Full values of Eq and the four kernel quotient declarations. The quotient
templates are the expressions in vlean-hash/src/quotient.rs::build. The Eq
member uses the declaration in tests/lean/QuotBase.ndjson, with block-relative
and interface-relative occurrences as in vlean-import/src/lib.rs::block_infos.
-/
import Spec.Rules.AdmissionValues
import Spec.Rules.QuotientDeclarations

set_option autoImplicit false
namespace VLean.AdmissionSoundness.QuotientPackage
open VLean.AdmissionRules

def kind : Part → Cell | .former => 7 | .ctor => 8 | .lift => 9 | .ind => 10
def index : Part → Cell | .former => 0 | .ctor => 1 | .lift => 2 | .ind => 3
def arity : Part → Cell | .lift => 2 | _ => 1

private def v (k : Nat) : Value := .leaf (.bvar k)
private def sort (u : Nat) : Value := .leaf (.sort (.param u))
private def eqApplied (eq : Value) (x y z : Nat) := ((eq.app (v x)).app (v y)).app (v z)
private def reflType (eq : Value) := (sort 0).pi ((v 0).pi (eqApplied eq 1 0 0))

private def reference (role : Cell) := Value.record .memberReference [role,0,0] []
private def refConst (role : Cell) (u : Nat) := Value.constant (reference role) [.param u]
private def eqMotive := (v 1).pi ((eqApplied (refConst 0 1) 2 1 0).pi (sort 0))
private def eqMinor := ((v 0).app (v 1)).app (((refConst 1 1).app (v 2)).app (v 1))
private def recType := (sort 1).pi ((v 0).pi (eqMotive.pi (eqMinor.pi
    ((v 3).pi ((eqApplied (refConst 0 1) 4 3 0).pi (((v 3).app (v 1)).app (v 0)))))))
private def recBody := (sort 1).lam ((v 0).lam (eqMotive.lam (eqMinor.lam (v 0))))

def eqTypeValue := Value.ofTerm (fun _ => .name eqName) eqType

def eqBlock : FamilyBlock :=
  ⟨1,2,[⟨eqName,eqTypeValue,[(.str eqName "refl",reflType (.self 0 [.param 0]))]⟩]⟩

def eqInterfaces : Value :=
  let n := Value.name eqName
  let refl := Value.name (.str eqName "refl")
  let former := Value.record .infoInd [1,2,1,1,0] [n,eqTypeValue]
  let ctor := Value.record .infoCtor [1,2,0] [refl,reflType (refConst 0 0)]
  let rule := Value.record .recRule [0] [reference 1,recBody]
  let recursor := Value.record .infoRec [2,2,1,1,1,1,1] [.name (.str eqName "rec"),recType,rule]
  let item := fun role info => Value.record .memberInterface [role,0,0] [info]
  Value.record .memberInterfaces [3] [item 0 former,item 1 ctor,item 2 recursor]

def eqAddress : Value :=
  Value.record .addrMember [0,0,0] [Value.record .blockInterface [] [eqBlock.value,eqInterfaces]]

def memberAddress (k : Part) : Value :=
  Value.record .quotientMember [index k] [Value.record .quotientPackage [] [eqAddress]]

def typeValue (k : Part) : Value :=
  Value.ofTerm (fun i => if i = 0 then eqAddress else if i = 1 then memberAddress .former
    else memberAddress .ctor) (template 0 1 2 k)

def memberCore (k : Part) : Value :=
  Value.record .core [] [memberAddress k,Value.record .quotientInfo [arity k] [typeValue k],Value.axioms []]

end VLean.AdmissionSoundness.QuotientPackage
