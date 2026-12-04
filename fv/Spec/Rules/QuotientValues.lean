/-
Full values of Eq and the four kernel quotient declarations. The quotient
templates are the expressions in vlean-hash/src/quotient.rs::build. The Eq
member uses the declaration in tests/lean/QuotBase.ndjson, with block-relative
and interface-relative occurrences as in vlean-import/src/lib.rs::block_infos.
-/
import Spec.Rules.AdmissionValues

set_option autoImplicit false
namespace VLean.AdmissionSoundness.QuotientPackage
open VLean.AdmissionRules

-- Four circuit roles. Quot.sound is an axiom and has no quotient admission row.
inductive Part where | former | ctor | lift | ind deriving DecidableEq

def kind : Part → Cell | .former => 7 | .ctor => 8 | .lift => 9 | .ind => 10
-- Mirror of the de Bruijn expressions and positional universes in
-- crates/vlean-hash/src/quotient.rs::build at c192d6dd.
private def b := Expr.bvar
private def app := Expr.app
private def pi := Expr.pi
private def su := Expr.sort (.param 0)
private def sv := Expr.sort (.param 1)
private def prop := Expr.sort .zero
private def relation := pi (b 0) (pi (b 1) prop)
private def bind (body : Expr) := pi su (pi relation body)
private def q (quot α r : Nat) := app (app (.const quot [.param 0]) (b α)) (b r)
private def respects (eq : Nat) := pi (b 3) (pi (b 4) (pi (app (app (b 4) (b 1)) (b 0))
  (app (app (app (.const eq [.param 1]) (b 4)) (app (b 3) (b 2))) (app (b 3) (b 1)))))
def template (eq quot mk : Nat) : Part → Expr
  | .former => bind su
  | .ctor => bind (pi (b 1) (q quot 2 1))
  | .lift => bind (pi sv (pi (pi (b 2) (b 1)) (pi (respects eq) (pi (q quot 4 3) (b 3)))))
  | .ind => bind (pi (pi (q quot 1 0) prop)
      (pi (pi (b 2) (app (b 1) (app (app (app (.const mk [.param 0]) (b 3)) (b 2)) (b 0))))
        (pi (q quot 3 2) (app (b 2) (b 0)))))

def index : Part → Cell | .former => 0 | .ctor => 1 | .lift => 2 | .ind => 3
def arity : Part → Cell | .lift => 2 | _ => 1

def eqName : ConLeche.Name := .str .anonymous "Eq"
def memberName : Part → ConLeche.Name
  | .former => .str .anonymous "Quot"
  | .ctor => .str (.str .anonymous "Quot") "mk"
  | .lift => .str (.str .anonymous "Quot") "lift"
  | .ind => .str (.str .anonymous "Quot") "ind"

def eqType : Expr := pi su (pi (b 0) (pi (b 1) prop))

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

def eqAddress : Value :=
  let n := Value.name eqName
  let refl := Value.name (.str eqName "refl")
  let spec := Value.record .indSpec [1] [n,eqTypeValue,refl,reflType (.self 0 [.param 0])]
  let block := Value.record .addrBlock [1,2,1] [spec]
  let former := Value.record .infoInd [1,2,1,1,0] [n,eqTypeValue]
  let ctor := Value.record .infoCtor [1,2,0] [refl,reflType (refConst 0 0)]
  let rule := Value.record .recRule [0] [reference 1,recBody]
  let recursor := Value.record .infoRec [2,2,1,1,1,1,1] [.name (.str eqName "rec"),recType,rule]
  let item := fun role info => Value.record .memberInterface [role,0,0] [info]
  let interfaces := Value.record .memberInterfaces [3] [item 0 former,item 1 ctor,item 2 recursor]
  Value.record .addrMember [0,0,0] [Value.record .blockInterface [] [block,interfaces]]

def memberAddress (k : Part) : Value :=
  Value.record .quotientMember [index k] [Value.record .quotientPackage [] [eqAddress]]

def eqDeclaration := Value.declaration eqName 4 1 false eqAddress
def memberDeclaration (k : Part) :=
  Value.declaration (memberName k) (kind k) (arity k) false (memberAddress k)

def typeValue (k : Part) : Value :=
  Value.ofTerm (fun i => if i = 0 then eqDeclaration else if i = 1 then memberDeclaration .former
    else memberDeclaration .ctor) (template 0 1 2 k)

def memberCore (k : Part) : Value :=
  Value.record .core [] [memberAddress k,Value.record .quotientInfo [arity k] [typeValue k],Value.axioms []]

end VLean.AdmissionSoundness.QuotientPackage
