/-
The public declarations selected by vlean-hash/src/reserved.rs at c192d6dd.
The type component uses hierarchical constant names and positional universes.
The signatures occur in tests/lean/{KernelNames,NatArithmetic,Step6String,
QuotBase}.ndjson. The slot-store reservation separately checks the declaration
address, which includes the body of a definition or its inductive block.
-/
import Spec.Rules.QuotientValues

set_option autoImplicit false
namespace VLean.AdmissionRules

def kernelName (spelling : String) : ConLeche.Name :=
  (spelling.splitOn ".").foldl ConLeche.Name.str .anonymous

structure Signature where
  name : ConLeche.Name
  kind : Cell
  universes : Cell
  type : Value
  deriving DecidableEq

namespace Reserved
private def sig (name : String) (kind u : Cell) (type : Value) : Signature :=
  ⟨kernelName name,kind,u,type⟩
private def head (n : String) (us : List Level := []) : Value := .constant (.name (kernelName n)) us
private def b (k : Nat) : Value := .leaf (.bvar k)
private def sortU : Value := .leaf (.sort (.param 0))
private def type0 : Value := .leaf (.sort (.succ .zero))
private def nat := head "Nat"
private def list (k : Nat) := (head "List" [.param 0]).app (b k)

def annotations : List (Signature × Nat) := [
  (sig "optParam" 1 1 (sortU.pi ((b 0).pi sortU)),2),
  (sig "autoParam" 1 1 (sortU.pi ((head "Lean.Syntax").pi sortU)),2),
  (sig "outParam" 1 1 (sortU.pi sortU),1),
  (sig "semiOutParam" 1 1 (sortU.pi sortU),1)]

def naturalPrimitives : List Signature :=
  (["add","sub","mul","div","mod","gcd","pow","beq","ble","land","lor","xor","shiftLeft","shiftRight"].map
    fun n => sig ("Nat." ++ n) 1 0 (nat.pi (nat.pi (if n = "beq" ∨ n = "ble" then head "Bool" else nat)))) ++
    [sig "Nat.succ" 5 0 (nat.pi nat)]

open VLean.AdmissionSoundness.QuotientPackage in
def declarations : List Signature := naturalPrimitives ++ annotations.map Prod.fst ++ [
  sig "Nat" 4 0 type0, sig "Nat.zero" 5 0 nat, sig "Bool.true" 5 0 (head "Bool"),
  sig "Bool.false" 5 0 (head "Bool"), sig "String" 4 0 type0,
  sig "String.ofList" 1 0 (((head "List" [.zero]).app (head "Char")).pi (head "String")),
  sig "Char" 4 0 type0, sig "Char.ofNat" 1 0 (nat.pi (head "Char")),
  sig "List.nil" 5 1 ((Value.leaf (.sort (.succ (.param 0)))).pi (list 0)),
  sig "List.cons" 5 1 ((Value.leaf (.sort (.succ (.param 0)))).pi ((b 0).pi ((list 1).pi (list 2)))),
  sig "Eq" 4 1 eqTypeValue, sig "eagerReduce" 1 1 (sortU.pi ((b 0).pi (b 1)))] ++
  [.former,.ctor,.lift,.ind].map (fun k => ⟨memberName k,kind k,arity k,
    Value.ofTerm (fun i => .name (if i = 0 then eqName else if i = 1 then memberName .former
      else memberName .ctor)) (template 0 1 2 k)⟩)

end Reserved
end VLean.AdmissionRules
