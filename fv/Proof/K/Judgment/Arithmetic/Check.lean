import Proof.K.Judgment.Arithmetic.Implicit

/-! The AxiomSet requests and empty digest polynomials of the implicit
primitives on the decoded candidate, with a negative control for each. -/

set_option autoImplicit false
namespace VLean.K.Judgment.Arithmetic
open Swirl

local notation "c" => Swirl.Expr.cur

private def edit (key : OracleCircuit) (id : Nat) (f : Air → Air) : OracleCircuit :=
  { key with circuit := { key.circuit with
      airs := key.circuit.airs.map fun a => if a.id == id then f a else a } }

/-- For every site: drop each empty digest polynomial, drop the AxiomSet
request, read the record of another slot field, and gate the request with
another selector. -/
def checkImplicitMutations (key : OracleCircuit) : Bool :=
  sites.all fun s =>
    let air := s.member.air
    let rewrite (f : Interaction → Interaction) := edit key air fun a =>
      { a with interactions := a.interactions.map fun i =>
          if s.empty.reads.contains i then f i else i }
    (s.empty.zeros.length == 8 && s.empty.zeros.all fun z =>
      !checkImplicit (edit key air fun a => { a with zeros := a.zeros.erase z })) &&
    (s.empty.reads.length == 1 && s.empty.reads.all fun i =>
      !checkImplicit (edit key air fun a => { a with interactions := a.interactions.erase i })) &&
    !checkImplicit (rewrite fun i => { i with message := c (s.slot + 7) :: i.message.tail }) &&
    !checkImplicit (rewrite fun i => { i with count := c (s.member.selector + 1) })

#guard sites.length = 8
#guard Generated.candidateCircuit.any fun key => checkImplicit key && checkImplicitMutations key

end VLean.K.Judgment.Arithmetic
