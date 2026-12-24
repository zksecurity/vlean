import Proof.K.Family.Constructors

/-! Changes to the decoded candidate that the inventories of the direct
constructor loop reject: every polynomial and every request that they list is
needed for the match, and no other row may answer their buses. -/

set_option autoImplicit false
namespace VLean.K.Family.Constructors
open Swirl

/-- Every bus of this family with the rows that answer it. -/
def allBuses : List (Nat × List LevelNorm.Member) :=
  buses ++ [(63, closeMembers), (64, localsMembers), (106, tailMembers)]

private def withAir (key : OracleCircuit) (index : Nat) (a : Air) : OracleCircuit :=
  { key with circuit := { key.circuit with airs := key.circuit.airs.set index a } }

/-- The number of listed constraints of a row, and whether the row stops
matching when any one of them is deleted. -/
private def tight (a : Air) (m : LevelNorm.Member) : Nat × Bool :=
  (m.zeros.length + m.reads.length + 1,
    m.zeros.all (fun z => !m.matches { a with zeros := a.zeros.filter (· != z) }) &&
    m.reads.all (fun i => !m.matches { a with interactions := a.interactions.filter (· != i) }) &&
    !m.matches { a with zeros := a.zeros.filter (· != m.off) })

/-- The number of deletions tried, when every one of them is rejected and a
further provider of each bus is rejected too. -/
def checkMutations (key : OracleCircuit) : Option Nat := do
  let mut tried := 0
  for (bus, members) in allBuses do
    for m in members do
      let a ← key.circuit.airs[m.air]?
      let (count, rejected) := tight a m
      guard rejected
      tried := tried + count
    let first ← key.circuit.airs[0]?
    let other : Interaction := ⟨bus, [], .cur 0, 0⟩
    guard !(Judgment.Normal.checkBus (withAir key 0 { first with interactions := other :: first.interactions })
      bus members)
    tried := tried + 1
  return tried

end VLean.K.Family.Constructors
