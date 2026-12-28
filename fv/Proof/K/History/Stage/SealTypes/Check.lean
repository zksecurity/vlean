import Proof.K.History.Stage.SealTypes.Inventory
import Proof.K.CandidateSlots

/-! The inventory of declared slots and provisional types on the candidate
circuit, with mutation controls. Every provider, and every constraint and
request that the inventory lists for it, is removed once. In each provider the
column of the last rank is also replaced, and one unlisted provider is added on
each bus. -/

set_option autoImplicit false
namespace VLean.K.History.Stage.SealTypes
open Swirl
open LevelNorm (Member)

private def edit (key : OracleCircuit) (id : Nat) (f : Air → Air) : OracleCircuit :=
  { key with circuit := { key.circuit with airs := key.circuit.airs.map fun a => if a.id == id then f a else a } }

private def drop (it : Interaction) (a : Air) : Air :=
  { a with interactions := a.interactions.filter (· != it) }

/-- The provider with another column for its last rank. -/
private def moved (it : Interaction) (a : Air) : Air :=
  { a with interactions := a.interactions.map fun x =>
      if x == it then { it with message := it.message.dropLast ++ [.cur 0] } else x }

private def mutations : List (Nat × String × (Air → Air)) :=
  (declared ++ provisional).flatMap fun m =>
    [(m.air, s!"bus {m.bus} provider {m.air}/{m.mult} removed", drop m.provider),
      (m.air, s!"bus {m.bus} provider {m.air}/{m.mult} with another rank", moved m.provider)] ++
    m.reads.map (fun it => (m.air, s!"row {m.air}/{m.selector} without a request on bus {it.bus}", drop it)) ++
    m.zeros.map (fun z => (m.air, s!"row {m.air}/{m.selector} without a constraint",
      fun a => { a with zeros := a.zeros.filter (· != z) }))

/-- Providers that the inventory does not list. -/
private def foreign : List (Nat × String × (Air → Air)) :=
  [(212, "ordinary former on bus 130", fun a =>
      { a with interactions := (via Family.Seal.member 130 764
        [.cur 22, .cur 29, .cur 257, .cur 372]).provider :: a.interactions }),
    (242, "nested type on bus 130", fun a =>
      { a with interactions := (via Nested.Publication.publishType 130 605
        [.cur 67, .cur 184, .cur 67, .cur 236]).provider :: a.interactions }),
    (214, "unlisted slot on bus 26", fun a =>
      { a with interactions := (via Family.Seal.ctor 26 789 [.cur 13, .cur 20]).provider :: a.interactions })]

def checkConcrete (key : OracleCircuit) : IO Unit := do
  unless checkInventory key do throw (IO.userError "K provisional type inventory mismatch")
  for (id, label, f) in mutations ++ foreign do
    let some original := key.circuit.airs.find? (·.id == id) | throw (IO.userError s!"Missing AIR {id}")
    let altered := f original
    if altered.zeros == original.zeros && altered.interactions == original.interactions then
      throw (IO.userError s!"Mutation left AIR {id} unchanged ({label})")
    if checkInventory (edit key id f) then
      throw (IO.userError s!"K provisional type inventory accepted: {label}")
  IO.println s!"Matched {declared.length} providers of declared slots and {provisional.length} of provisional \
    types in candidateCircuit and rejected {(mutations ++ foreign).length} mutations"

end VLean.K.History.Stage.SealTypes
