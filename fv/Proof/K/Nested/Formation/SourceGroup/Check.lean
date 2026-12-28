import Proof.K.Nested.Formation.SourceGroup.Inventory

/-! The inventory of the block specification prefix on a concrete key, with
mutation controls. The match needs every listed constraint and request, the
multiplicity gate and the provider of AIR 208, and it allows no other provider
and no request with an unchecked count on bus 250. -/

set_option autoImplicit false
namespace VLean.K.Nested.Formation.SourceGroup
open Swirl

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit

private def edit (key : OracleCircuit) (air : Nat) (f : Air → Air) : OracleCircuit :=
  { key with circuit := { key.circuit with
      airs := key.circuit.airs.mapIdx fun i a => if i = air then f a else a } }

private def change (p : Interaction → Bool) (f : Interaction → Interaction) (a : Air) : Air :=
  { a with interactions := a.interactions.map fun it => if p it then f it else it }

private def silence (p : Interaction → Bool) : Air → Air :=
  change p fun it => { it with count := .lit 0 }

private def remove (z : Swirl.Expr) (a : Air) : Air := { a with zeros := a.zeros.filter (· != z) }

private def register (it : Interaction) (a : Air) : Air :=
  { a with interactions := a.interactions ++ [it] }

private def mutations : List (Nat × String × (Air → Air)) :=
  (prefixRow.zeros.zipIdx.map fun (z, n) => (208, s!"constraint {n} removed", remove z)) ++
  (prefixRow.reads.zipIdx.map fun (it, n) => (208, s!"request {n} silenced", silence (· == it))) ++
  [(208, "multiplicity gate removed", remove prefixRow.off),
    (208, "provider silenced", silence (· == prefixRow.provider)),
    (208, "provider without its index",
      change (· == prefixRow.provider) fun it => { it with message := it.message.eraseIdx 3 }),
    (208, "provider of the previous state",
      change (· == prefixRow.provider) fun it =>
        { it with message := [c 1, c 2, c 3, c 4] ++ cols 26 }),
    (208, "header with another tag",
      change (· == headerRequest) fun it =>
        { it with message := it.message.map fun e => if e == k 52 then k 53 else e }),
    (208, "header without the member count",
      change (· == headerRequest) fun it =>
        { it with message := it.message.map fun e => if e == c 3 then k 0 else e }),
    (208, "previous state at the same index",
      change (· == priorRequest) fun it =>
        { it with message := it.message.map fun e => if e == .add (k (-1)) (c 4) then c 4 else e }),
    (208, "previous state with another count",
      change (· == priorRequest) fun it =>
        { it with message := it.message.map fun e => if e == c 3 then c 2 else e }),
    (208, "compression of another digest",
      change (· == compressRequest) fun it =>
        { it with message := it.message.map fun e => if e == c 34 then c 35 else e }),
    (208, "prefix row under another identifier", fun a => { a with id := 207 }),
    (0, "another provider on bus 250", register ⟨250, [], .neg (c 0), 0⟩),
    (239, "a request on bus 250 with a doubled count",
      change (·.bus == 250) fun it => { it with count := .add it.count it.count })]

/-- The number of rejected mutations, or the label of one that is accepted. -/
def tryMutations (key : OracleCircuit) : Except String Nat := do
  for (air, label, f) in mutations do
    let some original := key.circuit.airs[air]? | throw s!"missing table {air}"
    let altered := f original
    if altered.id == original.id && altered.zeros == original.zeros &&
        altered.interactions == original.interactions then
      throw s!"no change: {label}"
    if checkInventory (edit key air f) then throw s!"accepted: {label}"
  return mutations.length

/-- The tables with a request on bus 250. -/
def readers (key : OracleCircuit) : List Nat :=
  (key.circuit.airs.filter fun a => a.interactions.any fun it => it.bus == 250 && it.weight == 1).map
    (·.id)

def checkConcrete (key : OracleCircuit) : IO Unit := do
  unless checkInventory key do
    throw (IO.userError "K block specification prefix inventory mismatch")
  unless readers key == [208, 239] do
    throw (IO.userError s!"K block specification prefix has other readers: {readers key}")
  match tryMutations key with
  | .error label =>
    throw (IO.userError s!"K block specification prefix mutation control failed: {label}")
  | .ok tried =>
    IO.println s!"Matched the block specification prefix row of AIR 208 with readers \
      {readers key} and rejected {tried} mutations"

end VLean.K.Nested.Formation.SourceGroup
