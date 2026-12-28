/- Oracle semantics for a SWIRL circuit with or without recursive verification.
The checker reconstructs the boundary of the omitted AIRs. The prover cannot
supply balancing events on arbitrary buses. -/
import Spec.EndToEnd.Oracle
import Spec.Swirl.Recursive

set_option autoImplicit false
namespace VLean.EndToEnd
open Swirl

/-- Heights and public values in VK order, traces in modeled AIR order.
The omitted verifier can make unit lookup requests. The omitted permutation
table supplies inputs and signed counts only. The oracle supplies the outputs. -/
structure Witness where
  heights : List (Option Nat)
  publicValues : List (Array F)
  traces : List (Option Trace)
  requests : List Key
  providers : List (Block × F)

def provider (c : OracleCircuit) (row : Block × F) : OracleComp forwardSpec Event := do
  let ((left, right), count) := row
  let out ← raw (left, right)
  return ((c.compressBus, left.toList ++ right.toList ++ out.toList), count)

open scoped Classical in
/-- Each node separately satisfies SWIRL's shape, row and field balance checks. -/
noncomputable def checkRows (c : OracleCircuit) (params : Array F) (w : Witness)
    (inputs : List Event) : OracleComp forwardSpec Bool := do
  unless w.requests.length + w.providers.length ≤ c.stockLimit do return false
  let requests := w.requests.map fun k => (k, (1 : F))
  let providers ← w.providers.mapM (provider c)
  return decide (Swirl.Sat c.circuit params w.publicValues w.heights w.traces
    (inputs ++ (requests ++ providers)))

/-- A nonrecursive circuit omits only the permutation provider. -/
noncomputable def checkCircuit (c : OracleCircuit) (params : Array F) (w : Witness) :
    OracleComp forwardSpec Bool := do
  unless w.requests.isEmpty do return false
  checkRows c params w []

/-- The parent receives the children in proof order. Only the verifier's
unit lookup requests may be chosen by the witness. The export must keep
lookup buses disjoint from the authenticated inputs. -/
noncomputable def checkRecursive (c : RecursiveCircuit) (params : Array F)
    (children : List Child) (w : Witness) : OracleComp forwardSpec Bool := do
  let lookups := c.compressBus :: c.lookupBuses
  let ports := [c.pvBus, c.preHashBus] ++ c.cachePort.toList.map CachePort.bus
  unless (lookups ++ ports).Nodup do return false
  unless w.requests.all (fun k => lookups.contains k.1) do return false
  let some inputs := children.zipIdx.mapM (fun (child, i) => c.childEvents i child)
    | return false
  checkRows c.toOracleCircuit params w inputs.flatten

end VLean.EndToEnd
