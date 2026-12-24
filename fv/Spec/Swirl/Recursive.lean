/-
Data supplied by a verifier-key export. Bus numbers and the location of
the cached child DAG belong to the key. Message formats and the rule for
wiring verified public values are shared by all recursive circuits.
-/
import Spec.Swirl.Expr

set_option autoImplicit false
namespace VLean.Swirl

structure OracleCircuit where
  circuit : Circuit
  compressBus : Nat
  /-- The exporter must bound all shared lookup requests and providers of
  the omitted AIRs. Too small a bound would exclude real witnesses. -/
  stockLimit : Nat

/-- The single cached commitment exposed by a child, when present. -/
structure CachePort where
  bus : Nat
  air : Nat
  localIdx : Nat
  globalIdx : Nat

structure RecursiveCircuit extends OracleCircuit where
  pvBus : Nat
  preHashBus : Nat
  cachePort : Option CachePort
  /-- Besides compression, the buses where the omitted verifier may issue
  unit requests. The exporter must check the register inventory and signs. -/
  lookupBuses : List Nat

/-- Transcript-bound data exposed by a verified child, in AIR order. -/
structure Child where
  publicValues : List (Array F)
  cache : Option (Vector F 8)
  preHash : Vector F 8

/-- Net contribution of the recursive verifier after internal reads.
One send for each actual child limb, indexed by proof slot, AIR and column. -/
def RecursiveCircuit.pvEvents (c : RecursiveCircuit) (slot : Nat)
    (values : List (Array F)) : List Event :=
  values.zipIdx.flatMap fun (pv, air) =>
    pv.toList.zipIdx.map fun (v, j) =>
      ((c.pvBus, [ofNat slot, ofNat air, ofNat j, v]), 1)

/-- The cache slot must be present exactly when the child frame declares it. -/
def RecursiveCircuit.childEvents (c : RecursiveCircuit) (slot : Nat) (child : Child) :
    Option (List Event) := do
  let cache ← match c.cachePort, child.cache with
    | none, none => some []
    | some port, some d =>
      let pos := [ofNat slot, ofNat port.air, ofNat port.localIdx, ofNat port.globalIdx]
      some [((port.bus, pos ++ d.toList), (1 : F))]
    | _, _ => none
  return c.pvEvents slot child.publicValues ++ cache ++
    [((c.preHashBus, ofNat slot :: child.preHash.toList), 1)]

/-- Public part of checkShape when there is no extracted witness. An
optional AIR can be absent, in which case its public vector is empty. -/
def Circuit.matchesPublicValues (c : Circuit) (values : List (Array F)) : Bool :=
  c.shapes.length == values.length &&
    (c.shapes.zip values).all fun (shape, pv) =>
      pv.size == shape.arity || (!shape.required && pv.isEmpty)

end VLean.Swirl
