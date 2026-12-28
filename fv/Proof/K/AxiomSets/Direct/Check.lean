import Proof.K.AxiomSets.Direct.Layout

/-! Negative controls on the decoded candidate. Every read and every equation
of a site is needed for the match, a read of another set is not accepted in
place of the reserved empty one, and no other row may answer the buses. -/

set_option autoImplicit false
namespace VLean.K.AxiomSets.DirectSupport
open Swirl

local notation "c" => Swirl.Expr.cur

private def edit (key : OracleCircuit) (id : Nat) (f : Air → Air) : OracleCircuit :=
  { key with circuit := { key.circuit with
      airs := key.circuit.airs.map fun a => if a.id == id then f a else a } }

private def dropZero (key : OracleCircuit) (id : Nat) (e : Swirl.Expr) : OracleCircuit :=
  edit key id fun a => { a with zeros := a.zeros.filter (· != e) }

private def redirect (key : OracleCircuit) (id : Nat) (old : Interaction) (new : List Interaction) :
    OracleCircuit :=
  edit key id fun a => { a with
    interactions := a.interactions.flatMap fun i => if i == old then new else [i] }

/-- The rows that publish a member, with their sites. -/
def publishers : List (LevelNorm.Member × List Site) :=
  [(Family.Empty.rule, emptySites), (Family.Constructors.admDirect, directSites),
    (Family.Constructors.admProp, propSites), (Family.Constructors.nullary, nullarySites),
    (Family.Constructors.unary, unarySites), (Family.Constructors.field, fieldSites)]

/-- For one site: each equation deleted, each read deleted, and each read
directed to the set in column 1. -/
def siteMutations (key : OracleCircuit) (m : LevelNorm.Member) (s : Site) : List OracleCircuit :=
  (s.zeros m.selector).map (dropZero key m.air) ++
  (s.reads m.selector).flatMap fun it =>
    [redirect key m.air it [], redirect key m.air it [{ it with message := c 1 :: it.message.drop 1 }]]

/-- The field type: its set read, and the comparison with the setup digest. -/
def fieldMutations (key : OracleCircuit) : List OracleCircuit :=
  redirect key 214 (setAt 3 (c 12) 124) [] ::
    (equalWords (c 3) 126 fun i => .param (352 + 2 * i)).map (dropZero key 214)

/-- A further row that answers one of the three buses. -/
def foreignProviders (key : OracleCircuit) : List OracleCircuit :=
  [51, 52, 54].map fun bus => edit key 19 fun a =>
    { a with interactions := ⟨bus, [], .neg (c 0), 0⟩ :: a.interactions }

def mutations (key : OracleCircuit) : List OracleCircuit :=
  (publishers.flatMap fun (m, sites) => sites.flatMap (siteMutations key m)) ++
    fieldMutations key ++ foreignProviders key

/-- The candidate passes and every mutation of it is rejected. -/
def checkMutations (key : OracleCircuit) : Bool :=
  checkInventory key && (mutations key).all fun mutated => !checkInventory mutated

set_option maxHeartbeats 0 in
#guard Generated.candidateCircuit.any checkMutations

/-- Nine sites with twelve changes each, nine changes to the field type and
three foreign providers. -/
example (key : OracleCircuit) : (mutations key).length = 120 := rfl

end VLean.K.AxiomSets.DirectSupport
