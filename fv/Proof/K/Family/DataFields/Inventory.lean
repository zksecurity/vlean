import Proof.K.Slot.FamilyIds.Arity
import Proof.K.Family.DataRank.Inventory

/-! Every register that provides IndData (bus 84) or CtorData (bus 85), with
its message. Two of them are on the import rows of AIRs 54 and 55. The other
ten are on the grouped rows that declare the inductive type or constructor.
The values in a message are the fields of the INFO header that the same row
hashes, or that the interface row of the member hashes for it. -/

set_option autoImplicit false
namespace VLean.K.Family.DataFields
open Swirl J0 Expressions ExportCore

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit

/-- A provider of a data message: the AIR and its selector, the register of
the slot's CORE, the column of the slot, the values, the rank, and the
column of the multiplicity. -/
structure Source where
  air : Nat
  gate : Nat
  register : Nat
  bus : Nat
  slot : Nat
  values : List Swirl.Expr
  rank : Swirl.Expr
  mult : Nat

def imports : List Source :=
  [⟨54, 0, 15, 84, 1, [c 68, c 71, c 74, c 77], k 0, 78⟩,
    ⟨55, 0, 13, 85, 1, [c 68, c 71], k 0, 74⟩]

def locals : List Source :=
  [⟨212, 0, 141, 84, 29, [c 223, c 114, c 66, c 434], c 372, 767⟩,
    ⟨212, 1, 320, 85, 166, [c 283, c 117], c 424, 785⟩,
    ⟨213, 0, 60, 84, 8, [k 0, k 0, k 0, k 0], c 68, 431⟩,
    ⟨213, 1, 142, 84, 8, [k 0, k 0, c 36, c 204], c 97, 446⟩,
    ⟨213, 2, 225, 84, 8, [k 0, k 0, c 36, c 206], c 97, 462⟩,
    ⟨214, 0, 55, 85, 13, [k 0, k 0], c 21, 550⟩,
    ⟨214, 1, 128, 85, 13, [k 0, k 1], c 21, 559⟩,
    ⟨214, 2, 202, 85, 13, [k 0, k 1], c 22, 568⟩,
    ⟨242, 52, 1930, 84, 74, [c 142, c 178, c 181, c 223], c 236, 607⟩,
    ⟨242, 54, 2148, 85, 74, [c 158, c 152], c 258, 620⟩]

def sources : List Source := imports ++ locals

/-- The identifier, the values and the rank. -/
def Source.message (s : Source) : List Swirl.Expr := c s.slot :: (s.values ++ [s.rank])

def Source.interaction (s : Source) : Interaction := ⟨s.bus, s.message, .neg (c s.mult), 0⟩

/-- INFO_IND and INFO_CTOR. -/
def tagOf (bus : Nat) : F := if bus = 84 then 68 else 69

/-- The data message of `bus` has the values `values`. The INFO header has
them after the tag and the universe count, and zeros up to width eight. -/
def header (bus : Nat) (universes : F) (values : List F) : Digest :=
  tagOf bus :: universes :: (values ++ List.replicate (6 - values.length) 0)

/-- The import row opens the CORE of its slot, and the slot has the address
in this CORE. The import need not provide the CORE to another row. -/
def importRow (a : Air) (route : Route) : Bool :=
  a.interactions.contains (Slot.importRequest route) &&
    route.compressions.all (fun reg => decide (a.interactions[reg.1]? = some reg.2)) &&
    a.interactions.any (Slot.tiesSlot a route)

/-- The two buses have only the listed providers, and each one is silent on
rows without its selector. -/
def checkInventory (key : OracleCircuit) : Bool :=
  (key.circuit.airs.all fun a => a.interactions.all fun it =>
    !DataRank.dataBus it.bus || Range.requestCountBit a.zeros it.count ||
      sources.any fun s => a.id == s.air && it == s.interaction &&
        DataRank.inactive a.zeros (c s.gate) s.mult) &&
  key.circuit.airs.all fun a => Slot.importRoutes.all fun route =>
    a.id != route.air || !imports.any (·.air == route.air) || importRow a route

/-! ## The tables agree -/

/-- The header of the interface that a grouped row hashes for its export. -/
def Source.planned (s : Source) (route : Route) (q : GroupedExport.Plan) : Bool :=
  route.air == s.air && route.gateCol == s.gate && route.occurrence == s.slot &&
    q.tag == tagOf s.bus && q.fields == s.values ++ List.replicate (6 - s.values.length) (k 0)

/-- Every local provider is on the row of a grouped export. -/
theorem local_routes : locals.all (fun s => routes.any fun route =>
    route.register == s.register && route.bus == 45 && [212, 213, 214, 242].contains route.air &&
      (GroupedExport.plan route.air route.register).any (s.planned route)) = true := by decide

/-- Every import provider is on an import route, with the header of its
interface opening. -/
theorem import_routes : imports.all (fun s => Slot.importRoutes.any fun route =>
    route.air == s.air && route.gateCol == 0 && s.gate == 0 && route.occurrence == s.slot &&
      Slot.Kind.code route == DataRank.kindOf s.bus &&
      (Slot.Interface.plan route.air).any fun p => p.tag == tagOf s.bus &&
        p.fields == s.values ++ List.replicate (6 - s.values.length) (k 0)) = true := by decide

/-- The place that publishes a member has the header of its export. -/
def fitsPlace (route : Route) (q : GroupedExport.Plan) (p : Slot.FamilyIds.Place) : Bool :=
  p.air == route.air && p.gate == route.gateCol && p.slot == route.occurrence &&
    p.fields == c q.arity :: q.fields && p.role != 2 && q.tag == (if p.role = 0 then 68 else 69) &&
    match route.computation with
    | .chain _ (.row address) _ _ _ => p.address == address
    | _ => false

/-- An export of an inductive type or constructor has a place, and it closes
its interface on the row. -/
theorem planned_places : (routes.filter fun route => [212, 213, 214, 242].contains route.air).all
    (fun route => GroupedExport.interfaceTag route == 70 ||
      (GroupedExport.plan route.air route.register).any fun q => q.closes route && q.tag != 70 &&
        Slot.FamilyIds.places.any (fitsPlace route q)) = true := by decide

end VLean.K.Family.DataFields
