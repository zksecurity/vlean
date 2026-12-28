import Proof.K.Slot.Owner
import Proof.K.Address
import Proof.K.ExportCore
import Proof.K.ExportCore.SetupReplay

/-! Each declaration lookup has a source in this batch. The local case
uses the same CORE computation as a potential export. The import case
additionally requires a lookup of the computed CORE in the imports trace. -/

set_option autoImplicit false
namespace VLean.K.Slot
open Swirl Expressions ExportCore

/-- Only the 11 import-opening rows need a new layout. Local declarations
already have their exact CORE registers in the export inventory. -/
def importRoutes : List Route :=
  [⟨50, 10, 41, 1, 134, 0, .chain 7 (.row 34) (.row 50) (.row 42) 108⟩,
   ⟨51, 12, 41, 1, 158, 0, .chain 9 (.row 34) (.row 50) (.row 42) 132⟩,
   ⟨52, 10, 41, 1, 134, 0, .chain 7 (.row 34) (.row 50) (.row 42) 108⟩,
   ⟨53, 8, 41, 1, 118, 0, .chain 5 (.row 34) (.row 50) (.row 42) 92⟩,
   ⟨54, 15, 41, 1, 129, 0, .chain 12 (.row 34) (.row 50) (.row 42) 103⟩,
   ⟨55, 13, 41, 1, 125, 0, .chain 10 (.row 34) (.row 50) (.row 42) 99⟩,
   ⟨56, 21, 41, 1, 145, 0, .chain 18 (.row 34) (.row 50) (.row 42) 119⟩] ++
  (List.range 4).map fun i =>
    ⟨211, 231 + 11 * i, 41, 10, 305 + 4 * i, 6 + i,
      .chain (228 + 11 * i) (.row 43) (.row 59) (.row 51) 77⟩

def sources (bus : Nat) : List Route :=
  if bus = 27 then importRoutes else routes.filter (fun r => r.bus == 45)

/-- Quotient addresses are looked up through the reserved-name slots.
The corresponding CORE uses a second reference to the same setup node. -/
def slotLimbs (route : Route) : Limbs :=
  match route.computation with
  | .chain _ address _ _ _ => address
  | .quotient slot =>
    .params (if slot = 1744 then 1392 else if slot = 1824 then 1424
      else if slot = 1904 then 1456 else 1488)

def importRequest (route : Route) : Interaction :=
  ⟨41, .cur route.occurrence :: route.output.exprs, .cur route.gateCol, 1⟩

def tiesSlot (a : Air) (route : Route) (slot : Interaction) : Bool :=
  match slot.message with
  | [] => false
  | id :: fields =>
    slot.bus == 7 && id == .cur route.occurrence && slot.count == .cur route.gateCol &&
      Address.tied a slot.count (slotLimbs route).exprs (fields.drop 15)

def fits (a : Air) (it : Interaction) (route : Route) : Bool :=
  match it.count, it.message with
  | .neg (.cur mult), id :: _ =>
    a.id == route.air && id == .cur route.occurrence &&
      a.zeros.contains ({route with countCol := mult} : Route).inactive &&
      (it.bus != 27 || a.interactions.contains (importRequest route)) &&
      route.compressions.all (fun reg => decide (a.interactions[reg.1]? = some reg.2)) &&
      a.interactions.any (tiesSlot a route)
  | _, _ => false

def checkSources (key : OracleCircuit) : Bool :=
  key.circuit.airs.all fun a =>
    a.interactions.all fun it =>
      if it.bus == 26 || it.bus == 27 then
        if it.weight == 1 then Range.requestCountBit a.zeros it.count
        else (sources it.bus).any (fits a it)
      else true

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {a : Air} {r : Frame} {out : List Event} {id : F} {route : Route}
  {log : J0.Log} {arena : Nat → Vector F 8} {bus : Nat} {rest : List F}

theorem source_quotient (listed : route ∈ sources bus) {slot : Nat}
    (comp : route.computation = .quotient slot) : slot ∈ [1744,1824,1904,1984] := by
  let allowed (q : Route) := match q.computation with
    | .chain .. => true
    | .quotient i => decide (i ∈ [1744,1824,1904,1984])
  have all : (sources bus).all allowed = true := by
    unfold sources
    split <;> decide
  simpa only [allowed, comp, decide_eq_true_eq] using List.all_eq_true.mp all route listed

set_option maxRecDepth 8192 in
theorem slot_address (replay : SetupReplay arena params log) (listed : route ∈ sources bus) :
    (slotLimbs route).read params r = (route.entry params r).address := by
  unfold slotLimbs Route.entry
  cases h : route.computation with
  | chain => rfl
  | quotient slot =>
    have known := source_quotient listed h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at known
    rw [read_params]
    have same (i j node : Nat) (u : SetupData.roots[i]? = some node)
        (v : SetupData.roots[j]? = some node) :
        paramDigest params (16*i) = paramDigest params (16*j) :=
      (root_digest replay u).trans (root_digest replay v).symm
    rcases known with rfl | rfl | rfl | rfl
    · exact same 87 107 8721 (by decide) (by decide)
    · exact same 89 112 8724 (by decide) (by decide)
    · exact same 91 117 8728 (by decide) (by decide)
    · exact same 93 122 8732 (by decide) (by decide)

end VLean.K.Slot
