import Proof.K.Slot.FamilyIds.Inventory
import Proof.K.Family.RecData.Request

/-! The registers behind the fields of a recursor in its interface root.

A row that declares a recursor provides the fields of the member once on bus
133. The interface row AIR 75 reads them into the header of the interface and
starts a chain of rules on bus 135, which AIR 72 continues. `Slot.FamilyIds`
lists every register of that bus, but it does not say that the two providers
exist, because the universe count and the name come from the record of the
slot. The other fields come from the row that starts the chain, so here the
two providers are checked as well. -/

set_option autoImplicit false
namespace VLean.K.Family.RecFields
open Swirl
open LevelNorm (Member)
open Slot.FamilyIds (Place places give rulesGive ruleGive rules recursor)
open RecData (Provider)

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit

/-- The two providers of the chain of rules. -/
def gives : List (Member × List Swirl.Expr) := [(recursor.rule, rulesGive), (rules, ruleGive)]

/-- The interface row starts the chain of its rules, and a rule row continues
it, each with one provision. -/
def checkGives (key : OracleCircuit) : Bool :=
  gives.all fun (m, message) =>
    (key.circuit.airs[m.air]?).any fun a => a.interactions.contains (give 135 message)

/-- The declaration row behind a local provider of recursor data. It gives the
member the recursor role and the counts and the K flag of the provider. -/
theorem place_of_provider {p : Provider} (here : p ≠ .imported) :
    ∃ q ∈ places, q.air = p.air ∧ q.gate = p.gate ∧ q.slot = p.slot ∧ q.role = 2 ∧
      ∃ universes count, q.fields = [universes, p.numParams, p.numIndices, p.numMotives, p.numMinors,
        p.isK, count] := by
  cases p
  case imported => exact absurd rfl here
  case ordinary => exact ⟨places[1], List.getElem_mem _, rfl, rfl, rfl, rfl, _, _, rfl⟩
  case empty => exact ⟨places[4], List.getElem_mem _, rfl, rfl, rfl, rfl, _, _, rfl⟩
  case positive => exact ⟨places[6], List.getElem_mem _, rfl, rfl, rfl, rfl, _, _, rfl⟩
  case prop => exact ⟨places[8], List.getElem_mem _, rfl, rfl, rfl, rfl, _, _, rfl⟩
  case original => exact ⟨places[12], List.getElem_mem _, rfl, rfl, rfl, rfl, _, _, rfl⟩
  case auxiliary => exact ⟨places[14], List.getElem_mem _, rfl, rfl, rfl, rfl, _, _, rfl⟩

/-- Every declaration row has an export route with its gate, slot and address. -/
theorem route_of_place : ∀ q ∈ places, ∃ route ∈ ExportCore.routes, route.air = q.air ∧
    route.gateCol = q.gate ∧ route.occurrence = q.slot ∧ route.bus = 45 ∧
    route.air ∈ [212, 213, 214, 242] ∧
    ∀ params r, (route.entry params r).address = ExportCore.rowDigest r q.address := by
  have table : places.all (fun q => ExportCore.routes.any fun route =>
      route.air == q.air && route.gateCol == q.gate && route.occurrence == q.slot && route.bus == 45 &&
        [212, 213, 214, 242].contains route.air && match route.computation with
          | .chain _ (.row address) _ _ _ => address == q.address
          | _ => false) = true := by decide
  intro q among
  obtain ⟨route, listed, fits⟩ := List.any_eq_true.mp (List.all_eq_true.mp table q among)
  simp only [Bool.and_eq_true, beq_iff_eq] at fits
  obtain ⟨⟨⟨⟨⟨air, gate⟩, slot⟩, bus⟩, grouped⟩, address⟩ := fits
  refine ⟨route, listed, air, gate, slot, bus, List.contains_iff_mem.mp grouped, fun params r => ?_⟩
  unfold ExportCore.Route.entry
  split at address
  · rename_i computation
    rw [beq_iff_eq] at address
    simp only [computation, ExportCore.read_row, address]
  · contradiction

end VLean.K.Family.RecFields
