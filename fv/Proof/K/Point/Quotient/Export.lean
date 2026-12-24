import Proof.K.Point.Quotient.Setup
import Proof.K.Judgment.Fact

/-! The declaration slot and import meaning of an AIR 211 CORE export. -/

set_option autoImplicit false
namespace VLean.K.Point.Quotient

open Swirl J0 Expressions ExportCore Judgment Core.Families

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events out : List Event}
  {route : Route} {a : Air} {r : Frame} {bus : Nat} {index : F} {core : Digest}
  {arena : Nat → Vector F 8} {log : Log} {d : Decoders} {refs : References} {Γ : Context}

/-- The quotient provider reads the slot whose address appears in its CORE entry. -/
theorem slot_of_provider (inventory : checkInventory key = true)
    (judgments : JudgmentRouting.checkInventory key = true)
    (ranks : Ranks.checkProviderInventory key = true)
    (declarations : Constants.checkDeclarationRanks key = true)
    (batch : Batch key params pvs heights traces events)
    (replay : SetupReplay arena params log) (member : a ∈ key.circuit.airs)
    (provider : ProviderRow route a params r out events bus index core)
    (air : route.air = 211) :
    ∃ kind rest,
      ((7, cell r.cur route.occurrence :: kind :: cell r.cur 21 :: cell r.cur 22 :: rest),
        (1 : F)) ∈ events ∧ rest.drop 12 = (route.entry params r).address := by
  obtain ⟨i, rfl⟩ := route_cases provider.listed air
  have premises := premises_of_provider inventory declarations batch
    (Routing.of_batch batch judgments ranks) member provider.active
  refine ⟨cell r.cur 20, L.cols r.cur 23 20, premises.own, ?_⟩
  have address : (L.cols r.cur 23 20).drop 12 = (Limbs.row 35).read params r := by
    rw [read_row]
    rfl
  rw [address, premises.address, member_address replay, entry_address]

end VLean.K.Point.Quotient

#print axioms VLean.K.Point.Quotient.slot_of_provider
