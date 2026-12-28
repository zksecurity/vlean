import Proof.K.Slot.ImportValue.Opening
import Proof.K.Judgment.Delta.Value

/-! The row answering ConstValue opens the imported definition's value.
Its own CORE request identifies the earlier entry used by that answer. -/

set_option autoImplicit false
namespace VLean.K.Slot
open Swirl J0 Expressions ExportCore

private def importValueRoute : Route := importRoutes[1]

private theorem importValueRoute_mem : importValueRoute ∈ importRoutes :=
  List.getElem_mem (by decide)

private def checkImportValueAir (a : Air) : Bool :=
  Interface.checkValueOpening a &&
    importValueRoute.compressions.all (fun reg => decide (a.interactions[reg.1]? = some reg.2)) &&
    a.interactions.any (tiesSlot a importValueRoute)

/-- Check the INFO and CORE compression chains and the slot address
constraints on the AIR that answers imported ConstValue lookups. -/
def checkImportValue (key : OracleCircuit) : Bool :=
  key.circuit.airs.all fun a => a.id != 51 || checkImportValueAir a

/-- The active AIR 51 provider binds the expression index in its unit
value hash request to the value digest of the earlier definition entry. -/
theorem value_of_import {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
    {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
    {a : Air} {r : Frame} {out : List Event} {id value : F}
    {arena : Nat → Vector F 8} {log : Log} {valid : Entry → Prop} {d : Decoders} {refs : References}
    (batch : Batch key params pvs heights traces events) (checked : checkImportValue key = true)
    (replay : SetupReplay arena params log) (compress : UnitCompressLogged log events)
    (good : ¬Bad log) (prior : ImportsBacked log valid events)
    (external : OpenExpr.ExternalReads d refs log traces events)
    (provider : Judgment.Delta.ImportedValue key params events id value a r out) :
    ∃ (e : Entry) (arity : F) (tyDigest valDigest : Digest),
      valid e ∧ e.address = Address.read traces id ∧
      ValueOpening log e.info arity tyDigest valDigest ∧
      readDigest log refs valDigest = readExpr d traces value := by
  have inv := List.all_eq_true.mp checked _ provider.source.member
  rw [provider.source.airId] at inv
  simp only [bne_self_eq_false, Bool.false_or, checkImportValueAir, Bool.and_eq_true] at inv
  obtain ⟨⟨info, calls⟩, tied⟩ := inv
  have slot : cell r.cur importValueRoute.occurrence = id := by
    obtain ⟨_, _, _, eq⟩ := provider.source.matched
    exact (List.cons.inj (congrArg (fun event : Event => event.1.2) eq)).1
  have core : ((41, id :: importValueRoute.output.read params r), (1 : F)) ∈ events :=
    provider.importCore
  have backed : Backed log valid (importValueRoute.output.read params r) := prior.1 _ core
  have opened := Route.opens_of_row provider.source.accepted provider.source.included
    (route := importValueRoute) provider.source.live rfl
    (fun reg mem => decide_eq_true_eq.mp (List.all_eq_true.mp calls _ mem))
    (fun _ => source_quotient (bus := 27) importValueRoute_mem)
    (.of_replay layout_checked replay) compress
  have address := address_of_slot (bus := 27) batch replay importValueRoute_mem
    provider.source.accepted provider.source.included provider.source.live slot (List.any_eq_true.mp tied)
  have readValue := (external.closed provider.valueHash).eq
  have opening := Interface.value_opening info compress provider.source.accepted
    provider.source.included provider.source.live
  have infoDigest : (importValueRoute.entry params r).info = Point.digest r 50 := by
    change (Limbs.row 50).read params r = Point.digest r 50
    exact read_row params r 50
  exact ⟨importValueRoute.entry params r, cell r.cur 25, Point.digest r 26, Point.digest r 68,
    backed.read good opened, address.symm, infoDigest ▸ opening, readValue⟩

end VLean.K.Slot
