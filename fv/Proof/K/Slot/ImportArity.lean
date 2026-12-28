import Proof.K.Slot.Kind.Import

/-! Even when an import leaves its local type unopened, the slot arity
is checked against the earlier entry. Its type digest need not identify
the term in the local type column until a ConstType request uses it. -/

set_option autoImplicit false
namespace VLean.K.Slot
open Swirl J0 Expressions ExportCore
open private import_layout from Proof.K.Slot.BoundOpening

def importArityEq (route : Route) : Swirl.Expr :=
  .mul (.cur route.gateCol)
    (.sub (.cur (route.occurrence + 2)) (.cur (route.occurrence + 24)))

def checkImportArities (key : OracleCircuit) : Bool :=
  key.circuit.airs.all fun a => importRoutes.all fun route =>
    a.id != route.air || a.zeros.contains (importArityEq route)

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events out : List Event}
  {a : Air} {r : Frame} {id kind arity : F} {tail : List F} {route : Route}
  {log : Log} {arena : Nat → Vector F 8}

theorem SourceRow.import_arity (source : SourceRow key params events 27 id [] route a r out)
    (batch : Batch key params pvs heights traces events) (inv : Kind.checkImports key = true)
    (arities : checkImportArities key = true)
    (slot : ((7, id :: kind :: arity :: tail), (1 : F)) ∈ events) :
    arity = cell r.cur (route.occurrence + 24) := by
  have listed : route ∈ importRoutes := source.listed
  have record := List.all_eq_true.mp (List.all_eq_true.mp inv a source.member) route listed
  have eq := List.all_eq_true.mp (List.all_eq_true.mp arities a source.member) route listed
  simp only [source.airId, bne_self_eq_false, Bool.false_or, Bool.and_eq_true,
    List.contains_iff_mem] at record eq
  have zero := L.row_zero source.accepted eq
  simp only [importArityEq, total, source.live, Fin.one_mul] at zero
  have sent := source.included _ (L.row_emit source.accepted record.1.1)
  simp only [emit, Kind.record, List.map_map, Function.comp_def, total, source.live] at sent
  change ((7, cell r.cur route.occurrence :: cell r.cur (route.occurrence + 1) ::
    cell r.cur (route.occurrence + 2) :: L.cols r.cur (route.occurrence + 3) 21), (1 : F)) ∈ events at sent
  rw [source.slot] at sent
  obtain ⟨_, balance, ext⟩ := batch.balance
  have same := Stores.lookup_agree batch.decoded batch.stores batch.evaluation balance ext
    (by decide) slot sent
  exact (List.cons.inj (List.cons.inj same).2).1.trans (sub_eq_zero.mp zero)

theorem SourceRow.import_opening (source : SourceRow key params events 27 id [] route a r out)
    (batch : Batch key params pvs heights traces events) (inv : Kind.checkImports key = true)
    (arities : checkImportArities key = true)
    (headers : Interface.checkInventory key = true)
    (quotients : Interface.checkQuotients key = true)
    (replay : SetupReplay arena params log) (compress : UnitCompressLogged log events)
    (chain : Interface.RecChain log events)
    (slot : ((7, id :: kind :: arity :: tail), (1 : F)) ∈ events) :
    TypeOpening log (route.entry params r).info arity ((importTypeDigest route).read params r) := by
  have on := source.live
  rw [source.import_arity batch inv arities slot, importTypeDigest]
  rcases import_layout (params := params) (r := r) source.listed with
    ⟨occ, gate, eq, p, plan⟩ | ⟨air, occ, eq, i, hi, gate⟩
  · have layout := List.all_eq_true.mp headers _ source.member
    rw [source.airId, plan] at layout
    rw [gate] at on
    rw [occ, eq, read_row, read_row]
    exact Interface.Plan.opening (p := p) layout compress source.accepted source.included on chain
  · rw [gate] at on
    rw [occ, eq]
    exact Interface.quotient_opening quotients replay source.member (source.airId.trans air)
      source.accepted hi on

end VLean.K.Slot
