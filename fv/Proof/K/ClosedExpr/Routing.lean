import Proof.K.ClosedExpr.Inventory
import Proof.K.OpenExpr.Rows

set_option autoImplicit false
namespace VLean.K.ClosedExpr
open Swirl J0

def UnitRequest (events : List Event) (id : F) (digest : Digest) : Prop :=
  ((29, id :: digest), (1 : F)) ∈ events

/-- An evaluated row that supplies the requested expression digest. -/
structure ProviderRow (key : OracleCircuit) (params : Array F) (pvs : List (Array F))
    (traces : List (Option Trace)) (events : List Event)
    (k : Kind) (a : Air) (trace : Trace) (pv : Array F) (j : Nat) (out : List Event)
    (id : F) (digest : Digest) : Prop where
  airAt : key.circuit.airs[k.air]? = some a
  traceAt : traces[k.air]? = some (some trace)
  publicAt : pvs[k.air]? = some pv
  rowIndex : j < trace.size
  registered : k.provider ∈ a.interactions
  accepted : row a params (frameAt trace pv j) = some out
  included : ∀ e ∈ out, e ∈ events
  live : cell (frameAt trace pv j).cur 0 = 1
  idEq : id = cell (frameAt trace pv j).cur 1
  digestEq : digest = L.cols (frameAt trace pv j).cur k.output 8
  received : ∃ m : F, m ≠ 0 ∧ m ≠ 1 ∧
    emit params (frameAt trace pv j) k.provider = ((29, id :: digest), m)

theorem provider_of_request {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
    {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
    {id : F} {digest : Digest} (batch : Expressions.Batch key params pvs heights traces events)
    (checked : checkInventory key = true) (sent : UnitRequest events id digest) :
    ∃ k a trace pv j out,
      ProviderRow key params pvs traces events k a trace pv j out id digest := by
  have layout := (Generated.decodeCheckedKernel_iff.mp batch.decoded).1
  have cover := (Generated.decodeCircuitChecked_iff.mp layout).2
  obtain ⟨boundary, balanced, boundaryBus⟩ := batch.balance
  obtain ⟨m, hm, notZero, notOne⟩ :=
    Stores.match_local balanced (Generated.event_bound layout batch.evaluation)
      boundaryBus (by decide : 29 ≠ 2) sent
  obtain ⟨index, a, trace, pv, j, out, it, airAt, traceAt, pvAt, hj, accepted, registered, eq⟩ :=
    Stores.event_origin batch.evaluation hm
  rcases inventory_at checked (List.mem_of_getElem? airAt) registered
    (congrArg (fun e : Event => e.1.1) eq) with bit | ⟨k, idAt, rfl⟩
  · have count := Range.requestCountBit_sound bit (row_total accepted).1
    rw [show total params (frameAt trace pv j) it.count = m from congrArg Prod.snd eq] at count
    exact (count.elim notZero notOne).elim
  · have indexEq := (HeightLimit.covers_at cover airAt).1.symm.trans idAt
    subst index
    obtain ⟨out', accepted', included⟩ :=
      Range.evaluated_row batch.evaluation airAt traceAt pvAt hj
    have same := Option.some.inj (accepted'.symm.trans accepted)
    subst out'
    have shape := (Bool.and_eq_true_iff.mp
      (Bool.and_eq_true_iff.mp (row_inventory checked airAt)).1).1
    have off := List.contains_iff_mem.mp (List.all_eq_true.mp shape (Stores.off k.count)
      (by simp [Kind.polynomials]))
    have live := Stores.live_of_off ((row_total accepted).1 _ off)
      (col := k.count) (by
        intro z
        apply notZero
        have count : -cell (frameAt trace pv j).cur k.count = m := congrArg Prod.snd eq
        rw [z] at count
        exact count.symm)
    have message := congrArg (fun e : Event => e.1.2) eq
    change (cell (frameAt trace pv j).cur 1 ::
      L.cols (frameAt trace pv j).cur k.output 8) = id :: digest at message
    obtain ⟨idEq, digestEq⟩ := List.cons.inj message
    exact ⟨k, a, trace, pv, j, out, airAt, traceAt, idAt ▸ pvAt, hj, registered, accepted,
      included, live, idEq.symm, digestEq.symm, m, notZero, notOne, eq⟩

theorem ProviderRow.expr {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
    {traces : List (Option Trace)} {events : List Event}
    {k : Kind} {a : Air} {trace : Trace} {pv : Array F} {j : Nat} {out : List Event}
    {id : F} {digest : Digest}
    (provider : ProviderRow key params pvs traces events k a trace pv j out id digest)
    (checked : checkInventory key = true) :
    ((3, id :: L.cols (frameAt trace pv j).cur 2 8), (1 : F)) ∈ events := by
  have shape := row_inventory checked provider.airAt
  rw [provider.idEq]
  have requests := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp shape).1).2
  exact OpenExpr.emit_request provider.accepted provider.included provider.live
    (List.contains_iff_mem.mp (Bool.and_eq_true_iff.mp requests).2)

def Input.id (s : Input) (r : Frame) : F := cell r.cur s.idCol
def Input.digest (s : Input) (r : Frame) : Digest := L.cols r.cur s.digestCol 8

theorem ProviderRow.input {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
    {traces : List (Option Trace)} {events : List Event}
    {k : Kind} {a : Air} {trace : Trace} {pv : Array F} {j : Nat} {out : List Event}
    {id : F} {digest : Digest} {s : Input}
    (provider : ProviderRow key params pvs traces events k a trace pv j out id digest)
    (checked : checkInventory key = true) (mem : s ∈ k.inputs) :
    let r := frameAt trace pv j
    ((s.bus, s.id r :: s.digest r), (1 : F)) ∈ events := by
  have shape := (Bool.and_eq_true_iff.mp (row_inventory checked provider.airAt)).2
  exact OpenExpr.emit_request provider.accepted provider.included provider.live
    (List.contains_iff_mem.mp (List.all_eq_true.mp shape s mem))

theorem ProviderRow.code {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
    {traces : List (Option Trace)} {events : List Event}
    {k : Kind} {a : Air} {trace : Trace} {pv : Array F} {j : Nat} {out : List Event}
    {id : F} {digest : Digest}
    (provider : ProviderRow key params pvs traces events k a trace pv j out id digest)
    (checked : checkInventory key = true) (structural : k ≠ .literal) :
    cell (frameAt trace pv j).cur 2 = k.code := by
  have shape := (Bool.and_eq_true_iff.mp
    (Bool.and_eq_true_iff.mp (row_inventory checked provider.airAt)).1).1
  have mem : k.codeCheck ∈ k.polynomials := by simp [Kind.polynomials, structural]
  have z := (row_total provider.accepted).1 k.codeCheck
    (List.contains_iff_mem.mp (List.all_eq_true.mp shape _ mem))
  simp only [Kind.codeCheck, total, provider.live, Fin.one_mul] at z
  by_cases bvar : k = .bvar
  · subst k
    exact (by simpa only [ite_true, total, Kind.code] using z)
  · simp only [bvar, ite_false, total] at z
    grind

end VLean.K.ClosedExpr
