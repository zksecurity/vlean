import Proof.K.Point.Inventory
import Proof.EndToEnd.Encoding

set_option autoImplicit false
namespace VLean.K.ExportCore
open Swirl

/-- A live declaration row need not supply an export. Local type and
value lookups can reach the same row through other registers. -/
structure ActiveRow (route : Route) (a : Air) (params : Array F) (r : Frame)
    (out events : List Event) : Prop where
  listed : route ∈ routes
  airId : a.id = route.air
  accepted : row a params r = some out
  included : ∀ e ∈ out, e ∈ events
  live : cell r.cur route.gateCol = 1

theorem ProviderRow.active {route : Route} {a : Air} {params : Array F} {r : Frame}
    {out events : List Event} {bus : Nat} {index : F} {core : J0.Digest}
    (h : ProviderRow route a params r out events bus index core) :
    ActiveRow route a params r out events :=
  ⟨h.listed, h.airId, h.accepted, h.included, h.live⟩

end VLean.K.ExportCore

namespace VLean.K.Point

open Swirl J0 ExportCore
open J0.Encoding (unpack)
open EndToEnd.Encoder (theoremHeader theoremAddressHeader)

def digest (r : Frame) (start : Nat) : Digest :=
  (List.range 8).map (fun i => cell r.cur (start + i))

def header (tag arity : F) : Digest := tag :: arity :: List.replicate 6 0

/-- The header of a point declaration address. -/
def addressHeader (tag arity : F) : Digest := address![tag, arity, 0, 0]

private theorem read_eq (limbs : Limbs) (params : Array F) (r : Frame) :
    limbs.read params r = limbs.exprs.map (total params r) := rfl

private theorem read_row (params : Array F) (r : Frame) (start : Nat) :
    (Limbs.row start).read params r = digest r start := by
  simp [Limbs.read, Limbs.exprs, digest, List.map_map, Function.comp_def, total]

private theorem header_logged {params : Array F} {r : Frame} {events : List Event} {log : Log}
    (tag : F) (arity result : Nat)
    (compress : UnitCompressLogged log events) (live : cell r.cur 0 = 1)
    (sent : emit params r (headerStep tag arity result) ∈ events) :
    (⟨zero, header tag (cell r.cur arity), digest r result⟩ : Call) ∈ log := by
  have event : ((2, zero ++ header tag (cell r.cur arity) ++ digest r result), (1 : F)) ∈ events := by
    simpa only [emit, headerStep, List.map_append, ← read_eq, read_row, List.map_replicate,
      List.map_cons, List.map_nil, List.append_assoc, List.cons_append, List.nil_append,
      total, zero, header, live] using sent
  have call := compress _ _ _ (by decide) (by simp [header]) (by simp [digest]) event
  have restore : List.zipWith (· + ·) (digest r result) zero = digest r result := by
    apply List.ext_getElem (by simp [digest, zero])
    intro i _ _
    simp only [zero, List.getElem_zipWith, List.getElem_replicate, Fin.add_zero]
  rwa [restore] at call

private theorem address_logged {params : Array F} {r : Frame} {events : List Event} {log : Log}
    (tag : F) (arity result : Nat)
    (compress : UnitCompressLogged log events) (live : cell r.cur 0 = 1)
    (sent : emit params r (addressStep tag arity result) ∈ events) :
    (⟨zero, addressHeader tag (cell r.cur arity), digest r result⟩ : Call) ∈ log := by
  have event : ((2, zero ++ addressHeader tag (cell r.cur arity) ++ digest r result), (1 : F)) ∈ events := by
    simpa only [emit, addressStep, List.map_append, ← read_eq, read_row, List.map_replicate,
      List.map_cons, List.map_nil, List.append_assoc, List.cons_append, List.nil_append,
      total, zero, addressHeader, live] using sent
  have call := compress _ _ _ (by decide) (by simp [addressHeader]) (by simp [digest]) event
  have restore : List.zipWith (· + ·) (digest r result) zero = digest r result := by
    apply List.ext_getElem (by simp [digest, zero])
    intro i _ _
    simp only [zero, List.getElem_zipWith, List.getElem_replicate, Fin.add_zero]
  rwa [restore] at call

private theorem row_logged {params : Array F} {r : Frame} {events : List Event} {log : Log}
    (state payload : Nat)
    (compress : UnitCompressLogged log events) (live : cell r.cur 0 = 1)
    (sent : emit params r (rowStep state payload) ∈ events) :
    (⟨digest r state, digest r payload, digest r (state + 8)⟩ : Call) ∈ log := by
  let raw := (List.range 8).map (fun i =>
    cell r.cur (state + 8 + i) + cell r.cur (state + i) * (-1))
  have event : ((2, digest r state ++ digest r payload ++ raw), (1 : F)) ∈ events := by
    simpa only [emit, rowStep, List.map_append, ← read_eq, read_row,
      List.map_map, Function.comp_def, total, raw, live] using sent
  have call := compress _ _ _ (by simp [digest]) (by simp [digest]) (by simp [raw]) event
  have restore : List.zipWith (· + ·) raw (digest r state) = digest r (state + 8) := by
    apply List.ext_getElem (by simp [raw, digest])
    intro i _ _
    simp only [List.getElem_zipWith, raw, digest, List.getElem_map, List.getElem_range]
    grind
  rwa [restore] at call

private theorem point_routes {route : Route}
    (listed : route ∈ routes) (point : route.air ∈ [201, 202, 203, 204]) :
    route = ⟨201, 33, 45, 21, 179, 0, .chain 30 (.row 119) (.row 135) (.row 146) 155⟩ ∨
    route = ⟨202, 44, 45, 30, 237, 0, .chain 41 (.row 153) (.row 177) (.row 204) 213⟩ ∨
    route = ⟨203, 41, 45, 30, 213, 0, .chain 38 (.row 137) (.row 153) (.row 180) 189⟩ ∨
    route = ⟨204, 44, 45, 30, 237, 0, .chain 41 (.row 153) (.row 177) (.row 204) 213⟩ := by
  have mem : route ∈ routes.filter (fun r => decide (r.air ∈ [201, 202, 203, 204])) :=
    List.mem_filter.mpr ⟨listed, decide_eq_true point⟩
  change route ∈ [_, _, _, _] at mem
  simpa only [List.mem_cons, List.not_mem_nil, or_false] using mem

theorem emit_checked {key : OracleCircuit} {route : Route} {a : Air} {params : Array F}
    {r : Frame} {out events : List Event}
    (checked : checkInventory key = true) (airMem : a ∈ key.circuit.airs)
    (provider : ActiveRow route a params r out events)
    (i : Nat) (request : Interaction) (required : (i, request) ∈ interactions route.air) :
    emit params r request ∈ events :=
  provider.included _ (L.row_emit provider.accepted
    (List.mem_of_getElem? (interaction_at checked airMem (provider.airId.symm ▸ required))))

theorem info_opening {key : OracleCircuit} {route : Route} {a : Air} {params : Array F}
    {r : Frame} {out events : List Event} {bus : Nat} {occurrence : F} {core : Digest} {log : Log}
    (checked : checkInventory key = true) (airMem : a ∈ key.circuit.airs)
    (provider : ProviderRow route a params r out events bus occurrence core)
    (point : route.air ∈ [201, 202, 203, 204]) (compress : UnitCompressLogged log events) :
    ∃ (tag : F) (arity : F) (payload : List Digest),
      tag = ofNat (route.air - 201 + 64) ∧ Absorb log zero (header tag arity :: payload)
        (route.entry params r).info := by
  have sent := emit_checked checked airMem provider.active
  have opening := point_routes provider.listed point
  rcases opening with rfl | rfl | rfl | rfl
  · exact ⟨64, _, [digest r 95], by decide, .step
      (header_logged 64 23 127 compress provider.live (sent 24 _ (by decide))) (.step
      (row_logged 127 95 compress provider.live (sent 25 _ (by decide))) .done)⟩
  · exact ⟨65, _, [digest r 113, digest r 121], by decide, .step
      (header_logged 65 32 161 compress provider.live (sent 28 _ (by decide))) (.step
      (row_logged 161 113 compress provider.live (sent 29 _ (by decide))) (.step
      (row_logged 169 121 compress provider.live (sent 30 _ (by decide))) .done))⟩
  · exact ⟨66, _, [digest r 113], by decide, .step
      (header_logged 66 32 145 compress provider.live (sent 26 _ (by decide))) (.step
      (row_logged 145 113 compress provider.live (sent 27 _ (by decide))) .done)⟩
  · exact ⟨67, _, [digest r 38, digest r 113], by decide, .step
      (header_logged 67 32 161 compress provider.live (sent 28 _ (by decide))) (.step
      (row_logged 161 38 compress provider.live (sent 29 _ (by decide))) (.step
      (row_logged 169 113 compress provider.live (sent 30 _ (by decide))) .done))⟩

private theorem preimages_eq {log : Log} {bs cs : List Digest} {out : Digest}
    (good : ¬Bad log) (left : Absorb log zero bs out) (right : Absorb log zero cs out) :
    bs = cs := by
  have eq := Chain.unique good (left.chain Chain.start) (right.chain Chain.start)
  simpa using congrArg List.reverse eq

end VLean.K.Point

namespace VLean.K.ExportCore

open Swirl J0
open J0.Encoding (unpack)
open EndToEnd.Encoder (theoremHeader theoremAddressHeader)

/-- A tag-66 opening of the actual INFO digest selects the theorem provider
among the four point AIRs. The opening can come from
`EndToEnd.Encoder.ClaimExecution.theorem_preimages`. -/
theorem ProviderRow.theorem_air_of_info {key : OracleCircuit} {route : Route} {a : Air}
    {params : Array F} {r : Frame} {out events : List Event} {bus : Nat} {occurrence : F}
    {core : Digest} {log : Log} {arity : Nat} {payload : List Digest}
    (checked : Point.checkInventory key = true) (airMem : a ∈ key.circuit.airs)
    (provider : ProviderRow route a params r out events bus occurrence core)
    (point : route.air ∈ [201, 202, 203, 204]) (compress : UnitCompressLogged log events)
    (good : ¬Bad log) (info : Absorb log zero
      (unpack (theoremHeader 66 arity) :: payload) (route.entry params r).info) :
    route.air = 203 := by
  obtain ⟨tag, rowArity, payload, code, opening⟩ :=
    Point.info_opening checked airMem provider point compress
  have headers := (List.cons.inj (Point.preimages_eq good opening info)).1
  have h : tag = 66 := congrArg (fun d : Digest => d.headD 0) headers
  have observed : ofNat (route.air - 201 + 64) = 66 := code.symm.trans h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at point
  rcases point with eq | eq | eq | eq <;> rw [eq] at observed ⊢ <;>
    exact absurd observed (by decide)

theorem ActiveRow.theorem_address {route : Route} {a : Air}
    {params : Array F} {r : Frame} {out events : List Event} (provider : ActiveRow route a params r out events)
    (theoremAir : route.air = 203) : (route.entry params r).address = Point.digest r 137 := by
  have point : route.air ∈ [201, 202, 203, 204] := theoremAir ▸ (by decide : 203 ∈ [201, 202, 203, 204])
  rcases Point.point_routes provider.listed point with rfl | rfl | rfl | rfl <;> try contradiction
  exact Point.read_row params r 137

/-- Logged tag-50 and tag-66 preimages of the row's actual CORE fields.
Both use arity column 32 and type digest columns 113–120. The address
also absorbs name digest columns 38–45. -/
theorem ProviderRow.theorem_preimages {key : OracleCircuit} {route : Route} {a : Air}
    {params : Array F} {r : Frame} {out events : List Event} {bus : Nat} {occurrence : F}
    {core : Digest} {log : Log}
    (checked : Point.checkInventory key = true) (airMem : a ∈ key.circuit.airs)
    (provider : ProviderRow route a params r out events bus occurrence core)
    (theoremAir : route.air = 203) (compress : UnitCompressLogged log events) :
    Absorb log zero [Point.addressHeader 50 (cell r.cur 32), Point.digest r 38, Point.digest r 113]
      (route.entry params r).address ∧
    Absorb log zero [Point.header 66 (cell r.cur 32), Point.digest r 113]
      (route.entry params r).info := by
  have point : route.air ∈ [201, 202, 203, 204] := theoremAir ▸ (by decide : 203 ∈ [201, 202, 203, 204])
  have casesRoute := Point.point_routes provider.listed point
  rcases casesRoute with rfl | rfl | rfl | rfl <;> try contradiction
  have sent := Point.emit_checked checked airMem provider.active
  exact ⟨.step (Point.address_logged 50 32 121 compress provider.live (sent 23 _ (by decide)))
      (.step (Point.row_logged 121 38 compress provider.live (sent 24 _ (by decide)))
      (.step (Point.row_logged 129 113 compress provider.live (sent 25 _ (by decide))) .done)),
    .step (Point.header_logged 66 32 145 compress provider.live (sent 26 _ (by decide)))
      (.step (Point.row_logged 145 113 compress provider.live (sent 27 _ (by decide))) .done)⟩

/-- Identify the AIR and bind its address and interface to the arity and
type of the encoder opening of the actual INFO digest. -/
theorem ProviderRow.theorem_of_info {key : OracleCircuit} {route : Route} {a : Air}
    {params : Array F} {r : Frame} {out events : List Event} {bus : Nat} {occurrence : F}
    {core : Digest} {log : Log} {arity : Nat} {typeDigest : EndToEnd.Digest}
    (checked : Point.checkInventory key = true) (airMem : a ∈ key.circuit.airs)
    (provider : ProviderRow route a params r out events bus occurrence core)
    (point : route.air ∈ [201, 202, 203, 204]) (compress : UnitCompressLogged log events)
    (good : ¬Bad log) (info : Absorb log zero
      [unpack (theoremHeader 66 arity), unpack typeDigest] (route.entry params r).info) :
    route.air = 203 ∧ cell r.cur 32 = ofNat arity ∧ Point.digest r 113 = unpack typeDigest ∧
    Absorb log zero [unpack (theoremAddressHeader arity), Point.digest r 38, unpack typeDigest]
      (route.entry params r).address := by
  have theoremAir := provider.theorem_air_of_info checked airMem point compress good info
  obtain ⟨address, rowInfo⟩ := provider.theorem_preimages checked airMem theoremAir compress
  obtain ⟨headerEq, typeEq⟩ := List.cons.inj (Point.preimages_eq good rowInfo info)
  have arityEq : cell r.cur 32 = ofNat arity := by
    have eq := congrArg (fun d : Digest => d[1]?.getD 0) headerEq
    change cell r.cur 32 = _ at eq
    simpa [unpack, theoremHeader] using eq
  have typeEq := (List.cons.inj typeEq).1
  rw [arityEq, typeEq] at address
  exact ⟨theoremAir, arityEq, typeEq, address⟩

end VLean.K.ExportCore
