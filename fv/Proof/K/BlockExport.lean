import Proof.K.Point.Opening
import Proof.K.BlockExport.Inventory
import Proof.K.ExportCore
import Proof.K.ExportCore.Execution
import Proof.EndToEnd.Encoding

set_option autoImplicit false

namespace VLean.K.ExportCore

open Swirl J0

open BlockExport

set_option maxRecDepth 20000 in
private theorem slot_header {arena : Nat → Vector F 8} {params : Array F} {log : Log}
    (replay : SetupReplay arena params log) (recursor : Bool) :
    ∃ header : Digest, header.head? = some (54 : F) ∧
      (⟨zero, header, paramDigest params (16 * AddressHeader.slot recursor)⟩ : Call) ∈ log := by
  let slot := AddressHeader.slot recursor
  let words : Vector F 8 := #v[54, if recursor then 2 else 0, 0, 0, 0, 0, 0, 0]
  have size : SetupData.literals.size = 459 := by rfl
  have zeroLit : SetupData.literals[0]? = some (#v[0, 0, 0, 0, 0, 0, 0, 0] : Vector F 8) := by rfl
  have headerLit : SetupData.literals[slot + 1]? = some words := by cases recursor <;> rfl
  have edge : SetupData.steps[slot]? = some (0, slot + 1) := by
    rw [← Array.getElem?_toList, SetupData.steps, Array.toList_flatten]
    cases recursor <;> rfl
  have root : SetupData.roots[slot]? = some (459 + slot) := by cases recursor <;> rfl
  have state : paramDigest params (16 * slot) = (arena (459 + slot)).toList := by
    apply List.ext_getElem (by simp [paramDigest])
    intro i hi _
    have bound : i < 8 := by simpa [paramDigest] using hi
    simp [paramDigest, cell, (replay.root _ _ root ⟨i, bound⟩).1]
  have call := replay.step _ _ _ edge
  rw [size, replay.literal _ _ zeroLit, replay.literal _ _ headerLit, ← state] at call
  exact ⟨words.toList, by cases recursor <;> rfl, call⟩

set_option maxRecDepth 20000 in
private theorem slot_negative {arena : Nat → Vector F 8} {params : Array F} {log : Log}
    (replay : SetupReplay arena params log) (recursor : Bool) (i : Nat) (hi : i < 8) :
    cell params (16 * AddressHeader.slot recursor + (2 * i + 1)) =
      -cell params (16 * AddressHeader.slot recursor + 2 * i) := by
  have root : SetupData.roots[AddressHeader.slot recursor]? =
      some (459 + AddressHeader.slot recursor) := by cases recursor <;> rfl
  obtain ⟨pos, neg⟩ := replay.root _ _ root ⟨i, hi⟩
  simp only [cell, pos, neg, Option.getD_some]

private theorem emit_at {route : Route} {a : Air} {params : Array F} {r : Frame}
    {out events : List Event}
    (provider : ActiveRow route a params r out events)
    {i : Nat} {it : Interaction} (atRegister : a.interactions[i]? = some it) :
    emit params r it ∈ events :=
  provider.included _ (L.row_emit provider.accepted (List.mem_of_getElem? atRegister))

private theorem read_length (params : Array F) (r : Frame) (limbs : Limbs) :
    (limbs.read params r).length = 8 := by
  cases limbs <;> simp [Limbs.read, Limbs.exprs]

private theorem row_header_logged {params : Array F} {r : Frame} {events : List Event}
    {log : Log} {gate address : Nat} {role member ordinal : Swirl.Expr}
    (compress : UnitCompressLogged log events)
    (live : cell r.cur gate = 1)
    (emitted : emit params r (headerInteraction gate address role member ordinal) ∈ events) :
    ∃ header : Digest, header.head? = some (54 : F) ∧
      (⟨zero, header, (Limbs.row (address - 8)).read params r⟩ : Call) ∈ log := by
  let header := (headerWords role member ordinal).map (total params r)
  let state := (Limbs.row (address - 8)).read params r
  have event : ((2, zero ++ header ++ state), (1 : F)) ∈ events := by
    simpa only [emit, headerInteraction, List.map_append, List.map_replicate, total, live,
      zero, header, state, Limbs.read] using emitted
  have call := compress zero header state (by simp [zero]) (by simp [header, headerWords])
    (read_length _ _ _) event
  have zipZero (xs : Digest) :
      List.zipWith (· + ·) xs (List.replicate xs.length (0 : F)) = xs := by
    induction xs with
    | nil => rfl
    | cons x xs ih => simp [List.replicate_succ, ih]
  have feed : List.zipWith (· + ·) state zero = state := by
    simpa only [zero, state, read_length] using zipZero state
  rw [feed] at call
  exact ⟨header, rfl, call⟩

private theorem address_step_logged {params : Array F} {r : Frame} {events : List Event}
    {log : Log} {gate address : Nat} {source : AddressHeader}
    (compress : UnitCompressLogged log events)
    (live : cell r.cur gate = 1)
    (negative : ∀ i < 8, total params r (source.negative address i) =
      -((source.state address).read params r)[i]?.getD 0)
    (emitted : emit params r (addressInteraction gate address source) ∈ events) :
    ∃ payload : Digest,
      (⟨(source.state address).read params r, payload, (Limbs.row address).read params r⟩ :
        Call) ∈ log := by
  let state := (source.state address).read params r
  let payload := (List.range 8).map (fun i => total params r (source.payloadExpr address i))
  let raw := (List.range 8).map (fun i =>
    total params r (source.negative address i) + cell r.cur (address + i))
  have event : ((2, state ++ payload ++ raw), (1 : F)) ∈ events := by
    simpa only [emit, addressInteraction, List.map_append, List.map_map, Function.comp_def,
      total, live, Limbs.read, state, payload, raw] using emitted
  have call := compress state payload raw (read_length _ _ _) (by simp [payload])
    (by simp [raw]) event
  have feed : List.zipWith (· + ·) raw state = (Limbs.row address).read params r := by
    apply List.ext_getElem (by simp [raw, state, read_length])
    intro i hi _
    have bound : i < 8 := by simpa [raw, state, read_length] using hi
    have inState : i < state.length := by simpa [state, read_length] using bound
    have signed := negative i bound
    change total params r (source.negative address i) = -state[i]?.getD 0 at signed
    rw [List.getElem?_eq_getElem inState, Option.getD_some] at signed
    simp only [List.getElem_zipWith, raw, List.getElem_map, List.getElem_range, read_row, rowDigest, signed]
    grind
  rw [feed] at call
  exact ⟨payload, call⟩

private theorem addressHeader_signed {arena : Nat → Vector F 8} {params : Array F}
    {log : Log} (replay : SetupReplay arena params log) (r : Frame) (source : AddressHeader)
    (address : Nat) (i : Nat) (hi : i < 8) :
    total params r (source.negative address i) =
      -((source.state address).read params r)[i]?.getD 0 := by
  cases source with
  | row role member ordinal =>
    simp [AddressHeader.negative, AddressHeader.state, total, read_row, rowDigest, hi]
  | setup recursor =>
    simpa [AddressHeader.negative, AddressHeader.state, total, read_params, paramDigest,
      List.getElem?_range, hi] using slot_negative replay recursor i hi

/-- The selected grouped provider's actual CORE address has a logged tag-54
header followed by its block payload. -/
theorem ActiveRow.block_address_opening {key : OracleCircuit} {route : Route} {a : Air}
    {params : Array F} {r : Frame} {out events : List Event} {log : Log} {arena : Nat → Vector F 8}
    (checked : checkBlockAddresses key = true) (airMem : a ∈ key.circuit.airs)
    (provider : ActiveRow route a params r out events)
    (grouped : route.air ∈ [212, 213, 214, 242])
    (replay : SetupReplay arena params log) (compress : UnitCompressLogged log events) :
    ∃ header payload : Digest, header.head? = some (54 : F) ∧
      Absorb log zero [header, payload] (route.entry params r).address := by
  have checkedAir := List.all_eq_true.mp checked a airMem
  have groupedAir : blockMemberAir a.id = true := by
    rw [provider.airId]
    exact List.contains_iff_mem.mpr grouped
  simp only [groupedAir, ite_true] at checkedAir
  have checkedRoute := List.all_eq_true.mp checkedAir route (List.mem_filter.mpr
    ⟨provider.listed, beq_iff_eq.mpr provider.airId.symm⟩)
  unfold checkAddress at checkedRoute
  split at checkedRoute
  next source firstReg address info axiomSet firstState sourceEq computation =>
    simp only [Bool.and_eq_true] at checkedRoute
    obtain ⟨step, header⟩ := checkedRoute
    obtain ⟨payload, payloadCall⟩ := address_step_logged compress provider.live
      (addressHeader_signed replay r source address) (emit_at provider (decide_eq_true_eq.mp step))
    have start : ∃ header : Digest, header.head? = some (54 : F) ∧
        (⟨zero, header, (source.state address).read params r⟩ : Call) ∈ log := by
      cases source with
      | row role member ordinal =>
        exact row_header_logged compress provider.live
          (emit_at provider (decide_eq_true_eq.mp header))
      | setup recursor =>
        simpa only [AddressHeader.state, read_params] using slot_header replay recursor
    obtain ⟨words, tag, headerCall⟩ := start
    exact ⟨words, payload, tag, by
      rw [Route.entry, computation]
      exact .step headerCall (.step payloadCall .done)⟩
  next => contradiction

theorem ProviderRow.block_address_opening {key : OracleCircuit} {route : Route} {a : Air}
    {params : Array F} {r : Frame} {out events : List Event} {bus : Nat} {occurrence : F}
    {core : Digest} {log : Log} {arena : Nat → Vector F 8}
    (checked : checkBlockAddresses key = true) (airMem : a ∈ key.circuit.airs)
    (provider : ProviderRow route a params r out events bus occurrence core)
    (grouped : route.air ∈ [212, 213, 214, 242])
    (replay : SetupReplay arena params log) (compress : UnitCompressLogged log events) :
    ∃ header payload : Digest, header.head? = some (54 : F) ∧
      Absorb log zero [header, payload] (route.entry params r).address := by
  exact provider.active.block_address_opening checked airMem grouped replay compress

/-- A grouped block-member provider cannot supply the actual address produced by
the consumer's theorem encoding. -/
theorem ProviderRow.block_address_ne_theorem {key : OracleCircuit} {route : Route} {a : Air}
    {params : Array F} {r : Frame} {out events : List Event} {bus : Nat} {occurrence : F}
    {core : Digest} {log : Log} {arena : Nat → Vector F 8} {claim : EndToEnd.Claim}
    {addrRef infoRef : EndToEnd.Encoder.Ref} {schedule : EndToEnd.Encoder.Schedule}
    {digests : Array EndToEnd.Digest} {address info : EndToEnd.Digest}
    (checked : checkBlockAddresses key = true) (airMem : a ∈ key.circuit.airs)
    (provider : ProviderRow route a params r out events bus occurrence core)
    (grouped : route.air ∈ [212, 213, 214, 242])
    (replay : SetupReplay arena params log) (compress : UnitCompressLogged log events)
    (good : ¬ Bad log)
    (consumer : EndToEnd.Encoder.ClaimExecution log claim addrRef infoRef schedule digests
      address info) :
    (route.entry params r).address ≠ J0.Encoding.unpack address := by
  intro eq
  obtain ⟨header, payload, tag, memberOpening⟩ :=
    provider.block_address_opening checked airMem grouped replay compress
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, addrOpening, _⟩ :=
    consumer.theorem_preimages
  rw [eq] at memberOpening
  have same := Chain.unique good (memberOpening.chain Chain.start) (addrOpening.chain Chain.start)
  have tags := congrArg (fun blocks : List Digest => blocks.reverse.head?.bind List.head?) same
  simp [List.reverse_cons, tag, EndToEnd.Encoder.theoremHeader, J0.Encoding.unpack] at tags
  exact (by decide : (54 : F) ≠ ofNat 50) tags

end VLean.K.ExportCore
