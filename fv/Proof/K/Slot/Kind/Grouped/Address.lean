import Proof.J0.AddressHeader
import Proof.K.BlockExport
import Proof.K.Expressions.Digest
import Proof.K.Slot.Kind.Grouped.Inventory

/-! Refines the tag-54 opening in `Proof.K.BlockExport` and the address
classification in `Proof.K.Slot.Kind.Address` with the exact member role. -/

set_option autoImplicit false
namespace VLean.K.Slot.Kind
open Swirl J0 Expressions ExportCore BlockExport
open private emit_at address_step_logged addressHeader_signed from Proof.K.BlockExport

set_option maxRecDepth 20000 in
private theorem setup_header {arena : Nat → Vector F 8} {params : Array F} {log : Log}
    (replay : SetupReplay arena params log) (recursor : Bool) :
    (⟨zero, address![54, if recursor then 2 else 0, 0, 0],
      paramDigest params (16 * AddressHeader.slot recursor)⟩ : Call) ∈ log := by
  let slot := AddressHeader.slot recursor
  let words : Vector F 8 := #address![54, if recursor then 2 else 0, 0, 0]
  have size : SetupData.literals.size = 460 := by rfl
  have zeroLit : SetupData.literals[0]? = some (#v[0, 0, 0, 0, 0, 0, 0, 0] : Vector F 8) := by rfl
  have headerLit : SetupData.literals[slot + 1]? = some words := by cases recursor <;> rfl
  have edge : SetupData.steps[slot]? = some (0, slot + 1) := by
    rw [← Array.getElem?_toList, SetupData.steps, Array.toList_flatten]
    cases recursor <;> rfl
  have root : SetupData.roots[slot]? = some (460 + slot) := by cases recursor <;> rfl
  have call := replay.step _ _ _ edge
  rw [size, replay.literal _ _ zeroLit, replay.literal _ _ headerLit, ← root_digest replay root] at call
  exact call

private theorem row_header {params : Array F} {r : Frame} {events : List Event} {log : Log}
    {gate address : Nat} {role member ordinal : Swirl.Expr}
    (compress : UnitCompressLogged log events)
    (live : cell r.cur gate = 1)
    (sent : emit params r (headerInteraction gate address role member ordinal) ∈ events) :
    (⟨zero, (headerWords role member ordinal).map (total params r),
      (Limbs.row (address - 8)).read params r⟩ : Call) ∈ log := by
  let header := (headerWords role member ordinal).map (total params r)
  let state := (Limbs.row (address - 8)).read params r
  have width : state.length = 8 := by simp [state, Limbs.read, Limbs.exprs]
  have event : ((2, zero ++ header ++ state), (1 : F)) ∈ events := by
    simpa only [emit, headerInteraction, List.map_append, List.map_replicate, total, live,
      zero, header, state, Limbs.read] using sent
  have call := compress zero header state (by simp [zero]) (by simp [header, headerWords]) width event
  have feed : List.zipWith (· + ·) state zero = state := by
    apply List.ext_getElem (by simp [width, zero])
    intro i _ _
    simp only [zero, List.getElem_zipWith, List.getElem_replicate, Fin.add_zero]
  rwa [feed] at call

private theorem role_is_literal {route : Route} {role member ordinal : Swirl.Expr}
    (listed : route ∈ routes)
    (source : addressHeader route.air route.register = some (.row role member ordinal)) :
    role = .lit (groupedRole route) := by
  let checkRole (r : Route) :=
    match addressHeader r.air r.register with
    | some (.row code _ _) => decide (code = Swirl.Expr.lit (groupedRole r))
    | _ => true
  have all : routes.all checkRole = true := by decide
  have valid := List.all_eq_true.mp all route listed
  simpa only [checkRole, source, decide_eq_true_eq] using valid

/-- The actual CORE address of a live grouped row opens to tag 54 and the
route's member role, even if the row's export multiplicity is zero. -/
theorem grouped_address_opening {key : OracleCircuit} {route : Route} {a : Air}
    {params : Array F} {r : Frame} {out events : List Event} {log : Log} {arena : Nat → Vector F 8}
    (checked : checkBlockAddresses key = true) (airMem : a ∈ key.circuit.airs)
    (active : ActiveRow route a params r out events)
    (grouped : route.air ∈ [212, 213, 214, 242])
    (replay : SetupReplay arena params log) (compress : UnitCompressLogged log events) :
    ∃ headerTail payload : Digest,
      Absorb log zero [address![54, groupedRole route | headerTail], payload]
        (route.entry params r).address := by
  have checkedAir := List.all_eq_true.mp checked a airMem
  have groupedAir : blockMemberAir a.id = true := by
    rw [active.airId]
    exact List.contains_iff_mem.mpr grouped
  simp only [groupedAir, ite_true] at checkedAir
  have checkedRoute := List.all_eq_true.mp checkedAir route (List.mem_filter.mpr
    ⟨active.listed, beq_iff_eq.mpr active.airId.symm⟩)
  unfold checkAddress at checkedRoute
  split at checkedRoute
  next source firstReg address info axiomSet firstState sourceEq computation =>
    simp only [Bool.and_eq_true] at checkedRoute
    obtain ⟨step, header⟩ := checkedRoute
    obtain ⟨payload, payloadCall⟩ := address_step_logged compress active.live
      (addressHeader_signed replay r source address) (emit_at active (decide_eq_true_eq.mp step))
    have start : ∃ tail : Digest, (⟨zero, address![54, groupedRole route | tail],
        (source.state address).read params r⟩ : Call) ∈ log := by
      cases source with
      | row role member ordinal =>
        have call := row_header compress active.live (emit_at active (decide_eq_true_eq.mp header))
        rw [role_is_literal active.listed sourceEq] at call
        exact ⟨_, call⟩
      | setup recursor =>
        refine ⟨[0, 0], ?_⟩
        cases recursor <;> simp only [AddressHeader.state, read_params, groupedRole, sourceEq]
        · exact setup_header replay false
        · exact setup_header replay true
    obtain ⟨words, headerCall⟩ := start
    exact ⟨words, payload, by
      rw [Route.entry, computation]
      exact .step headerCall (.step payloadCall .done)⟩
  next => contradiction

/-- Recover the role limb of a grouped declaration address without a Slot lookup. -/
theorem grouped_address_role {key : OracleCircuit} {route : Route} {a : Air}
    {params : Array F} {r : Frame} {out events : List Event} {log : Log} {arena : Nat → Vector F 8}
    (checked : checkBlockAddresses key = true) (airMem : a ∈ key.circuit.airs)
    (active : ActiveRow route a params r out events)
    (grouped : route.air ∈ [212, 213, 214, 242])
    (replay : SetupReplay arena params log) (compress : UnitCompressLogged log events)
    (good : ¬Bad log) :
    ((blocks log (route.entry params r).address).headD []).getD 5 0 = groupedRole route := by
  obtain ⟨_, _, opened⟩ := grouped_address_opening checked airMem active grouped replay compress
  rw [blocks_of_absorb good opened]
  rfl

end VLean.K.Slot.Kind
