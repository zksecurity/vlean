import Proof.K.GroupedExport.Inventory
import Proof.K.ExportCore
import Proof.K.Slot.ImportValue.Opening

/-! The header, name and type blocks of a grouped member's interface are
logged on its provider row. For the eleven closed providers these three
blocks open the exported INFO digest itself. -/

set_option autoImplicit false
namespace VLean.K.GroupedExport
open Swirl J0 Expressions ExportCore

/-- A block member's interface: the header's tag and arity, then the
name, the type and, for a recursor, its rules. -/
def Opening (log : Log) (info : Digest) (tag arity : F) (type : Digest) : Prop :=
  ∃ (metadata name : Digest) (rules : List Digest),
    Absorb log zero ((tag :: arity :: metadata) :: name :: type :: rules) info

theorem Opening.typeOpening {log : Log} {info type : Digest} {tag arity : F}
    (opening : Opening log info tag arity type) (named : Slot.typeIndex tag = 1) :
    Slot.TypeOpening log info arity type := by
  obtain ⟨metadata, name, rules, opened⟩ := opening
  exact ⟨tag, metadata, name :: type :: rules, opened, by rw [named]; rfl⟩

/-- Only a definition header has tag 65. -/
theorem Opening.no_value {log : Log} {info type ty value : Digest} {tag arity n : F}
    (good : ¬Bad log) (opening : Opening log info tag arity type) (other : tag ≠ 65) :
    ¬Slot.ValueOpening log info n ty value := by
  intro opened
  obtain ⟨metadata, name, rules, mine⟩ := opening
  have eq := (blocks_of_absorb good mine).symm.trans (blocks_of_absorb good opened)
  exact other (List.cons.inj (List.cons.inj eq).1).1

theorem absorb_append {log : Log} {start mid out : Digest} {xs ys : List Digest}
    (first : Absorb log start xs mid) (rest : Absorb log mid ys out) :
    Absorb log start (xs ++ ys) out := by
  induction first with
  | done => exact rest
  | step call _ ih => exact .step call (ih rest)

/-- The rules of a recursor extend the chain after its type. -/
theorem Opening.append {log : Log} {mid info type : Digest} {tag arity : F} {rules : List Digest}
    (opening : Opening log mid tag arity type) (rest : Absorb log mid rules info) :
    Opening log info tag arity type := by
  obtain ⟨metadata, name, earlier, opened⟩ := opening
  exact ⟨metadata, name, earlier ++ rules, absorb_append opened rest⟩

private theorem header_logged {params : Array F} {r : Frame} {events : List Event} {log : Log}
    {gate : Nat} {tag : F} {arity : Nat} {fields : List Swirl.Expr} {state : Nat}
    (width : fields.length = 6) (compress : UnitCompressLogged log events)
    (live : cell r.cur gate = 1)
    (sent : emit params r (headerStep gate tag arity fields state) ∈ events) :
    (⟨zero, tag :: cell r.cur arity :: fields.map (total params r), rowDigest r state⟩ : Call) ∈
      log := by
  have event : ((2, zero ++ (tag :: cell r.cur arity :: fields.map (total params r)) ++
      rowDigest r state), (1 : F)) ∈ events := by
    simpa only [emit, headerStep, List.map_append, List.map_replicate, List.map_cons,
      total, zero, live, Limbs.exprs, rowDigest, List.map_map, Function.comp_def] using sent
  have call := compress _ _ _ (by decide) (by simp [width]) (by simp [rowDigest]) event
  have eq : List.zipWith (· + ·) (rowDigest r state) zero = rowDigest r state := by
    apply List.ext_getElem (by simp [rowDigest, zero])
    intro i _ _
    simp only [zero, List.getElem_zipWith, List.getElem_replicate, Fin.add_zero]
  rwa [eq] at call

/-- The call logged by one compression of an enabled row. -/
theorem logged_compressStep {params : Array F} {r : Frame} {events : List Event} {log : Log}
    {gate left right out : Nat} (compress : UnitCompressLogged log events)
    (live : cell r.cur gate = 1)
    (sent : emit params r (compressStep gate left right out) ∈ events) :
    (⟨rowDigest r left, rowDigest r right, rowDigest r out⟩ : Call) ∈ log := by
  let raw := (List.range 8).map (fun i => cell r.cur (left + i) * (-1) + cell r.cur (out + i))
  have event : ((2, rowDigest r left ++ rowDigest r right ++ raw), (1 : F)) ∈ events := by
    simpa only [emit, compressStep, List.map_append, Limbs.exprs, List.map_map, Function.comp_def,
      total, rowDigest, raw, live] using sent
  have call := compress _ _ _ (by simp [rowDigest]) (by simp [rowDigest]) (by simp [raw]) event
  have feed : List.zipWith (· + ·) raw (rowDigest r left) = rowDigest r out := by
    apply List.ext_getElem (by simp [raw, rowDigest])
    intro j _ _
    simp only [List.getElem_zipWith, raw, rowDigest, List.getElem_map, List.getElem_range]
    grind
  rwa [feed] at call

variable {key : OracleCircuit} {route : Route} {a : Air} {params : Array F} {r : Frame}
  {out events : List Event} {bus : Nat} {occurrence : F} {core : Digest} {log : Log} {p : Plan}

theorem check_of_route (checked : checkInterfaces key = true) (airMem : a ∈ key.circuit.airs)
    (listed : route ∈ routes) (airId : a.id = route.air)
    (planned : plan route.air route.register = some p) : p.check a route = true := by
  have at_route := List.all_eq_true.mp (List.all_eq_true.mp checked a airMem) route
    (List.mem_filter.mpr ⟨listed, beq_iff_eq.mpr airId.symm⟩)
  simpa only [planned] using at_route

theorem check_of_provider (checked : checkInterfaces key = true) (airMem : a ∈ key.circuit.airs)
    (provider : ProviderRow route a params r out events bus occurrence core)
    (planned : plan route.air route.register = some p) : p.check a route = true :=
  check_of_route checked airMem provider.listed provider.airId planned

/-- The three interface blocks computed on a row, and the request that
identifies the type digest with a store index. -/
structure Head (log : Log) (events : List Event) (params : Array F) (r : Frame) (p : Plan) :
    Prop where
  blocks : Absorb log zero [p.tag :: cell r.cur p.arity :: p.fields.map (total params r),
    rowDigest r p.name, rowDigest r p.typeDigest] (rowDigest r (p.state + 16))
  hash : ((29, cell r.cur p.typeIndex :: rowDigest r p.typeDigest), (1 : F)) ∈ events

/-- Any enabled row with the planned registers computes the head. -/
theorem head_of_row {gate : Nat} (planned : p.head a gate = true)
    (accepted : row a params r = some out) (included : ∀ e ∈ out, e ∈ events)
    (live : cell r.cur gate = 1) (compress : UnitCompressLogged log events) :
    Head log events params r p := by
  simp only [Plan.head, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at planned
  obtain ⟨⟨⟨⟨width, header⟩, name⟩, type⟩, hash⟩ := planned
  have send {i : Nat} {it : Interaction} (reg : a.interactions[i]? = some it) :
      emit params r it ∈ events :=
    included _ (L.row_emit accepted (List.mem_of_getElem? reg))
  have first := header_logged width compress live (send header)
  have second := logged_compressStep compress live (send name)
  have third := logged_compressStep compress live (send type)
  refine ⟨.step first (.step second (.step third .done)), ?_⟩
  simpa only [emit, hashRequest, List.map_cons, total, live, Limbs.exprs, rowDigest,
    List.map_map, Function.comp_def] using send hash

theorem head_of_provider (checked : checkInterfaces key = true) (airMem : a ∈ key.circuit.airs)
    (provider : ProviderRow route a params r out events bus occurrence core)
    (planned : plan route.air route.register = some p)
    (compress : UnitCompressLogged log events) : Head log events params r p :=
  head_of_row (Bool.and_eq_true_iff.mp (check_of_provider checked airMem provider planned)).1
    provider.accepted provider.included provider.live compress

theorem plan_tag {air register : Nat} (planned : plan air register = some p) :
    p.tag ∈ ([68, 69, 70] : List F) := by
  unfold plan at planned
  split at planned <;> first | contradiction | (cases planned; decide)

private theorem agrees_eq {gate x y : Swirl.Expr} (accepted : row a params r = some out)
    (live : total params r gate = 1) (test : agrees a gate x y = true) :
    total params r x = total params r y := by
  simp only [agrees, Bool.or_eq_true, beq_iff_eq, List.contains_iff_mem] at test
  rcases test with (rfl | eq) | eq
  · rfl
  · have z := L.row_zero accepted eq
    simp only [total, live, Fin.one_mul] at z
    grind
  · have z := L.row_zero accepted eq
    simp only [total, live, Fin.one_mul] at z
    grind

/-- The Slot request that an enabled row sends for the member, with the
interface's arity and type index in the record. -/
theorem slot_of_row {gate id arity typeIndex : Nat} {slot : Interaction}
    (mem : slot ∈ a.interactions) (binds : bindsSlot a gate id arity typeIndex slot = true)
    (accepted : row a params r = some out) (included : ∀ e ∈ out, e ∈ events)
    (live : cell r.cur gate = 1) :
    ∃ (kind : F) (rest : List Swirl.Expr), slot.message.drop 4 = rest ∧
      total params r slot.count = 1 ∧
      ((7, cell r.cur id :: kind :: cell r.cur arity :: cell r.cur typeIndex ::
        rest.map (total params r)), (1 : F)) ∈ events := by
  unfold bindsSlot at binds
  split at binds
  · rename_i slotId kind slotArity type rest message
    simp only [Bool.and_eq_true, beq_iff_eq] at binds
    obtain ⟨⟨⟨⟨slotBus, count⟩, rfl⟩, rfl⟩, same⟩ := binds
    have on : total params r slot.count = 1 := by rw [count]; exact live
    have arityEq := agrees_eq accepted on same
    have sent := included _ (L.row_emit accepted mem)
    simp only [emit, slotBus, message, List.map_cons, on, arityEq] at sent
    exact ⟨_, rest, by rw [message]; rfl, on, sent⟩
  · contradiction

private theorem planned_chain :
    routes.all (fun route => (plan route.air route.register).isNone ||
      match route.computation with
      | .chain .. => true
      | .quotient _ => false) = true := by decide

/-- The address field of a Slot request tied to the route is the exported address. -/
theorem address_of_ties {slot : Interaction} (ties : Slot.tiesSlot a route slot = true)
    (accepted : row a params r = some out) (on : total params r slot.count = 1)
    (chained : ∃ reg address info axiomSet state,
      route.computation = .chain reg address info axiomSet state) :
    ((slot.message.drop 4).map (total params r)).drop 12 = (route.entry params r).address := by
  obtain ⟨reg, address, info, axiomSet, state, computation⟩ := chained
  unfold Slot.tiesSlot at ties
  split at ties
  · contradiction
  · rename_i id fields message
    simp only [Bool.and_eq_true] at ties
    have eq := Address.tied_sound (row_total accepted).1 on ties.2
    unfold Route.entry
    unfold Slot.slotLimbs at eq
    simp only [computation] at eq ⊢
    rw [Limbs.read, eq, message, ← List.map_drop]
    congr 1
    cases fields with
    | nil => rfl
    | cons x fields =>
      cases fields with
      | nil => rfl
      | cons y fields =>
        cases fields with
        | nil => rfl
        | cons z fields => simp

/-- The same row requests the member's slot with the interface arity and
type index. The slot's address field is the exported address. -/
theorem slot_of_provider (checked : checkInterfaces key = true) (airMem : a ∈ key.circuit.airs)
    (provider : ProviderRow route a params r out events bus occurrence core)
    (planned : plan route.air route.register = some p) :
    ∃ (kind : F) (rest : List F),
      ((7, cell r.cur route.occurrence :: kind :: cell r.cur p.arity ::
        cell r.cur p.typeIndex :: rest), (1 : F)) ∈ events ∧
      rest.drop 12 = (route.entry params r).address := by
  have inv := check_of_provider checked airMem provider planned
  simp only [Plan.check, Bool.and_eq_true] at inv
  obtain ⟨slot, mem, both⟩ := List.any_eq_true.mp inv.2
  obtain ⟨ties, binds⟩ := Bool.and_eq_true_iff.mp both
  obtain ⟨kind, rest, shape, on, sent⟩ :=
    slot_of_row mem binds provider.accepted provider.included provider.live
  refine ⟨kind, _, sent, ?_⟩
  have chain := List.all_eq_true.mp planned_chain route provider.listed
  simp only [planned, Option.isNone_some, Bool.false_or] at chain
  rw [← shape]
  apply address_of_ties ties provider.accepted on
  split at chain
  · rename_i reg address info axiomSet state computation
    exact ⟨reg, address, info, axiomSet, state, computation⟩
  · contradiction

theorem info_of_closes (closed : p.closes route = true) :
    (route.entry params r).info = rowDigest r (p.state + 16) := by
  unfold Plan.closes at closed
  unfold Route.entry
  split at closed
  · rename_i reg address info axiomSet state computation
    simp only [computation]
    rw [beq_iff_eq.mp closed]
    exact read_row params r _
  · contradiction
  · contradiction

/-- A closed provider's exported INFO is the interface computed on its row. -/
theorem opening_of_provider (checked : checkInterfaces key = true)
    (airMem : a ∈ key.circuit.airs)
    (provider : ProviderRow route a params r out events bus occurrence core)
    (planned : plan route.air route.register = some p) (closed : p.closes route = true)
    (compress : UnitCompressLogged log events) :
    Opening log (route.entry params r).info p.tag (cell r.cur p.arity)
      (rowDigest r p.typeDigest) := by
  rw [info_of_closes closed]
  exact ⟨_, _, [], (head_of_provider checked airMem provider planned compress).blocks⟩

end VLean.K.GroupedExport
