import Proof.K.ExportCore.Inventory
import Proof.K.Exports.Rows
import Proof.Swirl.Tables

set_option autoImplicit false
namespace VLean.K.ExportCore
open Swirl J0

def Limbs.read (limbs : Limbs) (params : Array F) (r : Frame) : Digest :=
  limbs.exprs.map (total params r)

/-- The selected interaction is at a specific register of an evaluated AIR.
Its count is nonzero and the same row enables the CORE computation. -/
structure ProviderRow (route : Route) (a : Air) (params : Array F) (r : Frame)
    (out events : List Event) (bus : Nat) (occurrence : F) (core : Digest) : Prop where
  listed : route ∈ routes
  airId : a.id = route.air
  register : a.interactions[route.register]? = some route.provider
  accepted : row a params r = some out
  included : ∀ e ∈ out, e ∈ events
  received : ∃ m : F, m ≠ 0 ∧ m ≠ 1 ∧ emit params r route.provider = ((bus, occurrence :: core), m)
  live : cell r.cur route.gateCol = 1
  output : route.output.read params r = core
  compressions : ∀ reg ∈ route.compressions, a.interactions[reg.1]? = some reg.2

private theorem filter_net (events : List Event) (k : Key) :
    net (events.filter fun e => e.1 == k) k = net events k := by
  induction events with
  | nil => rfl
  | cons e events ih =>
    by_cases h : e.1 = k
    · simp [h, net_cons, ih]
    · simp [h, net_cons, ih]

private theorem net_of_absent {events : List Event} {k : Key}
    (h : ∀ e ∈ events, e.1 ≠ k) : net events k = 0 := by
  induction events with
  | nil => rfl
  | cons e events ih =>
    rw [net_cons, ite_eq_right (h e List.mem_cons_self),
      ih (fun e he => h e (List.mem_cons_of_mem _ he))]
    rfl

private theorem match_local {events boundary : List Event} {k : Key}
    (balanced : Balanced (events ++ boundary)) (small : events.length < 2013265921)
    (absent : ∀ e ∈ boundary, e.1 ≠ k) (sent : (k, (1 : F)) ∈ events) :
    ∃ m : F, (k, m) ∈ events ∧ m ≠ 0 ∧ m ≠ 1 := by
  let matching := events.filter fun e => e.1 == k
  have onKey : net events k = 0 := by
    have h := balanced k
    rw [net_append, net_of_absent absent, Fin.add_zero] at h
    exact h
  have localBalanced : Balanced matching := by
    intro k'
    by_cases eq : k' = k
    · subst k'
      exact (filter_net events k).trans onKey
    · exact net_of_absent (fun e hm he => eq (he.symm.trans
        (beq_iff_eq.mp (List.mem_filter.mp hm).2)))
  obtain ⟨m, hm, hn, ho⟩ := localBalanced.match_send
    (Nat.lt_of_le_of_lt (List.length_filter_le _ _) small)
    (List.mem_filter.mpr ⟨sent, by simp⟩)
  exact ⟨m, (List.mem_filter.mp hm).1, hn, ho⟩

private theorem provider_live {a : Air} {params : Array F} {r : Frame} {out : List Event}
    {route : Route} (accepted : row a params r = some out)
    (inactive : route.inactive ∈ a.zeros) (live : -cell r.cur route.countCol ≠ 0) :
    cell r.cur route.gateCol = 1 := by
  have z := (row_total accepted).1 _ inactive
  have nz : cell r.cur route.countCol ≠ 0 := by
    intro h
    exact live (by rw [h]; rfl)
  unfold Route.inactive at z
  let g := cell r.cur route.gateCol
  by_cases legacy : route.air < 211
  · simp only [legacy, ite_true, total] at z
    have off := ((babyBear_mul_eq_zero _ _).mp z).resolve_right nz
    change 1 + g * (-1) = 0 at off
    grind
  · simp only [legacy, ite_false, total] at z
    have off := ((babyBear_mul_eq_zero _ _).mp z).resolve_right nz
    change 1 - g = 0 at off
    grind

/-- A unit ExportCore or JudgmentExport request matches a provider on an
actual K row. Only the local events enter the characteristic bound. -/
theorem provider_of_request {key : OracleCircuit} {params : Array F}
    {pvs : List (Array F)} {heights : List (Option Nat)} {traces : List (Option Trace)}
    {events boundary : List Event} {bus : Nat} {occurrence : F} {core : Digest}
    (decoded : Generated.decodeCheckedKernel Generated.candidateSlots = some key)
    (checked : checkInventory key = true)
    (evaluation : evaluate key.circuit params pvs heights traces = some events)
    (balanced : Balanced (events ++ boundary))
    (boundaryBus : ∀ e ∈ boundary, e.1.1 = 2)
    (busKind : bus = 45 ∨ bus = 120)
    (sent : ((bus, occurrence :: core), (1 : F)) ∈ events) :
    ∃ route a r out, a ∈ key.circuit.airs ∧ ProviderRow route a params r out events bus occurrence core := by
  have small := Generated.event_bound (Generated.decodeCheckedKernel_iff.mp decoded).1 evaluation
  have absent : ∀ e ∈ boundary, e.1 ≠ (bus, occurrence :: core) := by
    intro e he eq
    have eb := (boundaryBus e he).symm.trans (congrArg Prod.fst eq)
    change 2 = bus at eb
    rcases busKind with h | h <;> omega
  obtain ⟨m, matched, notZero, notOne⟩ := match_local balanced small absent sent
  obtain ⟨outputs, tables, flatten⟩ := evaluate_tables _ _ _ _ _ _ evaluation
  obtain ⟨tableOut, htableOut, hEvent⟩ := List.mem_flatten.mp (flatten ▸ matched)
  obtain ⟨⟨a, t⟩, ha, call⟩ := mapM_mem_out _ _ _ tables _ htableOut
  obtain ⟨shape, pv, height, _, _, _, facts⟩ := tableCall_facts _ _ _ _ _ _ _ call
  obtain ⟨rowOut, flatRows, rows⟩ := facts.rows
  obtain ⟨i, hi, he⟩ := List.mem_flatMap.mp (flatRows ▸ hEvent)
  let r := frameAt (t.getD #[]) pv i
  have accepted : row a params r = some (rowOut i) := rows i (List.mem_range.mp hi)
  have included : ∀ e ∈ rowOut i, e ∈ events := by
    intro e hm
    rw [← flatten, List.mem_flatten]
    exact ⟨tableOut, htableOut, flatRows ▸ List.mem_flatMap.mpr ⟨i, hi, hm⟩⟩
  rw [(row_total accepted).2] at he
  obtain ⟨it, hit, eq⟩ := List.mem_map.mp he
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hit
  have itBus : it.bus = bus := congrArg (fun e : Event => e.1.1) eq
  rcases inventory_at checked (List.of_mem_zip ha).1 hj (itBus ▸ busKind) with leaf | provider
  · have bit := Compression.countBit_sound leaf.2 (row_total accepted).1
    have count : total params r it.count = m := congrArg Prod.snd eq
    rw [count] at bit
    exact (bit.elim notZero notOne).elim
  · obtain ⟨route, listed, airId, rfl, rfl, inactive, compressions⟩ := provider
    have count : -cell r.cur route.countCol = m := congrArg Prod.snd eq
    have output : route.output.read params r = core := by
      have msg := congrArg (fun e : Event => e.1.2) eq
      change cell r.cur route.occurrence :: route.output.read params r = occurrence :: core at msg
      exact (List.cons.inj msg).2
    exact ⟨route, a, r, rowOut i, (List.of_mem_zip ha).1,
      ⟨listed, airId, hj, accepted, included, ⟨m, notZero, notOne, eq⟩,
        provider_live accepted inactive (count ▸ notZero), output, compressions⟩⟩

end VLean.K.ExportCore
