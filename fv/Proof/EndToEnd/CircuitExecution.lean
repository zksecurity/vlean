import Proof.EndToEnd.Execution
import Spec.EndToEnd.Circuit

/-! Boundary events and row satisfaction for a successful circuit check. -/

set_option autoImplicit false
namespace VLean.EndToEnd
open Swirl

/-- A provider emits the input block and the first eight raw output limbs,
with the witness's signed count. -/
def providerEvent (p : Equiv.Perm Block) (c : OracleCircuit) (row : Block × F) : Event :=
  ((c.compressBus, row.1.1.toList ++ row.1.2.toList ++ (p row.1).1.toList), row.2)

theorem provider_run (p : Equiv.Perm Block) (c : OracleCircuit) (row : Block × F)
    (s : Finset Block) :
    (simulateQ (forward p) (provider c row)).run s =
      pure (providerEvent p c row, insert row.1 s) := by
  rcases row with ⟨⟨left, right⟩, count⟩
  simp only [provider, raw, simulateQ_bind, simulateQ_HasQuery_query, StateT.run_bind,
    forward_run, pure_bind, simulateQ_pure, StateT.run_pure, providerEvent]

theorem providers_of_mem_support {p : Equiv.Perm Block} {c : OracleCircuit}
    {rows : List (Block × F)} {s s' : Finset Block} {events : List Event}
    (h : (events, s') ∈ support ((simulateQ (forward p) (rows.mapM (provider c))).run s)) :
    events = rows.map (providerEvent p c) ∧ ∀ row ∈ rows, row.1 ∈ s' := by
  induction rows generalizing s s' events with
  | nil =>
    rw [List.mapM_nil, mem_support_forward_pure_iff] at h
    exact ⟨h.1, by simp⟩
  | cons row rest ih =>
    rw [List.mapM_cons, mem_support_forward_bind_iff] at h
    obtain ⟨event, mid, step, h⟩ := h
    rw [provider_run, mem_support_pure_iff, Prod.mk.injEq] at step
    obtain ⟨rfl, rfl⟩ := step
    obtain ⟨tail, last, htail, finish⟩ := mem_support_forward_bind_iff.mp h
    obtain ⟨rfl, rfl⟩ := mem_support_forward_pure_iff.mp finish
    obtain ⟨rfl, seen⟩ := ih htail
    refine ⟨rfl, ?_⟩
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · exact simulateQ_forward_subset htail (Finset.mem_insert_self _ _)
    · exact seen r hr

/-- The modeled AIRs satisfy SWIRL with the actual boundary, including the
unit lookup requests and the permutation's provider messages in witness order. -/
structure RowsChecked (p : Equiv.Perm Block) (seen : Finset Block) (c : OracleCircuit)
    (params : Array F) (w : Witness) (inputs : List Event) : Prop where
  stock : w.requests.length + w.providers.length ≤ c.stockLimit
  exposed : ∀ row ∈ w.providers, row.1 ∈ seen
  sat : Swirl.Sat c.circuit params w.publicValues w.heights w.traces
    (inputs ++ (w.requests.map (fun k => (k, 1)) ++ w.providers.map (providerEvent p c)))

theorem RowsChecked.mono {p : Equiv.Perm Block} {seen seen' : Finset Block}
    {c : OracleCircuit} {params : Array F} {w : Witness} {inputs : List Event}
    (h : RowsChecked p seen c params w inputs) (le : seen ⊆ seen') :
    RowsChecked p seen' c params w inputs :=
  ⟨h.stock, fun row hr => le (h.exposed row hr), h.sat⟩

theorem checkRows_of_mem_support {p : Equiv.Perm Block} {c : OracleCircuit}
    {params : Array F} {w : Witness} {inputs : List Event} {s s' : Finset Block}
    (h : (true, s') ∈ support ((simulateQ (forward p) (checkRows c params w inputs)).run s)) :
    RowsChecked p s' c params w inputs := by
  classical
  unfold checkRows at h
  split at h
  · rename_i stock
    obtain ⟨events, mid, providers, finish⟩ := mem_support_forward_bind_iff.mp h
    obtain ⟨rfl, exposed⟩ := providers_of_mem_support providers
    obtain ⟨accepted, rfl⟩ := mem_support_forward_pure_iff.mp finish
    exact ⟨stock, exposed, of_decide_eq_true accepted.symm⟩
  · exact Bool.noConfusion (mem_support_forward_pure_iff.mp h).1

theorem checkCircuit_of_mem_support {p : Equiv.Perm Block} {c : OracleCircuit}
    {params : Array F} {w : Witness} {s s' : Finset Block}
    (h : (true, s') ∈ support ((simulateQ (forward p) (checkCircuit c params w)).run s)) :
    w.requests = [] ∧ RowsChecked p s' c params w [] := by
  unfold checkCircuit at h
  split at h
  · rename_i empty
    exact ⟨List.isEmpty_iff.mp empty, checkRows_of_mem_support h⟩
  · exact Bool.noConfusion (mem_support_forward_pure_iff.mp h).1

/-- The child events are computed slot by slot from the supplied child exports.
The verifier's lookup requests are confined to the declared lookup buses. -/
structure RecursiveChecked (p : Equiv.Perm Block) (seen : Finset Block)
    (c : RecursiveCircuit) (params : Array F) (children : List Child) (w : Witness) : Prop where
  buses : ((c.compressBus :: c.lookupBuses) ++ [c.pvBus, c.preHashBus] ++
    c.cachePort.toList.map CachePort.bus).Nodup
  requests : ∀ k ∈ w.requests, k.1 ∈ c.compressBus :: c.lookupBuses
  rows : ∃ groups,
    (children.zipIdx.mapM fun (child, i) => c.childEvents i child) = some groups ∧
    RowsChecked p seen c.toOracleCircuit params w groups.flatten

theorem RecursiveChecked.mono {p : Equiv.Perm Block} {seen seen' : Finset Block}
    {c : RecursiveCircuit} {params : Array F} {children : List Child} {w : Witness}
    (h : RecursiveChecked p seen c params children w) (le : seen ⊆ seen') :
    RecursiveChecked p seen' c params children w := by
  obtain ⟨groups, wired, rows⟩ := h.rows
  exact ⟨h.buses, h.requests, groups, wired, rows.mono le⟩

theorem checkRecursive_of_mem_support {p : Equiv.Perm Block} {c : RecursiveCircuit}
    {params : Array F} {children : List Child} {w : Witness} {s s' : Finset Block}
    (h : (true, s') ∈ support
      ((simulateQ (forward p) (checkRecursive c params children w)).run s)) :
    RecursiveChecked p s' c params children w := by
  unfold checkRecursive at h
  dsimp only at h
  split at h
  · rename_i buses
    split at h
    · rename_i requests
      split at h
      · rename_i groups wired
        exact ⟨by simpa only [List.append_assoc] using buses,
          fun k hk => List.contains_iff_mem.mp (List.all_eq_true.mp requests k hk),
          groups, wired, checkRows_of_mem_support h⟩
      · exact Bool.noConfusion (mem_support_forward_pure_iff.mp h).1
    · exact Bool.noConfusion (mem_support_forward_pure_iff.mp h).1
  · exact Bool.noConfusion (mem_support_forward_pure_iff.mp h).1

end VLean.EndToEnd
