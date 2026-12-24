import Proof.L.Solution
import Proof.EndToEnd.CircuitExecution
import Proof.J0.Game

set_option autoImplicit false
namespace VLean.L
open Swirl
open J0.Encoding (call call_sizes call_raw logOf mem_logOf)

private theorem provider_logged (perm : Equiv.Perm EndToEnd.Block)
    (seen : Finset EndToEnd.Block) (row : EndToEnd.Block × F) (exposed : row.1 ∈ seen) :
    J0.StockEvent (logOf perm seen)
      (EndToEnd.providerEvent perm Generated.recursiveCircuit.toOracleCircuit row) := by
  obtain ⟨hl, hr, ho⟩ := call_sizes perm row.1
  refine .inr ⟨call perm row.1, (mem_logOf _ _ _).mpr ⟨row.1, exposed, rfl⟩, hl, hr, ho, ?_⟩
  simp only [EndToEnd.providerEvent, Generated.recursiveCircuit, Generated.compressBus,
    call_raw]
  rfl

/-- Connect the checker’s actual requests, exposed permutation rows and
single-child wiring to the boundary used by the local soundness proof. -/
theorem accepted_of_recursiveChecked (perm : Equiv.Perm EndToEnd.Block)
    (seen : Finset EndToEnd.Block) (s : Setup) (p : Pins) (airCount : Nat)
    (imports exports preHash : Vector F 8) (out : J0.Roots) (w : EndToEnd.Witness)
    (size : s.Sized) (outSize : out.Sized) (pv : w.publicValues = publicValues p out)
    (checked : EndToEnd.RecursiveChecked perm seen Generated.recursiveCircuit s.params
      [kernelChild airCount imports exports preHash] w) :
    Accepted s (logOf perm seen) p imports exports preHash out w.heights w.traces
      (w.requests.map (fun k => (k, 1)) ++
        w.providers.map (EndToEnd.providerEvent perm Generated.recursiveCircuit.toOracleCircuit)) := by
  obtain ⟨groups, wired, rows⟩ := checked.rows
  have wiring : ([kernelChild airCount imports exports preHash].zipIdx.mapM
      (fun (child, i) => Generated.recursiveCircuit.childEvents i child)) =
        some [childEvents imports exports preHash] := by
    simp [List.zipIdx_cons, List.mapM_cons, kernelChild_events]
  rw [wiring] at wired
  obtain rfl := Option.some.inj wired.symm
  have sat := rows.sat
  rw [pv] at sat
  refine ⟨size, outSize, by simpa using rows.stock, ?_, by simpa using sat⟩
  intro event he
  rcases List.mem_append.mp he with he | he
  · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp he
    have allowed := checked.requests k hk
    change k.1 ∈ [2, 17, 18] at allowed
    exact .inl ⟨rfl, by simpa only [List.mem_cons, List.not_mem_nil, or_false, or_assoc,
      or_left_comm, or_comm] using allowed⟩
  · obtain ⟨row, hrow, rfl⟩ := List.mem_map.mp he
    exact provider_logged perm seen row (rows.exposed row hrow)

theorem soundness_of_recursiveChecked (perm : Equiv.Perm EndToEnd.Block)
    (seen : Finset EndToEnd.Block) (s : Setup) (p : Pins) (airCount : Nat)
    (imports exports preHash : Vector F 8) (out : J0.Roots) (w : EndToEnd.Witness)
    (valid : J0.Digest → Prop) (size : s.Sized) (outSize : out.Sized)
    (pv : w.publicValues = publicValues p out)
    (setup : s.Logged (logOf perm seen)) (good : ¬ J0.Bad (logOf perm seen))
    (checked : EndToEnd.RecursiveChecked perm seen Generated.recursiveCircuit s.params
      [kernelChild airCount imports exports preHash] w)
    (child : preHash = p.kernelPre → KernelHolds (logOf perm seen) valid imports.toList exports.toList) :
    preHash = p.kernelPre ∧ J0.Holds (logOf perm seen) valid out :=
  circuit_sound s _ p imports exports preHash out w.heights w.traces _ valid setup good
    (accepted_of_recursiveChecked perm seen s p airCount imports exports preHash out w
      size outSize pv checked) child

#print axioms soundness_of_recursiveChecked

end VLean.L
