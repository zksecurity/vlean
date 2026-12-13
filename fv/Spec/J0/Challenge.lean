/-
J0, the join over link proofs. From a satisfying trace of the exported
application AIRs with the boundary of Spec.J0.Boundary, recover an actual
join of the verified child statements, check their key profiles and justify
range and power lookups. A false accumulator statement with true children
then implies a bad compression event in the same execution.

The theorem starts after extraction. The recursive verifier supplies the
verified children, net public values and private lookup requests. Poseidon
supplies logged compression records. The consumer pins J0's public key
profile. The probability of Bad, the recursive verifier and the permutation
are outside this challenge.

verify.py regenerates Spec.J0.Generated using the production key and checks
the pre-hash against crates/vlean-join/tests/join/tests/production_key_pins.json.
The exporter is crates/vlean-join/examples/export_j0_vk.rs. CheckJ0.lean
compares evaluations with crates/vlean-prove/src/kernel/interactions.rs.
The semantics use the versions of stark-backend and openvm pinned in Cargo.lock.
-/
import Spec.J0.Boundary

set_option autoImplicit false
namespace VLean.J0
open Swirl

theorem circuit_sound (s : Setup) (log : Log) (p : Pins) (a : Child) (b : Option Child)
    (out : Roots) (heights : List (Option Nat)) (witness : List (Option Trace))
    (stock : List Event) (setup : s.Logged log)
    (sat : Accepted s log p a b out heights witness stock) :
    (∀ c ∈ a :: b.toList, Authenticated p c) ∧
    ValidJoin log ((a :: b.toList).map Child.roots) out ∧
    (∀ msg, ((17, msg), 1) ∈ stock →
      ∃ x : F, (msg = [x, 8] ∧ x.val < 256) ∨ (msg = [x, 5] ∧ x.val < 32)) ∧
    (∀ msg, ((18, msg), 1) ∈ stock →
      ∃ x : F, msg = [x, (2 : F) ^ x.val] ∧ x.val < 32) := by
  sorry

theorem soundness (s : Setup) (log : Log) (p : Pins) (a : Child) (b : Option Child)
    (out : Roots) (heights : List (Option Nat)) (witness : List (Option Trace))
    (stock : List Event) (valid : Digest → Prop) (setup : s.Logged log)
    (sat : Accepted s log p a b out heights witness stock)
    (children : ∀ c ∈ a :: b.toList, Authenticated p c → Holds log valid c.roots) :
    Bad log ∨ (Holds log valid out ∧ (out.before = s.empty → Good log valid out.after)) := by
  sorry

end VLean.J0
