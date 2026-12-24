/-
J0, the join over link proofs. From a satisfying trace of the exported
application AIRs with the boundary of Proof.J0.Reference.Boundary, recover an actual
join of the verified child statements, check their key profiles and justify
compression, range and power lookups. A false accumulator statement with
true children then implies a bad compression event in the same execution.

The theorems start after extraction. Given unit lookup requests and logged
Poseidon providers, verifier_lookups validates shared lookups independently
of child verification. For the join, the recursive verifier supplies one or
two verified children, two public value sends and one enabled evaluator
read per index. The consumer pins J0's public key profile and link cache.
The probability of Bad, the recursive verifier and the permutation are
outside this challenge.

verify.py regenerates Proof.J0.Reference.Generated using the production key and checks
the J0 pre-hash and both link pins against
crates/vlean-join/tests/join/tests/production_key_pins.json.
The exporter is crates/vlean-join/examples/export_j0_vk.rs. CheckJ0.lean
compares evaluations with crates/vlean-prove/src/kernel/interactions.rs,
accumulator headers with crates/vlean-hash/src/lib.rs, and stack widths
with the backend. The exporter checks the link DAG's public variables,
the shared registers and the upper bound on the number of stock events.
The semantics use the versions of stark-backend and openvm pinned in Cargo.lock.
-/
import Proof.J0.Reference.Boundary

set_option autoImplicit false
namespace VLean.J0
open Swirl

/-- Resolve all verifier lookups before assuming anything about child claims,
public-value reads or the events on any other bus. -/
theorem verifier_lookups (s : Setup) (log : Log) (p : Pins) (out : Roots)
    (heights : List (Option Nat)) (witness : List (Option Trace)) (boundary : List Event)
    (limit : boundary.length ≤ 1024 * 2^19)
    (shared : ∀ e ∈ boundary, e.1.1 ∈ [2, 17, 18] → StockEvent log e)
    (sat : Sat Generated.circuit s.params (publicValues p out) heights witness boundary) :
    (∀ msg, ((2, msg), 1) ∈ boundary → ∃ c ∈ log,
      c.left.length = 8 ∧ c.right.length = 8 ∧ c.out.length = 8 ∧
      msg = c.left ++ c.right ++ List.zipWith (· - ·) c.out c.left) ∧
    (∀ msg, ((17, msg), 1) ∈ boundary →
      ∃ x : F, (msg = [x, 8] ∧ x.val < 256) ∨ (msg = [x, 5] ∧ x.val < 32)) ∧
    (∀ msg, ((18, msg), 1) ∈ boundary →
      ∃ x : F, msg = [x, (2 : F) ^ x.val] ∧ x.val < 32) := by
  sorry

/-- Before netting the two public value sends against the evaluator read,
balance itself forces the read to agree with the verified child. -/
theorem public_values (s : Setup) (log : Log) (p : Pins) (a : Child) (b : Option Child)
    (out : Roots) (heights : List (Option Nat)) (witness : List (Option Trace))
    (stock : List Event) (read : F → F → F → F)
    (ha : a.Sized) (hb : ∀ c ∈ b, c.Sized)
    (limit : stock.length ≤ 1024 * 2^19) (hs : ∀ e ∈ stock, StockEvent log e) :
    Sat Generated.circuit s.params (publicValues p out) heights witness
        ((childEvents a b ++ stock) ++ evaluatorEvents a b read) ↔
      Sat Generated.circuit s.params (publicValues p out) heights witness (childEvents a b ++ stock) ∧
      ∀ i air j v, ((15, [i, air, j, v]), 1) ∈ childEvents a b → read i air j = v := by
  sorry

theorem circuit_sound (s : Setup) (log : Log) (p : Pins) (a : Child) (b : Option Child)
    (out : Roots) (heights : List (Option Nat)) (witness : List (Option Trace))
    (stock : List Event) (setup : s.Logged log)
    (sat : Accepted s log p a b out heights witness stock) :
    (∀ c ∈ a :: b.toList, Authenticated p c) ∧
    ValidJoin log ((a :: b.toList).map Child.roots) out ∧
    (∀ msg, ((2, msg), 1) ∈ stock → ∃ c ∈ log,
      c.left.length = 8 ∧ c.right.length = 8 ∧ c.out.length = 8 ∧
      msg = c.left ++ c.right ++ List.zipWith (· - ·) c.out c.left) ∧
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

/- Each example uses the full shape check and actual rows. Local trace
indices 1, 5, 6 and 7 are Statement, Double, Path and Item respectively.
The first three Statement selectors choose binary Replace, unary Replace
and Rearrange. The first Double and Path selector requests a step.
The Item selectors choose empty, open and branch. -/

/-- Unary Replace along a path with two Double steps. -/
theorem accepted_replace :
    ∃ (s : Setup) (log : Log) (p : Pins) (a : Child) (parent : Roots)
      (heights : List (Option Nat)) (witness : List (Option Trace)) (stock : List Event),
      Accepted s log p a none parent heights witness stock ∧ s.Logged log ∧ ¬ Bad log ∧
      [zero, a.roots.before, a.roots.after, parent.before, parent.after].Nodup ∧
      (∃ rows r, witness[1]? = some (some rows) ∧ rows[0]? = some r ∧ r[1]? = some 1) ∧
      (∃ rows r₀ r₁, witness[5]? = some (some rows) ∧ rows[0]? = some r₀ ∧ rows[1]? = some r₁ ∧
        r₀[0]? = some 1 ∧ r₁[0]? = some 1) := by
  sorry

/-- Binary Replace along a path with one Double step. -/
theorem accepted_replace2 :
    ∃ (s : Setup) (log : Log) (p : Pins) (a c : Child) (parent : Roots)
      (heights : List (Option Nat)) (witness : List (Option Trace)) (stock : List Event),
      Accepted s log p a (some c) parent heights witness stock ∧ s.Logged log ∧ ¬ Bad log ∧
      [zero, a.roots.before, a.roots.after, c.roots.before, c.roots.after, parent.after].Nodup ∧
      (∃ rows r, witness[1]? = some (some rows) ∧ rows[0]? = some r ∧ r[0]? = some 1) ∧
      (∃ rows r, witness[5]? = some (some rows) ∧ rows[0]? = some r ∧ r[0]? = some 1) := by
  sorry

/-- Rearrange into a branch over an empty item and an item opened by a Path step. -/
theorem accepted_rearrange :
    ∃ (s : Setup) (log : Log) (p : Pins) (a : Child) (parent : Roots)
      (heights : List (Option Nat)) (witness : List (Option Trace)) (stock : List Event),
      Accepted s log p a none parent heights witness stock ∧ s.Logged log ∧ ¬ Bad log ∧
      [zero, a.roots.before, a.roots.after, parent.after].Nodup ∧
      (∃ rows r, witness[1]? = some (some rows) ∧ rows[0]? = some r ∧ r[2]? = some 1) ∧
      (∃ rows r₀ r₁ r₂, witness[7]? = some (some rows) ∧
        rows[0]? = some r₀ ∧ rows[1]? = some r₁ ∧ rows[2]? = some r₂ ∧
        r₀[2]? = some 1 ∧ r₁[0]? = some 1 ∧ r₂[1]? = some 1) ∧
      (∃ rows r, witness[6]? = some (some rows) ∧ rows[0]? = some r ∧ r[0]? = some 1) := by
  sorry

/-- Starting at the empty root, a particular core really opens under the
result, and every opening yields that core. The verifier requests a
compression and the last entries of both lookup tables. -/
theorem accepted_opening :
    ∃ (s : Setup) (log : Log) (p : Pins) (a : Child) (parent : Roots)
      (heights : List (Option Nat)) (witness : List (Option Trace)) (stock : List Event)
      (core : Digest),
      Accepted s log p a none parent heights witness stock ∧ s.Logged log ∧ ¬ Bad log ∧
      parent.before = s.empty ∧ core.length = 8 ∧ Holds log (fun c => c = core) a.roots ∧
      Under log core parent.after ∧ Good log (fun c => c = core) parent.after ∧
      (∃ msg, ((2, msg), 1) ∈ stock) ∧ ((17, [255, 8]), 1) ∈ stock ∧
      ((17, [31, 5]), 1) ∈ stock ∧ ((18, [31, (2 : F) ^ 31]), 1) ∈ stock := by
  sorry

end VLean.J0
