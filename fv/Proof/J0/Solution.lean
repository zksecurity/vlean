import Proof.J0.Examples
import Proof.J0.Normalize
import Proof.J0.Routing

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
  exact shared_lookups s log p out heights witness boundary limit shared sat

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
  exact normalize_pvs s log p a b out heights witness stock read ha hb limit hs local_pv_reads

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
  obtain ⟨es, compressions, ranges, powers, bytes, hash, ds, ps, items, keys, st⟩ :=
    routing sat
  obtain ⟨size, pins, ha, hb, parent, _⟩ := sat
  refine ⟨?_, ?_, compressions, ranges, powers⟩
  · intro c hc
    obtain ⟨_, _, _, pv, reads, rowOK, cache, sub⟩ := keys c hc
    exact key_sound pins pv reads rowOK cache sub
  · obtain ⟨_, _, pv, reads, rowOK, sub, live⟩ := st
    have doubles := double_sound size setup bytes hash ds
    have paths := path_sound size setup bytes hash ps
    have tree := item_sound size setup bytes hash paths items
    exact statement_sound ha hb parent pv reads doubles tree rowOK sub live

theorem soundness (s : Setup) (log : Log) (p : Pins) (a : Child) (b : Option Child)
    (out : Roots) (heights : List (Option Nat)) (witness : List (Option Trace))
    (stock : List Event) (valid : Digest → Prop) (setup : s.Logged log)
    (sat : Accepted s log p a b out heights witness stock)
    (children : ∀ c ∈ a :: b.toList, Authenticated p c → Holds log valid c.roots) :
    Bad log ∨ (Holds log valid out ∧ (out.before = s.empty → Good log valid out.after)) := by
  by_cases bad : Bad log
  · exact .inl bad
  obtain ⟨auth, join, _⟩ := circuit_sound s log p a b out heights witness stock setup sat
  have holds : Holds log valid out := join.holds bad (by
    intro roots hr
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hr
    exact children c hc (auth c hc))
  exact .inr ⟨holds, fun atRoot => holds.good_after bad (atRoot.symm ▸ setup.empty)⟩

/-- Unary Replace along a path with two Double steps. -/
theorem accepted_replace :
    ∃ (s : Setup) (log : Log) (p : Pins) (a : Child) (parent : Roots)
      (heights : List (Option Nat)) (witness : List (Option Trace)) (stock : List Event),
      Accepted s log p a none parent heights witness stock ∧ s.Logged log ∧ ¬ Bad log ∧
      [zero, a.roots.before, a.roots.after, parent.before, parent.after].Nodup ∧
      (∃ rows r, witness[1]? = some (some rows) ∧ rows[0]? = some r ∧ r[1]? = some 1) ∧
      (∃ rows r₀ r₁, witness[5]? = some (some rows) ∧ rows[0]? = some r₀ ∧ rows[1]? = some r₁ ∧
        r₀[0]? = some 1 ∧ r₁[0]? = some 1) :=
  Examples.accepted_replace

/-- Binary Replace along a path with one Double step. -/
theorem accepted_replace2 :
    ∃ (s : Setup) (log : Log) (p : Pins) (a c : Child) (parent : Roots)
      (heights : List (Option Nat)) (witness : List (Option Trace)) (stock : List Event),
      Accepted s log p a (some c) parent heights witness stock ∧ s.Logged log ∧ ¬ Bad log ∧
      [zero, a.roots.before, a.roots.after, c.roots.before, c.roots.after, parent.after].Nodup ∧
      (∃ rows r, witness[1]? = some (some rows) ∧ rows[0]? = some r ∧ r[0]? = some 1) ∧
      (∃ rows r, witness[5]? = some (some rows) ∧ rows[0]? = some r ∧ r[0]? = some 1) :=
  Examples.accepted_replace2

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
      (∃ rows r, witness[6]? = some (some rows) ∧ rows[0]? = some r ∧ r[0]? = some 1) :=
  Examples.accepted_rearrange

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
  obtain ⟨s, log, p, a, parent, heights, witness, stock, core,
    sat, setup, safe, start, size, child, opened, lookups⟩ := Examples.accepted_opening
  have h := soundness s log p a none parent heights witness stock (fun c => c = core)
    setup sat (by simpa using fun _ : Authenticated p a => child)
  exact ⟨s, log, p, a, parent, heights, witness, stock, core, sat, setup, safe, start, size,
    child, opened, (h.resolve_left safe).2 start, lookups⟩

end VLean.J0
