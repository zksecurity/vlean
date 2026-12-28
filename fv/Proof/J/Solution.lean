import Proof.J.Routing

set_option autoImplicit false
namespace VLean.J
open Swirl hiding Child
open EndToEnd (Kind Pin)
open J0

/-- A satisfying trace of the exported recursive join authenticates its
children at allowed depths and proves a join of their accumulator roots. -/
theorem circuit_sound (s : Setup) (log : Log) (pin : Kind → Pin) (d : Depth)
    (a : Child) (b : Option Child) (out : Roots)
    (heights : List (Option Nat)) (witness : List (Option Trace))
    (stock : List Event) (setup : s.Logged log)
    (sat : Accepted s log pin d a b out heights witness stock) :
    (∀ c ∈ a :: b.toList, ∃ e ∈ d.children, Authenticated pin e c) ∧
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
  obtain ⟨size, ha, hb, parent, _⟩ := sat
  refine ⟨?_, ?_, compressions, ranges, powers⟩
  · intro c hc
    obtain ⟨_, _, _, pv, reads, rowOK, cache, sub⟩ := keys c hc
    exact key_sound pv reads rowOK cache sub
  · obtain ⟨_, _, pv, reads, rowOK, sub, live⟩ := st
    have doubles := double_sound size setup bytes hash ds
    have paths := path_sound size setup bytes hash ps
    have tree := item_sound size setup bytes hash paths items
    exact statement_sound ha hb parent pv reads doubles tree rowOK sub live

/-- True authenticated child statements imply the parent's statement,
including goodness at the empty root, whenever the compression log is good. -/
theorem soundness (s : Setup) (log : Log) (pin : Kind → Pin) (d : Depth)
    (a : Child) (b : Option Child) (out : Roots)
    (heights : List (Option Nat)) (witness : List (Option Trace))
    (stock : List Event) (valid : Digest → Prop) (setup : s.Logged log)
    (sat : Accepted s log pin d a b out heights witness stock)
    (children : ∀ c ∈ a :: b.toList, ∀ e ∈ d.children,
      Authenticated pin e c → Holds log valid c.roots) :
    Bad log ∨ (Holds log valid out ∧ (out.before = s.empty → Good log valid out.after)) := by
  by_cases bad : Bad log
  · exact .inl bad
  obtain ⟨auth, join, _⟩ := circuit_sound s log pin d a b out heights witness stock setup sat
  have holds : Holds log valid out := join.holds bad (by
    intro roots hr
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hr
    obtain ⟨e, he, authenticated⟩ := auth c hc
    exact children c hc e he authenticated)
  exact .inr ⟨holds, fun atRoot => holds.good_after bad (atRoot.symm ▸ setup.empty)⟩

end VLean.J
