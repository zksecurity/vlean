import Proof.J0.Double
import Proof.J0.Item
import Proof.J0.Key
import Proof.J0.Path
import Proof.J0.Routing
import Proof.J0.Statement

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
  obtain ⟨es, ranges, powers, bytes, hash, ds, ps, items, keys, st⟩ :=
    routing sat key_signed key_no_roots statement_signed double_signed path_signed item_signed
  obtain ⟨size, pins, ha, hb, parent, _⟩ := sat
  refine ⟨?_, ?_, ranges, powers⟩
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

end VLean.J0
