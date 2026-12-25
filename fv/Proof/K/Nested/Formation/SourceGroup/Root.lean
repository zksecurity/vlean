import Proof.K.Nested.Formation.SourceGroup.Prefix
import Proof.K.Nested.Publication.Root
import Proof.K.Expressions.Digest

/-! A completed prefix is a block root, and it agrees with every logged
opening of the same root.

The request of a block type row asks for the prefix at `index = count`. Its
state then hashes the header `[52, u, np, count]` and exactly `count` digests.
In a log without collisions a digest has one opening, so the scalars and the
ordered digests are those of any other chain that ends in the same root, in
particular those of the root that a nested block publishes in this batch
(`Publication.RootOpens`), where each digest commits to one member of the
header tables and to its constructors. -/

set_option autoImplicit false
namespace VLean.K.Nested.Formation.SourceGroup
open Swirl J0 Expressions

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event} {log : Log}
  {u np count u' np' count' : F} {specs specs' : List Digest} {root : Digest}

/-- Two chains from zero to one digest absorb the same header and digests. -/
theorem header_eq (good : ¬Bad log)
    (h : Absorb log zero (blockHeader u np count :: specs) root)
    (h' : Absorb log zero (blockHeader u' np' count' :: specs') root) :
    u = u' ∧ np = np' ∧ count = count' ∧ specs = specs' := by
  have eq := (blocks_of_absorb good h).symm.trans (blocks_of_absorb good h')
  simp only [blockHeader, List.cons.injEq, and_true, true_and] at eq
  exact ⟨eq.1.1, eq.1.2.1, eq.1.2.2, eq.2⟩

/-- A completed prefix: the state at `index = count` has `count` digests. -/
theorem completed_of_request (batch : Batch key params pvs heights traces events)
    (checked : checkInventory key = true) (compress : UnitCompressLogged log events)
    (sent : ((250, [u, np, count, count] ++ root), (1 : F)) ∈ events) :
    ∃ specs : List Digest, specs.length = count.val ∧ Opens log u np count specs root :=
  prefix_of_request batch checked compress sent

/-- A completed prefix agrees with a logged block root: the scalars are those
of its header, and its digests are the `count` digests of the root in order. -/
theorem completed_agrees (good : ¬Bad log) (batch : Batch key params pvs heights traces events)
    (checked : checkInventory key = true) (compress : UnitCompressLogged log events)
    (sent : ((250, [u, np, count, count] ++ root), (1 : F)) ∈ events)
    (logged : Absorb log zero (blockHeader u' np' count' :: specs') root) :
    u = u' ∧ np = np' ∧ count = count' ∧ specs'.length = count.val ∧
      Opens log u np count specs' root := by
  obtain ⟨specs, len, opened⟩ := completed_of_request batch checked compress sent
  obtain ⟨rfl, rfl, rfl, rfl⟩ := header_eq good opened.chain logged
  exact ⟨rfl, rfl, rfl, len, opened⟩

/-- Two completed prefixes with one root have the same dimensions. -/
theorem completed_unique (good : ¬Bad log) (batch : Batch key params pvs heights traces events)
    (checked : checkInventory key = true) (compress : UnitCompressLogged log events)
    (sent : ((250, [u, np, count, count] ++ root), (1 : F)) ∈ events)
    (sent' : ((250, [u', np', count', count'] ++ root), (1 : F)) ∈ events) :
    u = u' ∧ np = np' ∧ count = count' := by
  obtain ⟨_, _, opened⟩ := completed_of_request batch checked compress sent'
  obtain ⟨hu, hn, hc, _⟩ := completed_agrees good batch checked compress sent opened.chain
  exact ⟨hu, hn, hc⟩

/-- A completed prefix at the root that a nested block publishes in this batch
has the scalars of the block's header and one digest for each member of its
tables, in order, where the digest of a member commits to the member and to
its constructors. -/
theorem completed_agrees_published (good : ¬Bad log)
    (batch : Batch key params pvs heights traces events)
    (checked : checkInventory key = true) (compress : UnitCompressLogged log events)
    {r : Frame} {T : Header.Tables} {axioms : F}
    (published : Publication.RootOpens log events r T root axioms)
    (sent : ((250, [u, np, count, count] ++ root), (1 : F)) ∈ events) :
    u = cell r.cur 136 ∧ np = cell r.cur 121 ∧ count.val = T.members.length ∧
      ∃ states : List (Digest × F),
        List.Forall₂ (Publication.MemberOpens log events (cell r.cur 56)) T.members states ∧
        Opens log u np count (states.map Prod.fst) root := by
  obtain ⟨states, members, chain, _⟩ := published
  obtain ⟨hu, hn, _, len, opened⟩ := completed_agrees good batch checked compress sent chain
  refine ⟨hu, hn, ?_, states, members, opened⟩
  rw [← len, List.length_map, members.length_eq]

end VLean.K.Nested.Formation.SourceGroup
