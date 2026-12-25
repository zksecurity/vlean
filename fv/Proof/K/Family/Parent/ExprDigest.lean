import Proof.K.Family.Parent.LevelDigest
import Proof.K.Address
import Proof.K.Judgment.Batch

/-! One digest for each closed expression.

A provider row of bus 29 hashes the record that the expression store has at
the requested index. Its children have smaller indices and its other fields
are the address of a slot or the digest of a level or of a level array. A
literal has the commitment of its store row. -/

set_option autoImplicit false
namespace VLean.K.ClosedExpr
open Swirl J0 Expressions
open ExportCore (rowDigest SetupReplay)
open Slot.CtorPositions (absorb_functional)
open Nested.Publication (record_agree)
open private store_descent from Proof.K.OpenExpr.Descent

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event} {log : Log}
  {arena : Nat → Vector F 8}

/-- A child of the expression record at `id` has a smaller index. The column
of the child in the record is 3, 4 or 5. -/
theorem record_descent (batch : Batch key params pvs heights traces events)
    (checked : Expressions.checkInventory key = true) {id tag x y z : F} {tail : List F}
    (sent : ((3, id :: tag :: x :: y :: z :: tail), (1 : F)) ∈ events) {shape : OpenExpr.Kind} {col : Nat}
    (kind : tag = ofNat shape.val) (child : col ∈ shape.children.map OpenExpr.ChildSite.idCol) :
    (col = 3 → x.val < id.val) ∧ (col = 4 → y.val < id.val) ∧ (col = 5 → z.val < id.val) := by
  obtain ⟨_, trace, j, found⟩ := batch.lookupExpr sent
  have fields := Expressions.fields_eq found
  simp only [List.cons.injEq] at fields
  obtain ⟨rfl, rfl, rfl, rfl, _⟩ := fields
  have less := store_descent batch checked found kind child
  exact ⟨by rintro rfl; exact less, by rintro rfl; exact less, by rintro rfl; exact less⟩

private theorem code_injective {k l : Kind} (eq : k.code = l.code) : k = l := by
  cases k <;> cases l <;> first | rfl | exact absurd eq (by decide)

private theorem literal_tag {k : Kind} (structural : k ≠ .literal) : k.code ≠ 9 ∧ k.code ≠ 10 := by
  cases k <;> first | exact absurd rfl structural | decide

/-- A closed expression has one digest. -/
theorem expr_unique (batch : Batch key params pvs heights traces events)
    (inv : Judgment.Inventory key) (replay : SetupReplay arena params log)
    (functional : Functional log) (compress : UnitCompressLogged log events)
    {id : F} {d d' : Digest} (left : UnitRequest events id d) (right : UnitRequest events id d') : d = d' := by
  obtain ⟨_, balance, onlyBus⟩ := batch.balance
  have interprets := Levels.read_interprets batch.decoded batch.stores inv.levels batch.evaluation balance onlyBus
  have arrays := LevelHash.arrayStore_of_batch batch inv.levels inv.arrays
  have levelSeeds := LevelHash.seeds_of_replay replay
  have seeds := seeds_of_replay replay
  induction rank : id.val using Nat.strong_induction_on generalizing id d d' with
  | ind n ih =>
  obtain ⟨k, a, trace, pv, j, out, p⟩ := provider_of_request batch inv.closedRows left
  obtain ⟨k', a', trace', pv', j', out', p'⟩ := provider_of_request batch inv.closedRows right
  have expr := p.expr inv.closedRows
  have expr' := p'.expr inv.closedRows
  have same := record_agree batch (by decide) expr expr'
  have literal : ∀ {k a trace pv j out d}, ProviderRow key params pvs traces events k a trace pv j out id d →
      k = .literal → cell (frameAt trace pv j).cur 2 = 9 ∨ cell (frameAt trace pv j).cur 2 = 10 := by
    rintro k a trace pv j out d p rfl
    obtain ⟨_, _, found, _, tag⟩ := p.literal_store batch inv.closedRows inv.commitments inv.expressions
    have fields := Expressions.fields_eq found
    have first : cell (frameAt trace pv j).cur 2 = _ := (List.cons.inj fields).1
    rwa [first]
  let r := frameAt trace pv j
  let r' := frameAt trace' pv' j'
  change [cell r.cur 2, cell r.cur 3, cell r.cur 4, cell r.cur 5, cell r.cur 6, cell r.cur 7, cell r.cur 8,
    cell r.cur 9] = [cell r'.cur 2, cell r'.cur 3, cell r'.cur 4, cell r'.cur 5, cell r'.cur 6, cell r'.cur 7,
    cell r'.cur 8, cell r'.cur 9] at same
  simp only [List.cons.injEq] at same
  obtain ⟨tag, hx, hy, hz, _⟩ := same
  by_cases lit : k = .literal
  · by_cases lit' : k' = .literal
    · subst lit lit'
      obtain ⟨_, _, found, digest, _⟩ := p.literal_store batch inv.closedRows inv.commitments inv.expressions
      obtain ⟨_, _, found', digest', _⟩ := p'.literal_store batch inv.closedRows inv.commitments inv.expressions
      obtain ⟨_, rfl, rfl, _⟩ := found.unique batch.stores batch.evaluation batch.bounds rfl found'
      exact digest.trans digest'.symm
    · have code := tag.trans (p'.code inv.closedRows lit')
      rcases literal p lit with eq | eq
      · exact absurd (code.symm.trans eq) (literal_tag lit').1
      · exact absurd (code.symm.trans eq) (literal_tag lit').2
  · by_cases lit' : k' = .literal
    · have code := tag.symm.trans (p.code inv.closedRows lit)
      rcases literal p' lit' with eq | eq
      · exact absurd (code.symm.trans eq) (literal_tag lit).1
      · exact absurd (code.symm.trans eq) (literal_tag lit).2
    · have code := p.code inv.closedRows lit
      obtain rfl : k = k' := code_injective (code.symm.trans (tag.trans (p'.code inv.closedRows lit')))
      have input : ∀ s ∈ k.inputs, cell r.cur s.idCol = cell r'.cur s.idCol →
          rowDigest r s.digestCol = rowDigest r' s.digestCol := by
        intro s mem at_
        have one := p.input inv.closedRows mem
        have two := p'.input inv.closedRows mem
        change ((s.bus, cell r.cur s.idCol :: L.cols r.cur s.digestCol 8), (1 : F)) ∈ events at one
        change ((s.bus, cell r'.cur s.idCol :: L.cols r'.cur s.digestCol 8), (1 : F)) ∈ events at two
        rw [Nested.Publication.cols_digest] at one two
        rw [← at_] at two
        have buses : s.bus = 28 ∨ s.bus = 29 ∨ s.bus = 30 ∨ s.bus = 31 := by
          cases k <;> simp only [Kind.inputs, List.mem_cons, List.not_mem_nil, or_false] at mem <;>
            first
            | exact absurd rfl lit
            | (rcases mem with rfl | rfl | rfl <;> decide)
        rcases buses with bus | bus | bus | bus
        · rw [bus] at one two
          exact (Address.read_address batch inv.addresses one).symm.trans
            (Address.read_address batch inv.addresses two)
        · have less := p.child_descent batch inv.closedRows inv.expressions mem bus
          rw [bus] at one two
          exact ih _ (rank ▸ less) one two rfl
        · rw [bus] at one two
          exact LevelHash.level_unique batch inv.levelHashes interprets levelSeeds functional compress one two
        · rw [bus] at one two
          exact LevelHash.levels_unique batch inv.levelHashes interprets arrays levelSeeds functional compress one two
      have plan : ∃ q, k.hashPlan = some q ∧ q.blocks r = q.blocks r' := by
        cases k <;> first
          | exact absurd rfl lit
          | (refine ⟨_, rfl, ?_⟩
             simp_all [HashPlan.blocks, Kind.inputs])
      obtain ⟨q, planned, blocks⟩ := plan
      have hash := p.hash inv.closedHashes planned seeds compress
      have hash' := p'.hash inv.closedHashes planned seeds compress
      exact absorb_functional functional hash (blocks ▸ hash')

end VLean.K.ClosedExpr
