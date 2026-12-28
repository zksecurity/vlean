import Proof.K.LevelHash
import Proof.K.Nested.Publication.Entries
import Proof.K.Slot.CtorPositions

/-! One digest for each level and each level array.

The provider rows of buses 30 and 31 hash the record of the store entry that
the request names, and they request the digests of the children from the same
buses. The children have smaller indices. So the store determines the digest
of an entry, even if two provider rows compute it. -/

set_option autoImplicit false
namespace VLean.K.LevelHash
open Swirl J0 ExportCore
open Slot.CtorPositions (absorb_functional)
open Nested.Publication (record_agree)
open private read_eq from Proof.K.ExportCore
open private Kind.code_injective Provider.level_code from Proof.K.LevelHash.Level
open private Provider.terminal_facts Provider.array_store Provider.nonempty_eq Provider.chain_eq
  from Proof.K.LevelHash.Array

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event} {log : Log}
  {read : F → Level}

/-- A level has one digest. -/
theorem level_unique (batch : Expressions.Batch key params pvs heights traces events)
    (checked : checkInventory key = true) (interprets : Levels.Interprets traces read)
    (seeds : Seeds params log) (functional : Functional log) (compress : UnitCompressLogged log events)
    {id : F} {d d' : Digest} (left : ((30, id :: d), (1 : F)) ∈ events)
    (right : ((30, id :: d'), (1 : F)) ∈ events) : d = d' := by
  induction rank : id.val using Nat.strong_induction_on generalizing id d d' with
  | ind n ih =>
  have provided : ∀ {d : Digest}, ((30, id :: d), (1 : F)) ∈ events → ∃ k a r out,
      Provider key params events (.level k) a r out ∧ Absorb log zero (k.blocks r) d ∧
      ((4, id :: [cell r.cur 2, cell r.cur 3, cell r.cur 4, cell r.cur 5, cell r.cur 6, cell r.cur 7]),
        (1 : F)) ∈ events := by
    intro d sent
    obtain ⟨route, a, r, out, p, bus, msg⟩ := provider_of_request batch checked (by decide) sent
    cases route with
    | terminal | chain => simp [Route.bus] at bus
    | level k =>
      change cell r.cur 1 :: k.output.exprs.map (total params r) = id :: d at msg
      obtain ⟨idEq, digestEq⟩ := List.cons.inj msg
      have hash := p.level_hash checked seeds compress
      rw [read_eq, digestEq] at hash
      have event := p.send checked (i := levelStore)
        (by cases k <;> simp [Route.requests, Kind.requests, Kind.requests.binary])
      rw [← idEq]
      change ((4, [cell r.cur 1, cell r.cur 2, cell r.cur 3, cell r.cur 4, cell r.cur 5, cell r.cur 6,
        cell r.cur 7]), cell r.cur 0) ∈ events at event
      exact ⟨k, a, r, out, p, hash, by simpa only [show cell r.cur 0 = 1 from p.active] using event⟩
  obtain ⟨k, a, r, out, p, hash, store⟩ := provided left
  obtain ⟨k', a', r', out', p', hash', store'⟩ := provided right
  have same := record_agree batch (by decide) store store'
  simp only [List.cons.injEq, and_true] at same
  obtain ⟨tag, hx, hy, _⟩ := same
  obtain rfl : k = k' :=
    Kind.code_injective ((Provider.level_code p checked).symm.trans (tag.trans (Provider.level_code p' checked)))
  obtain ⟨_, balance, onlyBus⟩ := batch.balance
  obtain ⟨row, _, fields, denotes⟩ :=
    interprets.lookup batch.decoded batch.stores batch.evaluation balance onlyBus store
  simp only [List.cons.injEq, and_true] at fields
  obtain ⟨kind, fx, fy, _⟩ := fields
  have code := kind.symm.trans (Provider.level_code p checked)
  have child (col digestCol : Nat) (at_ : cell r.cur col = cell r'.cur col)
      (before : (cell r.cur col).val < id.val) (mem : levelChild col digestCol 0 ∈ k.requests) :
      rowDigest r digestCol = rowDigest r' digestCol :=
    ih _ (rank ▸ before) (emit_levelChild p.active (p.send checked mem))
      (at_ ▸ emit_levelChild p'.active (p'.send checked mem)) rfl
  have blocks : k.blocks r = k.blocks r' := by
    have small : (k = .succ → (cell r.cur 3).val < id.val) ∧
        (k = .max ∨ k = .imax → (cell r.cur 3).val < id.val ∧ (cell r.cur 4).val < id.val) := by
      rw [fx, fy]
      rcases denotes.constructor with
        ⟨kind, _⟩ | ⟨kind, _⟩ | ⟨kind, _, before, _⟩ | ⟨kind, _, _, beforeX, beforeY, _⟩ |
        ⟨kind, _, _, beforeX, beforeY, _⟩ <;> rw [code] at kind <;> cases k <;>
        first
        | exact absurd kind (by decide)
        | simp_all
    cases k with
    | zero => rfl
    | param => simp only [Kind.blocks, hx]
    | succ => rw [Kind.blocks, Kind.blocks, child 3 8 hx (small.1 rfl) (by simp [Kind.requests])]
    | max =>
      obtain ⟨sx, sy⟩ := small.2 (.inl rfl)
      rw [Kind.blocks, Kind.blocks, child 3 8 hx sx (by simp [Kind.requests, Kind.requests.binary]),
        child 4 16 hy sy (by simp [Kind.requests, Kind.requests.binary])]
    | imax =>
      obtain ⟨sx, sy⟩ := small.2 (.inr rfl)
      rw [Kind.blocks, Kind.blocks, child 3 8 hx sx (by simp [Kind.requests, Kind.requests.binary]),
        child 4 16 hy sy (by simp [Kind.requests, Kind.requests.binary])]
  exact absorb_functional functional hash (blocks ▸ hash')

section
variable (batch : Expressions.Batch key params pvs heights traces events)
  (checked : checkInventory key = true) (interprets : Levels.Interprets traces read)
  {levels : F → List Level} (arrays : ArrayStore events read levels)
  (seeds : Seeds params log) (functional : Functional log) (compress : UnitCompressLogged log events)
include batch checked interprets arrays seeds functional compress

private theorem chain_unique {a a' : Air} {r r' : Frame} {out out' : List Event}
    (p : Provider key params events .chain a r out) (p' : Provider key params events .chain a' r' out')
    (id : cell r.cur 1 = cell r'.cur 1) (len : cell r.cur 8 = cell r'.cur 8) :
    rowDigest r 20 = rowDigest r' 20 := by
  induction rank : (cell r.cur 1).val using Nat.strong_induction_on generalizing a a' r r' out out' with
  | ind n ih =>
  have store := Provider.array_store p checked
  have store' := Provider.array_store p' checked
  rw [← id] at store'
  have same := record_agree batch (by decide) store store'
  simp only [List.cons.injEq, and_true] at same
  obtain ⟨tag, prior, entry, _⟩ := same
  have gate := Provider.nonempty_eq p checked
  have gate' := Provider.nonempty_eq p' checked
  rcases (arrays _ _ _ _ _ _ store).2.2 with ⟨nil, _⟩ | ⟨snoc, before, _⟩
  · have opened : ∀ {a r out}, Provider key params events .chain a r out → cell r.cur 7 = 0 →
        Absorb log zero [scalarHeader 6 (cell r.cur 8)] (rowDigest r 20) := by
      intro a r out p off
      have enabled : total params r nilGate = 1 := by
        simp only [nilGate, minus, total, show cell r.cur 0 = 1 from p.active, off, Fin.zero_mul,
          Fin.add_zero]
      rw [Provider.chain_eq p checked enabled (.inl ⟨rfl, rfl⟩)]
      exact .step (scalar_logged 6 8 12 enabled compress (p.send checked (by simp [Route.requests]))) .done
    refine absorb_functional functional (opened p (gate.trans nil)) ?_
    rw [len]
    exact opened p' (gate'.trans (tag.symm.trans nil))
  · have asks : ∀ {a r out}, Provider key params events .chain a r out → cell r.cur 7 = 1 →
        ((30, cell r.cur 4 :: rowDigest r 28), (1 : F)) ∈ events ∧
        (∃ a' r' out', Provider key params events .chain a' r' out' ∧ cell r'.cur 1 = cell r.cur 3 ∧
          cell r'.cur 8 = cell r.cur 8 ∧ rowDigest r' 20 = rowDigest r 36) ∧
        (⟨rowDigest r 36, rowDigest r 28, rowDigest r 20⟩ : Call) ∈ log := by
      intro a r out p on
      have sent := p.send checked (i := prefixRequest) (by simp [Route.requests])
      have request : ((32, cell r.cur 3 :: cell r.cur 8 :: rowDigest r 36), (1 : F)) ∈ events := by
        simpa only [prefixRequest, LevelHash.request, emit, List.map_cons, total, on, ← read_eq, read_row] using sent
      refine ⟨emit_levelChild on (p.send checked (i := levelChild 4 28 7) (by simp [Route.requests])), ?_, ?_⟩
      · obtain ⟨route, a', r', out', q, bus, msg⟩ := provider_of_request batch checked (by decide) request
        cases route with
        | level | terminal => simp [Route.bus] at bus
        | chain =>
          change cell r'.cur 1 :: cell r'.cur 8 :: (Limbs.row 20).exprs.map (total params r') = _ at msg
          rw [← read_eq, read_row] at msg
          simp only [List.cons.injEq] at msg
          exact ⟨a', r', out', q, msg.1, msg.2.1, msg.2.2⟩
      · rw [Provider.chain_eq p checked (gate := .cur 7) on (.inr ⟨rfl, rfl⟩)]
        exact row_logged 36 28 44 (gate := .cur 7) on compress (p.send checked (by simp [Route.requests]))
    obtain ⟨child, ⟨_, _, _, q, qid, qlen, qd⟩, call⟩ := asks p (gate.trans snoc)
    obtain ⟨child', ⟨_, _, _, q', qid', qlen', qd'⟩, call'⟩ := asks p' (gate'.trans (tag.symm.trans snoc))
    rw [← entry] at child'
    have first := level_unique batch checked interprets seeds functional compress child child'
    have rest := ih _ (by rw [qid, ← rank]; exact before) q q'
      (qid.trans (prior.trans qid'.symm)) (qlen.trans (len.trans qlen'.symm)) rfl
    rw [qd, qd'] at rest
    rw [← rest, ← first] at call'
    exact absorb_functional functional (.step call .done) (.step call' .done)

/-- A level array has one digest. -/
theorem levels_unique {id : F} {d d' : Digest} (left : ((31, id :: d), (1 : F)) ∈ events)
    (right : ((31, id :: d'), (1 : F)) ∈ events) : d = d' := by
  have provided : ∀ {d : Digest}, ((31, id :: d), (1 : F)) ∈ events → ∃ a r out,
      Provider key params events .chain a r out ∧ cell r.cur 1 = id ∧ cell r.cur 8 = cell r.cur 5 ∧
        rowDigest r 20 = d := by
    intro d sent
    obtain ⟨route, a, r, out, p, bus, msg⟩ := provider_of_request batch checked (by decide) sent
    cases route with
    | level | chain => simp [Route.bus] at bus
    | terminal =>
      change cell r.cur 1 :: (Limbs.row 20).exprs.map (total params r) = id :: d at msg
      rw [← read_eq, read_row] at msg
      obtain ⟨idEq, digestEq⟩ := List.cons.inj msg
      obtain ⟨provider, totalEq⟩ := Provider.terminal_facts p checked
      exact ⟨a, r, out, provider, idEq, totalEq, digestEq⟩
  obtain ⟨a, r, out, p, idEq, len, rfl⟩ := provided left
  obtain ⟨a', r', out', p', idEq', len', rfl⟩ := provided right
  have store := Provider.array_store p checked
  have store' := Provider.array_store p' checked
  rw [idEq] at store
  rw [idEq'] at store'
  have same := record_agree batch (by decide) store store'
  simp only [List.cons.injEq, and_true] at same
  exact chain_unique batch checked interprets arrays seeds functional compress p p' (idEq.trans idEq'.symm)
    (len.trans (same.2.2.2.1.trans len'.symm))

end

end VLean.K.LevelHash
