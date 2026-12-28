import Proof.K.LevelHash.Level

set_option autoImplicit false
namespace VLean.K.LevelHash
open Swirl J0 ExportCore
open private read_eq from Proof.K.ExportCore

/-- The level-array store interface. Every unit bus 6 record has the
stored length and parameter bound, and gives either the nil constructor
or a strictly earlier prefix extended by the specified level. -/
def ArrayStore (events : List Event) (level : F → Level) (levels : F → List Level) : Prop :=
  ∀ (id snoc prior entry len lpb : F),
    ((6, [id, snoc, prior, entry, len, lpb]), (1 : F)) ∈ events →
    (levels id).length = len.val ∧
    (levels id).foldr (fun u b => max (Core.lpb u) b) 0 = lpb.val ∧
    ((snoc = 0 ∧ levels id = []) ∨
      (snoc = 1 ∧ prior.val < id.val ∧ levels id = levels prior ++ [level entry]))

private theorem Provider.terminal_facts {key : OracleCircuit} {params : Array F} {events : List Event}
    {a : Air} {r : Frame} {out : List Event}
    (p : Provider key params events .terminal a r out) (checked : checkInventory key = true) :
    Provider key params events .chain a r out ∧ cell r.cur 8 = cell r.cur 5 := by
  have terminalOn : cell r.cur 11 = 1 := p.active
  have product := p.polynomial checked (e := terminalProduct) (by simp [Route.constraints])
  simp only [terminalProduct, total, terminalOn] at product
  have bit := Range.requestCountBit_sound (count := .cur 0)
    (Bool.and_eq_true_iff.mp (p.shape checked)).2 (row_total p.accepted).1
  change cell r.cur 0 = 0 ∨ cell r.cur 0 = 1 at bit
  have live := bit.resolve_left (by intro off; rw [off, Fin.zero_mul] at product; contradiction)
  have zeroTest : cell r.cur 9 = 1 := by
    rw [live, Fin.one_mul] at product
    grind
  have len := p.polynomial checked (e := terminalLength) (by simp [Route.constraints])
  simp only [terminalLength, minus, total, live, zeroTest, Fin.one_mul, Fin.mul_one] at len
  exact ⟨⟨p.airAt, p.accepted, p.included, live⟩, by grind⟩

private theorem Provider.array_store {key : OracleCircuit} {params : Array F} {events : List Event}
    {a : Air} {r : Frame} {out : List Event}
    (p : Provider key params events .chain a r out) (checked : checkInventory key = true) :
    ((6, [cell r.cur 1, cell r.cur 2, cell r.cur 3, cell r.cur 4, cell r.cur 5, cell r.cur 6]),
      (1 : F)) ∈ events := by
  have event := p.send checked (i := arrayStore) (by simp [Route.requests])
  change ((6, [cell r.cur 1, cell r.cur 2, cell r.cur 3, cell r.cur 4, cell r.cur 5, cell r.cur 6]),
    cell r.cur 0) ∈ events at event
  simpa only [show cell r.cur 0 = 1 from p.active] using event

private theorem Provider.nonempty_eq {key : OracleCircuit} {params : Array F} {events : List Event}
    {a : Air} {r : Frame} {out : List Event}
    (p : Provider key params events .chain a r out) (checked : checkInventory key = true) :
    cell r.cur 7 = cell r.cur 2 := by
  have eq := p.polynomial checked (e := nonempty) (by simp [Route.constraints])
  simp only [nonempty, total, show cell r.cur 0 = 1 from p.active, Fin.one_mul] at eq
  grind

private theorem Provider.chain_eq {key : OracleCircuit} {params : Array F} {events : List Event}
    {a : Air} {r : Frame} {out : List Event} {gate : Swirl.Expr} {col : Nat}
    (p : Provider key params events .chain a r out) (checked : checkInventory key = true)
    (enabled : total params r gate = 1) (branch : (gate = nilGate ∧ col = 12) ∨ (gate = .cur 7 ∧ col = 44)) :
    rowDigest r 20 = rowDigest r col := by
  apply List.ext_getElem (by simp [rowDigest])
  intro i hi _
  have lt : i < 8 := by simpa [rowDigest] using hi
  have mem : digestEq gate col i ∈ Route.chain.constraints := by
    have mapped (g : Swirl.Expr) (start : Nat) :
        digestEq g start i ∈ (List.range 8).map (digestEq g start) :=
      List.mem_map_of_mem (List.mem_range.mpr lt)
    rcases branch with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ (mapped _ _)))
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _ (mapped _ _)))
  have eq := p.polynomial checked mem
  change total params r gate * (cell r.cur (20 + i) - cell r.cur (col + i)) = 0 at eq
  rw [enabled, Fin.one_mul] at eq
  simp only [rowDigest, List.getElem_map, List.getElem_range]
  grind

private theorem opening_of_chain_row {key : OracleCircuit} {params : Array F} {events : List Event}
    {a : Air} {r : Frame} {out : List Event} {level : F → Level} {levels : F → List Level}
    {log : Log}
    (p : Provider key params events .chain a r out) (checked : checkInventory key = true)
    (arrays : ArrayStore events level levels) (compress : UnitCompressLogged log events)
    (levelReads : ∀ {id d}, ((30, id :: d), (1 : F)) ∈ events → Reads log d (level id))
    (prefixReads : ∀ {id d}, id.val < (cell r.cur 1).val →
      ((32, id :: cell r.cur 8 :: d), (1 : F)) ∈ events →
      ListOpening log (cell r.cur 8) d (levels id)) :
    ListOpening log (cell r.cur 8) (rowDigest r 20) (levels (cell r.cur 1)) := by
  have ⟨_, _, kind⟩ := arrays _ _ _ _ _ _ (p.array_store checked)
  have nonemptyEq := p.nonempty_eq checked
  rcases kind with ⟨nil, value⟩ | ⟨snoc, before, value⟩
  · have enabled : total params r nilGate = 1 := by
      simp only [nilGate, minus, total, show cell r.cur 0 = 1 from p.active, nonemptyEq, nil,
        Fin.zero_mul, Fin.add_zero]
    rw [value, p.chain_eq checked enabled (.inl ⟨rfl, rfl⟩)]
    exact ListOpening.nil (scalar_logged 6 8 12 enabled compress
      (p.send checked (by simp [Route.requests])))
  · have enabled : cell r.cur 7 = 1 := nonemptyEq.trans snoc
    have child := levelReads (emit_levelChild enabled (p.send checked (i := levelChild 4 28 7)
      (by simp [Route.requests])))
    have sent := p.send checked (i := prefixRequest) (by simp [Route.requests])
    have prior := prefixReads before (by
      simpa only [prefixRequest, request, emit, List.map_cons, total, enabled, ← read_eq, read_row]
        using sent)
    have call := row_logged 36 28 44 (gate := .cur 7) enabled compress
      (p.send checked (by simp [Route.requests]))
    rw [value, p.chain_eq checked (gate := .cur 7) enabled (.inr ⟨rfl, rfl⟩)]
    exact prior.snoc child call

/-- Prefix chains use the same total length in every lookup, with strict descent
in the level-array store index. -/
theorem chain_opening_of_request {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
    {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
    {level : F → Level} {levels : F → List Level} {log : Log}
    (batch : Expressions.Batch key params pvs heights traces events) (checked : checkInventory key = true)
    (interprets : Levels.Interprets traces level) (arrays : ArrayStore events level levels)
    (seeds : Seeds params log) (good : ¬Bad log) (compress : UnitCompressLogged log events)
    {id totalLen : F} {digest : Digest} (sent : ((32, id :: totalLen :: digest), (1 : F)) ∈ events) :
    ListOpening log totalLen digest (levels id) := by
  induction rank : id.val using Nat.strong_induction_on generalizing id digest with
  | ind n ih =>
    obtain ⟨route, a, r, out, p, bus, msg⟩ := provider_of_request batch checked (by decide) sent
    cases route with
    | level | terminal => simp [Route.bus] at bus
    | chain =>
      change cell r.cur 1 :: cell r.cur 8 :: (Limbs.row 20).exprs.map (total params r) =
        id :: totalLen :: digest at msg
      rw [← read_eq, read_row] at msg
      obtain ⟨idEq, tailEq⟩ := List.cons.inj msg
      obtain ⟨totalEq, digestEq⟩ := List.cons.inj tailEq
      rw [← idEq, ← totalEq, ← digestEq]
      apply opening_of_chain_row p checked arrays compress
        (level_reads_of_request batch checked interprets seeds good compress)
      intro prior d before request
      rw [totalEq]
      exact ih _ (by rwa [← rank, ← idEq]) (totalEq ▸ request) rfl

/-- A unit LevelsHash request terminates the chain exactly at its stored length. -/
theorem levels_opening_of_request {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
    {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
    {level : F → Level} {levels : F → List Level} {log : Log}
    (batch : Expressions.Batch key params pvs heights traces events) (checked : checkInventory key = true)
    (interprets : Levels.Interprets traces level) (arrays : ArrayStore events level levels)
    (seeds : Seeds params log) (good : ¬Bad log) (compress : UnitCompressLogged log events)
    {id : F} {digest : Digest} (sent : ((31, id :: digest), (1 : F)) ∈ events) :
    ListOpening log (ofNat (levels id).length) digest (levels id) := by
  obtain ⟨route, a, r, out, p, bus, msg⟩ := provider_of_request batch checked (by decide) sent
  cases route with
  | level | chain => simp [Route.bus] at bus
  | terminal =>
    change cell r.cur 1 :: (Limbs.row 20).exprs.map (total params r) = id :: digest at msg
    rw [← read_eq, read_row] at msg
    obtain ⟨idEq, digestEq⟩ := List.cons.inj msg
    obtain ⟨provider, totalEq⟩ := p.terminal_facts checked
    have len := (arrays _ _ _ _ _ _ (provider.array_store checked)).1
    rw [← idEq, ← digestEq, len, Swirl.ofNat, Fin.ofNat_val_eq_self, ← totalEq]
    exact opening_of_chain_row provider checked arrays compress
      (level_reads_of_request batch checked interprets seeds good compress)
      (fun _ request => chain_opening_of_request batch checked interprets arrays seeds good compress request)

end VLean.K.LevelHash
