import Proof.K.LevelHash.Compression
import Proof.K.Levels

set_option autoImplicit false
namespace VLean.K.LevelHash
open Swirl J0 ExportCore
open private read_eq from Proof.K.ExportCore

private theorem Kind.code_injective {k l : Kind} (eq : Swirl.ofNat k.code = Swirl.ofNat l.code) : k = l := by
  cases k <;> cases l <;> first | rfl | exact absurd eq (by decide)

private theorem Provider.level_code {key : OracleCircuit} {params : Array F} {events : List Event}
    {k : Kind} {a : Air} {r : Frame} {out : List Event}
    (p : Provider key params events (.level k) a r out) (checked : checkInventory key = true) :
    cell r.cur 2 = ofNat k.code := by
  have live : cell r.cur 0 = 1 := p.active
  have h := p.polynomial checked (e := k.codeCheck) (by simp [Route.constraints])
  by_cases z : k = .zero
  · subst k
    change cell r.cur 2 = 0
    simpa only [Kind.codeCheck, ite_true, total, live, Fin.one_mul] using h
  · simp only [Kind.codeCheck, ite_eq_right z, total, live, Fin.one_mul] at h
    grind

theorem emit_levelChild {params : Array F} {r : Frame} {events : List Event}
    {id digest gate : Nat} (enabled : cell r.cur gate = 1)
    (sent : emit params r (levelChild id digest gate) ∈ events) :
    ((30, cell r.cur id :: rowDigest r digest), (1 : F)) ∈ events := by
  simpa only [levelChild, request, emit, List.map_cons, ← read_eq, read_row, total, enabled] using sent

/-- Each unit LevelHash request decodes to its checked local level. -/
theorem level_reads_of_request {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
    {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
    {read : F → Level} {log : Log}
    (batch : Expressions.Batch key params pvs heights traces events) (checked : checkInventory key = true)
    (interprets : Levels.Interprets traces read) (seeds : Seeds params log) (good : ¬Bad log)
    (compress : UnitCompressLogged log events)
    {id : F} {digest : Digest} (sent : ((30, id :: digest), (1 : F)) ∈ events) :
    Reads log digest (read id) := by
  induction rank : id.val using Nat.strong_induction_on generalizing id digest with
  | ind n ih =>
    obtain ⟨route, a, r, out, p, bus, msg⟩ := provider_of_request batch checked (by decide) sent
    cases route with
    | terminal | chain => contradiction
    | level k =>
      change cell r.cur 1 :: k.output.exprs.map (total params r) = id :: digest at msg
      obtain ⟨idEq, digestEq⟩ := List.cons.inj msg
      have live : cell r.cur 0 = 1 := p.active
      let x := cell r.cur 3
      let y := cell r.cur 4
      have store : ((4, id :: [cell r.cur 2, x, y, cell r.cur 5, cell r.cur 6, cell r.cur 7]),
          (1 : F)) ∈ events := by
        have event := p.send checked (i := levelStore)
          (by cases k <;> simp [Route.requests, Kind.requests, Kind.requests.binary])
        rw [← idEq]
        change ((4, [cell r.cur 1, cell r.cur 2, x, y, cell r.cur 5, cell r.cur 6, cell r.cur 7]),
          cell r.cur 0) ∈ events at event
        simpa only [live] using event
      obtain ⟨boundary, balance, onlyBus⟩ := batch.balance
      obtain ⟨row, _, fields, denotes⟩ :=
        interprets.lookup batch.decoded batch.stores batch.evaluation balance onlyBus store
      simp only [List.cons.injEq, and_true] at fields
      obtain ⟨tag, hx, hy, _⟩ := fields
      have code := tag.symm.trans (p.level_code checked)
      have hash := p.level_hash checked seeds compress
      rw [read_eq, digestEq] at hash
      have child (col digestCol : Nat) (before : (cell r.cur col).val < id.val)
          (mem : levelChild col digestCol 0 ∈ k.requests) :
          Reads log (rowDigest r digestCol) (read (cell r.cur col)) :=
        ih _ (rank ▸ before) (emit_levelChild live (p.send checked mem)) rfl
      rcases denotes.constructor with
        ⟨kind, value⟩ | ⟨kind, value⟩ | ⟨kind, _, before, value⟩ |
        ⟨kind, _, _, beforeX, beforeY, value⟩ | ⟨kind, _, _, beforeX, beforeY, value⟩
      · have hk : k = .zero := Kind.code_injective (code.symm.trans kind)
        subst k
        rw [value]
        exact Reads.zero good hash
      · have hk : k = .param := Kind.code_injective (code.symm.trans kind)
        subst k
        rw [value, ← hx]
        exact Reads.param good hash
      · have hk : k = .succ := Kind.code_injective (code.symm.trans kind)
        subst k
        rw [value, ← hx]
        exact Reads.succ good hash (child 3 8 (by change x.val < id.val; rwa [hx]) (by simp [Kind.requests]))
      · have hk : k = .max := Kind.code_injective (code.symm.trans kind)
        subst k
        rw [value, ← hx, ← hy]
        exact Reads.max good hash
          (child 3 8 (by change x.val < id.val; rwa [hx]) (by simp [Kind.requests, Kind.requests.binary]))
          (child 4 16 (by change y.val < id.val; rwa [hy]) (by simp [Kind.requests, Kind.requests.binary]))
      · have hk : k = .imax := Kind.code_injective (code.symm.trans kind)
        subst k
        rw [value, ← hx, ← hy]
        exact Reads.imax good hash
          (child 3 8 (by change x.val < id.val; rwa [hx]) (by simp [Kind.requests, Kind.requests.binary]))
          (child 4 16 (by change y.val < id.val; rwa [hy]) (by simp [Kind.requests, Kind.requests.binary]))

end VLean.K.LevelHash
