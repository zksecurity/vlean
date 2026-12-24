import Proof.K.LevelHash.Routing
import Proof.K.LevelHash.Digest

set_option autoImplicit false
namespace VLean.K.LevelHash
open Swirl J0 ExportCore
open private restore read_eq Limbs.read_length from Proof.K.ExportCore
open private AtHeader seed_of_replay from Proof.K.Judgment.Setup

theorem scalar_logged {params : Array F} {r : Frame} {events : List Event} {log : Log}
    (tag : F) (col out : Nat) {gate : Swirl.Expr} (enabled : total params r gate = 1)
    (compress : UnitCompressLogged log events)
    (sent : emit params r (scalarStep tag col out gate) ∈ events) :
    (⟨zero, scalarHeader tag (cell r.cur col), rowDigest r out⟩ : Call) ∈ log := by
  let head := scalarHeader tag (cell r.cur col)
  have event : ((2, zero ++ head ++ rowDigest r out), (1 : F)) ∈ events := by
    simpa [scalarStep, request, emit, zero, head, scalarHeader, enabled, ← read_eq, read_row,
      total, List.append_assoc] using sent
  have feed : List.zipWith (· + ·) (rowDigest r out) zero = rowDigest r out := by
    apply List.ext_getElem (by simp [rowDigest, zero])
    intro i _ _
    simp only [zero, List.getElem_zipWith, List.getElem_replicate, Fin.add_zero]
  have call := compress zero head (rowDigest r out) (by simp [zero]) (by simp [head, scalarHeader])
    (by simp [rowDigest]) event
  simpa only [feed] using call

theorem row_logged {params : Array F} {r : Frame} {events : List Event} {log : Log}
    (left right out : Nat) {gate : Swirl.Expr} (enabled : total params r gate = 1)
    (compress : UnitCompressLogged log events)
    (sent : emit params r (rowStep left right out gate) ∈ events) :
    (⟨rowDigest r left, rowDigest r right, rowDigest r out⟩ : Call) ∈ log := by
  let raw := (List.range 8).map (fun i => cell r.cur (out + i) + cell r.cur (left + i) * (-1))
  have event : ((2, rowDigest r left ++ rowDigest r right ++ raw), (1 : F)) ∈ events := by
    simpa only [rowStep, request, emit, List.map_append, ← read_eq, read_row,
      List.map_map, Function.comp_def, total, minus, raw, enabled] using sent
  have feed : List.zipWith (· + ·) raw (rowDigest r left) = rowDigest r out := by
    apply restore _ _ _ (by simp [rowDigest]) (by simp [raw]) (by simp [rowDigest])
    intro i _ _ _
    simp only [raw, rowDigest, List.getElem_map, List.getElem_range]
    grind
  have call := compress _ _ _ (by simp [rowDigest]) (by simp [rowDigest])
    (by simp [raw]) event
  simpa only [feed] using call

def Seeds (params : Array F) (log : Log) : Prop :=
  ∀ i : Fin 4, Judgment.Seed params log (16 * i.val) (header (ofNat (i.val + 1)))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem seed_layout (i : Fin 4) :
    AtHeader i.val #v[ofNat (i.val + 1),0,0,0,0,0,0,0] := by
  fin_cases i <;> refine ⟨rfl, ?_, rfl⟩ <;>
    rw [← Array.getElem?_toList, SetupData.steps, Array.toList_flatten] <;> rfl

theorem seeds_of_replay {arena : Nat → Vector F 8} {params : Array F} {log : Log}
    (replay : SetupReplay arena params log) : Seeds params log :=
  fun i => seed_of_replay replay (seed_layout i)

def Kind.blocks (k : Kind) (r : Frame) : List Digest :=
  match k with
  | .zero => [header 1]
  | .param => [scalarHeader 5 (cell r.cur 3)]
  | .succ => [header 2, rowDigest r 8]
  | .max => [header 3, rowDigest r 8, rowDigest r 16]
  | .imax => [header 4, rowDigest r 8, rowDigest r 16]

theorem Provider.level_hash {key : OracleCircuit} {params : Array F} {events : List Event}
    {k : Kind} {a : Air} {r : Frame} {out : List Event} {log : Log}
    (p : Provider key params events (.level k) a r out) (checked : checkInventory key = true)
    (seeds : Seeds params log) (compress : UnitCompressLogged log events) :
    Absorb log zero (k.blocks r) (k.output.read params r) := by
  have live : cell r.cur 0 = 1 := p.active
  cases k
  case zero =>
    rw [Kind.output, read_params]
    exact .step (seeds 0).start .done
  case param =>
    rw [Kind.output, read_row]
    exact .step (scalar_logged 5 3 8 (gate := .cur 0) live compress
      (p.send checked (by simp [Route.requests, Kind.requests]))) .done
  case succ =>
    rw [Kind.output, read_row]
    have call := logged_seedStep (route := hashRoute) 16 (.row 8) 16 (seeds 1).negative compress live
      (p.send checked (by simp [Route.requests, Kind.requests]))
    rw [read_row] at call
    exact .step (seeds 1).start (.step call .done)
  case max =>
    rw [Kind.output, read_row]
    have call := logged_seedStep (route := hashRoute) 32 (.row 8) 24 (seeds 2).negative compress live
      (p.send checked (by simp [Route.requests, Kind.requests, Kind.requests.binary]))
    rw [read_row] at call
    exact .step (seeds 2).start (.step call (.step (row_logged 24 16 32 (gate := .cur 0) live compress
      (p.send checked (by simp [Route.requests, Kind.requests, Kind.requests.binary]))) .done))
  case imax =>
    rw [Kind.output, read_row]
    have call := logged_seedStep (route := hashRoute) 48 (.row 8) 24 (seeds 3).negative compress live
      (p.send checked (by simp [Route.requests, Kind.requests, Kind.requests.binary]))
    rw [read_row] at call
    exact .step (seeds 3).start (.step call (.step (row_logged 24 16 32 (gate := .cur 0) live compress
      (p.send checked (by simp [Route.requests, Kind.requests, Kind.requests.binary]))) .done))

end VLean.K.LevelHash
