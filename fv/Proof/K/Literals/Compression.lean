import Proof.K.Literals.Segments

set_option autoImplicit false
namespace VLean.K.Literals
open Swirl J0
open ExportCore (rowDigest)
open private restore from Proof.K.ExportCore
local notation "c" => Swirl.Expr.cur

variable {key : OracleCircuit} {params : Array F} {events : List Event}
  {a : Air} {r : Frame} {out : List Event} {log : Log}

def headerBlock (r : Frame) : Digest :=
  (24 + cell r.cur 12) :: cell r.cur 3 :: Site.header.digits r

theorem Active.headerLogged (h : Active key params events .header a r out)
    (checked : checkInventory key = true) (compress : UnitCompressLogged log events) :
    (⟨J0.zero, headerBlock r, rowDigest r 225⟩ : Call) ∈ log := by
  have sent := h.send checked (it := Site.header.compressRequest) (by simp [Site.interactions])
  have event : ((2, J0.zero ++ headerBlock r ++ rowDigest r 225), (1 : F)) ∈ events := by
    simpa only [emit, Site.compressRequest, request, List.map_append, List.map_replicate,
      List.map_cons, List.map_nil, total_rowCols, total_digitExprs, total, J0.zero, headerBlock,
      live, h.on, List.append_assoc, List.cons_append, List.nil_append] using sent
  have call := compress _ _ _ (by simp [J0.zero]) (by simp [headerBlock, Site.width])
    (by simp [rowDigest]) event
  have feed : List.zipWith (· + ·) (rowDigest r 225) J0.zero = rowDigest r 225 := by
    apply List.ext_getElem (by simp [rowDigest, J0.zero])
    intro i _ _
    simp only [J0.zero, List.getElem_zipWith, List.getElem_replicate, Fin.add_zero]
  rwa [feed] at call

theorem Active.chunkLogged (h : Active key params events .chunk a r out)
    (checked : checkInventory key = true) (compress : UnitCompressLogged log events) :
    (⟨rowDigest r 258, Site.chunk.digits r, rowDigest r 266⟩ : Call) ∈ log := by
  let raw := (List.range 8).map (fun i => cell r.cur (274+i) - cell r.cur (258+i))
  have sent := h.send checked (it := Site.chunk.compressRequest) (by simp [Site.interactions])
  have event : ((2, rowDigest r 258 ++ Site.chunk.digits r ++ raw), (1 : F)) ∈ events := by
    simpa only [emit, Site.compressRequest, request, List.map_append, total_rowCols,
      total_digitExprs, List.map_map, Function.comp_def, total_minus, total, live, h.on, raw]
      using sent
  have call := compress _ _ _ (by simp [rowDigest]) (by simp [Site.width]) (by simp [raw]) event
  have feed : List.zipWith (· + ·) raw (rowDigest r 258) = rowDigest r 274 := by
    apply restore _ _ _ (by simp [rowDigest]) (by simp [raw]) (by simp [rowDigest])
    intro i _ _ _
    simp only [rowDigest, raw, List.getElem_map, List.getElem_range]
    grind
  have chain := h.digestEq checked (gate := live) (l := 266) (rcol := 274)
    (fun req mem => by simp [Site.requirements, Expressions.zeroTest, mem]) h.on
  rwa [feed, ← chain] at call

theorem absorb_snoc {log : Log} {start stop out x : Digest} {bs : List Digest}
    (h : Absorb log start bs stop) (call : (⟨stop, x, out⟩ : Call) ∈ log) :
    Absorb log start (bs ++ [x]) out := by
  induction h with
  | done => exact .step call .done
  | step h _ ih => exact .step h (ih call)

end VLean.K.Literals
