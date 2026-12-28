import Proof.K.Literals.Chain

/-! Follow a chunk's mandatory consumer through strictly increasing end offsets
to the terminal header for its Expr identifier. -/

set_option autoImplicit false
set_option maxRecDepth 8192
namespace VLean.K.Literals
open Swirl J0 Expressions
open ExportCore (rowDigest)

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}

theorem Active.priorTail {a : Air} {r : Frame} {out : List Event} {log : Log}
    (chunk : Active key params events .chunk a r out)
    (batch : Batch key params pvs heights traces events) (checked : checkInventory key = true)
    (exprChecked : Expressions.checkInventory key = true) (compress : UnitCompressLogged log events) :
    ∃ prefixBlocks, Tail log (cell r.cur 2).val (cell r.cur 3).val (rowDigest r 250)
      (cell r.cur 14).val (rowDigest r 258) prefixBlocks := by
  rcases chunk.chunkBranch checked with ⟨first, state⟩ | ⟨_, more⟩
  · rw [first, state]
    exact ⟨[], .start⟩
  · exact tail_of_request chunk batch checked exprChecked compress (by simp [rowDigest])
      (chunk.chunkTail checked more)

theorem Active.completeTail {a : Air} {r : Frame} {out : List Event} {log : Log}
    (chunk : Active key params events .chunk a r out)
    (batch : Batch key params pvs heights traces events) (checked : checkInventory key = true)
    (exprChecked : Expressions.checkInventory key = true) (compress : UnitCompressLogged log events)
    {bs : List Digest} (path : Tail log (cell r.cur 2).val (cell r.cur 3).val (rowDigest r 250)
      (cell r.cur 15).val (rowDigest r 266) bs) :
    ∃ ha hr hout suffix, Active key params events .header ha hr hout ∧
      cell hr.cur 1 = cell r.cur 1 ∧ cell hr.cur 2 = cell r.cur 2 ∧ cell hr.cur 3 = cell r.cur 3 ∧
      Tail log (cell hr.cur 2).val (cell hr.cur 3).val (rowDigest hr 225)
        (cell hr.cur 3).val (rowDigest hr 217) (bs ++ suffix) := by
  induction rank : (cell r.cur 3).val - (cell r.cur 15).val using
      Nat.strong_induction_on generalizing a r out bs with
  | ind n ih =>
    obtain ⟨site, a', r', out', consumer, on, msg⟩ :=
      consumer_of_chunk batch checked (chunk.chunkEnd checked)
    obtain ⟨id, offset, initial, digest⟩ :
        cell r'.cur 1 = cell r.cur 1 ∧
        (if site = .header then cell r'.cur 3 else cell r'.cur 14) = cell r.cur 15 ∧
        rowDigest r' (if site = .header then 225 else 250) = rowDigest r 250 ∧
        rowDigest r' (if site = .header then 217 else 258) = rowDigest r 266 := by
      cases site <;> apply message_parts (by simp [rowDigest]) <;>
        simpa only [Site.chunkRequest, request, List.map_append, List.map_cons, List.map_nil,
          total, total_rowCols, ite_true, reduceCtorEq, ite_false] using msg
    obtain ⟨kind, count⟩ := consumer.sameFields chunk batch checked exprChecked id
    cases site
    · simp only [ite_true] at offset initial digest
      have aligned : Tail log (cell r.cur 2).val (cell r.cur 3).val (rowDigest r 250)
          (cell r'.cur 3).val (rowDigest r 266) bs := by rwa [offset]
      exact ⟨a', r', out', [], consumer, id, kind, count,
        by simpa only [List.append_nil, kind, count, initial, digest] using aligned⟩
    · simp only [reduceCtorEq, ite_false] at offset initial digest
      have prior : Tail log (cell r'.cur 2).val (cell r'.cur 3).val (rowDigest r' 250)
          (cell r'.cur 14).val (rowDigest r' 258) bs := by
        simpa only [kind, count, initial, offset, digest] using path
      have small := consumer.countBound batch checked exprChecked
      have next := consumer.extendTail batch.bounds checked compress small prior
      have shape := consumer.chunkBounds checked batch.bounds small
      have smaller : (cell r'.cur 3).val - (cell r'.cur 15).val < n := by
        have lt := shape.2.2.1
        have eq := shape.2.2.2
        rw [offset] at lt
        rw [offset, count] at eq
        rw [← rank, count]
        omega
      obtain ⟨ha, hr, hout, suffix, header, idEq, kindEq, countEq, terminal⟩ :=
        ih _ smaller consumer next rfl
      exact ⟨ha, hr, hout, Site.chunk.digits r' :: suffix, header, idEq.trans id,
        kindEq.trans kind, countEq.trans count, by simpa only [List.append_assoc,
          List.singleton_append] using terminal⟩

end VLean.K.Literals
