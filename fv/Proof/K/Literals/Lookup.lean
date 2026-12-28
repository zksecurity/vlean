import Proof.K.Literals.DigitRouting

set_option autoImplicit false
set_option maxRecDepth 8192
namespace VLean.K.Literals
open Swirl J0 Expressions
open ExportCore (rowDigest)

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}

theorem Active.terminalAtDigit {s : Site} {a : Air} {r : Frame} {out : List Event}
    {log : Log} {i : Nat} (h : Active key params events s a r out)
    (batch : Batch key params pvs heights traces events) (checked : checkInventory key = true)
    (exprChecked : Expressions.checkInventory key = true) (compress : UnitCompressLogged log events)
    (hi : i < s.width) (present : s.start r + i < (cell r.cur 3).val) :
    ∃ a' r' out' xs, Active key params events .header a' r' out' ∧
      cell r'.cur 1 = cell r.cur 1 ∧ cell r'.cur 2 = cell r.cur 2 ∧ cell r'.cur 3 = cell r.cur 3 ∧
      Terminal log (cell r.cur 2).val (cell r.cur 3) (rowDigest r' 217) xs ∧
      xs[s.start r + i]? = some (cell r.cur (s.digitCol i)) := by
  have digit : (s.digits r)[i]? = some (cell r.cur (s.digitCol i)) := by
    simp [Site.digits, List.getElem?_range hi]
  cases s
  · obtain ⟨rest, terminal⟩ := h.terminal batch checked exprChecked compress
    refine ⟨a, r, out, _, h, rfl, rfl, rfl, terminal, ?_⟩
    simp only [Site.start, Nat.zero_add] at present ⊢
    change ((Site.header.digits r ++ rest.flatten).take (cell r.cur 3).val)[i]? = _
    rw [List.getElem?_take_of_lt present, List.getElem?_append_left (by simpa using hi)]
    exact digit
  · obtain ⟨prior, path⟩ := h.priorTail batch checked exprChecked compress
    have hc := h.countBound batch checked exprChecked
    have shape := h.chunkBounds checked batch.bounds hc
    have long : 6 ≤ (cell r.cur 3).val := by
      change (cell r.cur 14).val + i < _ at present
      exact shape.2.1.trans (by omega)
    have start := path.offset long
    have lengthEq : (cell r.cur 14).val = 6 + prior.flatten.length := by
      change (cell r.cur 14).val + i < _ at present
      omega
    obtain ⟨a', r', out', suffix, head, id, kind, count, tail⟩ :=
      h.completeTail batch checked exprChecked compress (h.extendTail batch.bounds checked compress hc path)
    have enough := tail.offset (by rwa [count])
    let rest := (prior ++ [Site.chunk.digits r]) ++ suffix
    have lengthEnough : (cell r'.cur 3).val ≤ 6 + rest.flatten.length := by
      change (cell r'.cur 3).val = min (cell r'.cur 3).val (6 + rest.flatten.length) at enough
      omega
    let xs := (Site.header.digits r' ++ rest.flatten).take (cell r'.cur 3).val
    have terminal := head.terminalWithTail checked batch.bounds compress
      (head.countBound batch checked exprChecked) lengthEnough tail.absorb
      (fun j hj => tail.digit (by rwa [count]) j hj)
    change Terminal log (cell r'.cur 2).val (cell r'.cur 3) (rowDigest r' 217) xs at terminal
    rw [kind, count] at terminal
    refine ⟨a', r', out', xs, head, id, kind, count, terminal, ?_⟩
    change (cell r.cur 14).val + i < _ at present
    change ((Site.header.digits r' ++ rest.flatten).take (cell r'.cur 3).val)[(cell r.cur 14).val + i]? = _
    rw [List.getElem?_take_of_lt (by rwa [count])]
    have hdr : (Site.header.digits r').length = 6 := by simp [Site.width]
    rw [List.getElem?_append_right (by rw [hdr]; omega), hdr, lengthEq]
    simp only [rest, List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil,
      List.append_assoc]
    rw [show 6 + prior.flatten.length + i - 6 = prior.flatten.length + i by omega,
      List.getElem?_append_right (by omega),
      show prior.flatten.length + i - prior.flatten.length = i by omega,
      List.getElem?_append_left (by simpa using hi)]
    exact digit

/-- A digit request determines its value in a terminal payload at the
actual Expr store's commitment, even when its provider is a separate chunk. -/
theorem terminal_of_digit_request {id pos value : F} {natural : Bool}
    (batch : Batch key params pvs heights traces events) (checked : checkInventory key = true)
    (exprChecked : Expressions.checkInventory key = true)
    (commitChecked : ClosedExpr.checkCommitInventory key = true)
    (sent : (((if natural then 95 else 115), [id, pos, value]), (1 : F)) ∈ events) :
    ∃ trace j fields a r out xs, Stores.ReadAt traces (.expr 1) trace j id fields ∧
      let store := frameAt trace #[] j
      Active key params events .header a r out ∧ cell r.cur 1 = id ∧
      cell r.cur 2 = (if natural then 9 else 10) ∧ cell r.cur 3 = cell store.cur 10 ∧
      rowDigest r 217 = L.cols store.cur 102 8 ∧
      Terminal (localLog events) (if natural then 9 else 10) (cell store.cur 10)
        (L.cols store.cur 102 8) xs ∧ xs[pos.val]? = some value := by
  obtain ⟨s, a, r, out, i, provider, hi, idEq, kind, posEq, present, valueEq⟩ :=
    digit_of_request batch checked exprChecked sent
  obtain ⟨a', r', out', xs, header, headerId, headerKind, headerCount, terminal, digit⟩ :=
    provider.terminalAtDigit batch checked exprChecked (localLog_logged events) hi (posEq ▸ present)
  obtain ⟨trace, j, found⟩ := header.store batch checked exprChecked
  have count := (store_kind_count found).2
  have digest := (rowDigest_cols r' 217).trans
    (header.commit_eq batch checked exprChecked commitChecked found)
  have opened : Terminal (localLog events) (cell r'.cur 2).val (cell r'.cur 3)
      (rowDigest r' 217) xs := by simpa only [headerKind, headerCount] using terminal
  rw [headerKind, kind, count, digest] at opened
  rw [kind] at headerKind
  refine ⟨trace, j, L.cols r'.cur 2 8, a', r', out', xs, ?_, header, headerId.trans idEq.symm,
    headerKind, count, digest, ?_, ?_⟩
  · rwa [headerId, ← idEq] at found
  · cases natural <;> simpa using opened
  · simpa only [posEq, valueEq] using digit

end VLean.K.Literals
