import Proof.K.Literals

/-! Recover the padding dropped by the literal payload reader. Every value
absorbed by a checked header or chunk beyond the stated count is zero. -/

set_option autoImplicit false
set_option maxRecDepth 8192
namespace VLean.K.Nested.LiteralHash
open Swirl J0 Expressions Literals
open ExportCore (rowDigest)
open private before_eq from Proof.K.Literals.Digits
local notation "c" => Swirl.Expr.cur

def ZeroPadding (count start : Nat) (xs : Digest) : Prop :=
  ∀ i (hi : i < xs.length), count ≤ start + i → xs[i] = 0

private theorem padded_append {count start : Nat} {xs ys : Digest}
    (left : ZeroPadding count start xs) (right : ZeroPadding count (start + xs.length) ys) :
    ZeroPadding count start (xs ++ ys) := by
  intro i hi unused
  by_cases earlier : i < xs.length
  · rw [List.getElem_append_left earlier]
    exact left i earlier unused
  · rw [List.getElem_append_right (Nat.le_of_not_gt earlier)]
    exact right _ _ (by omega)

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}

private theorem digit_padding {s : Site} {a : Air} {r : Frame} {out : List Event}
    (h : Active key params events s a r out) (bounds : Range.LookupBounds events)
    (checked : Literals.checkInventory key = true)
    (startBound : s.start r < 2 ^ 28) :
    ZeroPadding (cell r.cur 3).val (s.start r) (s.digits r) := by
  intro i hi unused
  have within : i < s.width := by simpa using hi
  let d := s.digitCol i
  let used := c (d+2)
  let pad := minus live used
  obtain ⟨zero, splitBound⟩ := h.digitReq checked bounds within
  have bit := zero (used.mul ((Swirl.Expr.lit (-1)).add used))
    (by simp [Site.digitRequirements, Expressions.zeroTest, d, used, columnBit])
  change cell r.cur (d+2) * ((-1 : F) + cell r.cur (d+2)) = 0 at bit
  have off : cell r.cur (d+2) = 0 := by
    rcases (babyBear_mul_eq_zero _ _).mp bit with off | on
    · exact off
    · have enabled : total params r used = 1 := by simp only [used, total]; grind
      have before := splitBound used (s.before i) (d+3) (d+4)
        (by simp [Site.digitRequirements, Expressions.zeroTest, d, used]) enabled
      have pos := position_val (params := params) within startBound
      have inRange : s.start r + i < (cell r.cur 3).val := by
        have positionBound : (total params r (s.position i)).val < 2 ^ 28 + 8 := by
          have small : i < 8 := by cases s <;> simp [Site.width] at within <;> omega
          omega
        have eq := before_eq (s := s) (params := params) (r := r) (i := i)
        let x := total params r (s.position i)
        let y := total params r (s.before i)
        change y.val < 2 ^ 28 at before
        change x.val = _ at pos
        change x.val < _ at positionBound
        have sum : x + 1 + y = cell r.cur 3 := by change y = cell r.cur 3 - x - 1 at eq; grind
        have val := congrArg Fin.val sum
        have h1 : x.val + (1 : F).val < 2013265921 := by change x.val + 1 < _; omega
        have h2 : (x + 1).val + y.val < 2013265921 := by rw [add_small h1]; change x.val + 1 + y.val < _; omega
        rw [add_small h2, add_small h1] at val
        change x.val + 1 + y.val = _ at val
        omega
      exact False.elim (by omega)
  have z := zero (pad.mul (c d)) (by simp [Site.digitRequirements, d, pad, used])
  simpa only [Site.digits, List.getElem_map, List.getElem_range, total, total_minus,
    pad, live, used, h.on, off, show (1 : F) - 0 = 1 from rfl, Fin.one_mul, d] using z

private theorem padded_tail {s : Site} {anchor : Air} {ar : Frame} {out : List Event} {log : Log}
    (root : Active key params events s anchor ar out)
    (batch : Expressions.Batch key params pvs heights traces events)
    (checked : Literals.checkInventory key = true) (exprChecked : Expressions.checkInventory key = true)
    (compress : UnitCompressLogged log events)
    {stop : F} {initial result : Digest} (initialWidth : initial.length = 8)
    (request : ((93, [cell ar.cur 1, stop] ++ initial ++ result), (1 : F)) ∈ events) :
    ∃ bs, Tail log (cell ar.cur 2).val (cell ar.cur 3).val initial stop.val result bs ∧
      ZeroPadding (cell ar.cur 3).val 6 bs.flatten := by
  induction rank : stop.val using Nat.strong_induction_on generalizing stop result with
  | ind n ih =>
    obtain ⟨a, r, out, chunk, message⟩ := chunk_of_request batch checked request
    obtain ⟨id, endEq, baseEq, resultEq⟩ := message_parts (by simp [rowDigest, initialWidth]) message
    obtain ⟨kind, count⟩ := chunk.sameFields root batch checked exprChecked id
    have small := chunk.countBound batch checked exprChecked
    obtain ⟨startBound, lower, progress, endMin⟩ := chunk.chunkBounds checked batch.bounds small
    have prior : ∃ bs, Tail log (cell r.cur 2).val (cell r.cur 3).val initial
        (cell r.cur 14).val (rowDigest r 258) bs ∧ ZeroPadding (cell r.cur 3).val 6 bs.flatten := by
      rcases chunk.chunkBranch checked with ⟨first, state⟩ | ⟨_, more⟩
      · rw [first, state, baseEq]
        exact ⟨[], .start, by simp [ZeroPadding]⟩
      · have sent := chunk.chunkTail checked more
        rw [id, baseEq] at sent
        obtain ⟨bs, path, padding⟩ := ih (cell r.cur 14).val
          (by rw [← rank, ← endEq]; exact progress) sent rfl
        exact ⟨bs, by simpa only [kind, count] using path, by simpa only [count] using padding⟩
    obtain ⟨bs, tail, padding⟩ := prior
    have startLt : (cell r.cur 14).val < (cell r.cur 3).val := by omega
    have offset := tail.offset (by omega)
    rw [Nat.min_eq_right (by omega : 6 + bs.flatten.length ≤ (cell r.cur 3).val)] at offset
    have padded := digit_padding chunk batch.bounds checked startBound
    change ZeroPadding (cell r.cur 3).val (cell r.cur 14).val (Site.chunk.digits r) at padded
    rw [offset] at padded
    refine ⟨bs ++ [Site.chunk.digits r], ?_, ?_⟩
    · simpa only [kind, count, endEq, resultEq, rank] using
        chunk.extendTail batch.bounds checked compress small tail
    · simpa only [List.flatten_append, List.flatten_cons, List.flatten_nil,
        List.append_nil, count] using padded_append padding padded

private theorem tail_shape {log : Log} {kind count stop : Nat} {initial out : Digest}
    {bs : List Digest} (tail : Tail log kind count initial stop out bs) :
    (∀ data ∈ bs, List.length data = 8) ∧ (bs ≠ [] → 6 + bs.flatten.length < count + 8) := by
  cases tail with
  | start => simp
  | @snoc start stop left out data bs prior progress endEq size valid call =>
    refine ⟨?_, ?_⟩
    · intro block mem
      rcases List.mem_append.mp mem with earlier | last
      · exact (tail_shape prior).1 _ earlier
      · simpa only [List.mem_singleton.mp last] using size
    · intro _
      have startLt : start < count := by omega
      have lower : 6 ≤ start := by cases prior <;> omega
      have off := prior.offset (by omega)
      simp only [List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil,
        List.length_append, size]
      omega

/-- The opening includes the complete fixed-width blocks and their actual
padding. The last chunk is present only when the payload extends into it. -/
structure PackedOpening (log : Log) (tag count : F) (digest : Digest) (xs : Digest) : Prop where
  blocks : ∃ inline rest, Absorb log zero ((tag :: count :: inline) :: rest) digest ∧
    inline.length = 6 ∧ (∀ block ∈ rest, List.length block = 8) ∧
    count.val ≤ 6 + rest.flatten.length ∧ (rest ≠ [] → 6 + rest.flatten.length < count.val + 8) ∧
    xs = (inline ++ rest.flatten).take count.val ∧ ZeroPadding count.val 0 (inline ++ rest.flatten)

theorem packed_terminal {a : Air} {r : Frame} {out : List Event} {log : Log}
    (h : Active key params events .header a r out)
    (batch : Expressions.Batch key params pvs heights traces events)
    (checked : Literals.checkInventory key = true) (exprChecked : Expressions.checkInventory key = true)
    (compress : UnitCompressLogged log events) :
    ∃ xs, Terminal log (cell r.cur 2).val (cell r.cur 3) (rowDigest r 217) xs ∧
      PackedOpening log (if (cell r.cur 2).val = 9 then 24 else 25) (cell r.cur 3)
        (rowDigest r 217) xs := by
  have small := h.countBound batch checked exprChecked
  have headerPadding := digit_padding h batch.bounds checked (by decide : 0 < 2 ^ 28)
  have tag : 24 + cell r.cur 12 = if (cell r.cur 2).val = 9 then (24 : F) else 25 := by
    rcases h.kind checked with ⟨kind, _, str⟩ | ⟨kind, _, str⟩ <;> rw [kind, str] <;> decide
  have header := h.headerLogged checked compress
  rw [headerBlock, tag] at header
  have width : (Site.header.digits r).length = 6 := by simp [Site.width]
  have finish {rest : List Digest} (enough : (cell r.cur 3).val ≤ 6 + rest.flatten.length)
      (path : Absorb log (rowDigest r 225) rest (rowDigest r 217))
      (valid : ∀ i (hi : i < rest.flatten.length), 6 + i < (cell r.cur 3).val →
        ValidDigit (cell r.cur 2).val (cell r.cur 3).val (6 + i) rest.flatten[i])
      (widths : ∀ block ∈ rest, List.length block = 8)
      (tight : rest ≠ [] → 6 + rest.flatten.length < (cell r.cur 3).val + 8)
      (padding : ZeroPadding (cell r.cur 3).val 6 rest.flatten) :
      ∃ xs, Terminal log (cell r.cur 2).val (cell r.cur 3) (rowDigest r 217) xs ∧
        PackedOpening log (if (cell r.cur 2).val = 9 then 24 else 25) (cell r.cur 3)
          (rowDigest r 217) xs := by
    have pad := padded_append headerPadding
      (by simpa only [Site.start, width, Nat.zero_add] using padding :
        ZeroPadding (cell r.cur 3).val (Site.header.start r + (Site.header.digits r).length) rest.flatten)
    exact ⟨_, h.terminalWithTail checked batch.bounds compress small enough path valid,
      ⟨_, _, .step header path, width, widths, enough, tight, rfl, pad⟩⟩
  rcases h.headerBranch checked batch.bounds small with ⟨long, count⟩ | ⟨_, count, eq⟩
  · obtain ⟨rest, path, padding⟩ := padded_tail h batch checked exprChecked compress
      (by simp [rowDigest]) (h.headerTail checked long)
    have enough := path.offset (by omega)
    have shape := tail_shape path
    exact finish (by omega) path.absorb (fun i hi => path.digit (by omega) i hi)
      shape.1 shape.2 padding
  · exact finish (rest := []) (by simpa using count) (eq.symm ▸ Absorb.done) (by simp)
      (by simp) (by simp) (by simp [ZeroPadding])

end VLean.K.Nested.LiteralHash
