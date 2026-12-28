import Proof.K.Literals.LocalLog
import Proof.K.Literals.Digits
import Proof.K.Literals.Routing

/-! Follow the fixed chunk bus backwards from an authenticated terminal. -/

set_option autoImplicit false
set_option maxRecDepth 8192
namespace VLean.K.Literals
open Swirl J0 Expressions
open ExportCore (rowDigest)

/-- A chain following the six header digits. The end offset at every
extension is derived from the exact active chunk range constraints. -/
inductive Tail (log : Log) (kind count : Nat) (initial : Digest) :
    Nat → Digest → List Digest → Prop where
  | start : Tail log kind count initial 6 initial []
  | snoc {start stop : Nat} {left out data : Digest} {bs : List Digest} :
      Tail log kind count initial start left bs →
      start < stop →
      stop = min count (start + 8) →
      data.length = 8 →
      (∀ i (hi : i < data.length), start + i < count → ValidDigit kind count (start + i) data[i]) →
      (⟨left, data, out⟩ : Call) ∈ log →
      Tail log kind count initial stop out (bs ++ [data])

theorem Tail.absorb {log : Log} {kind count stop : Nat} {initial out : Digest} {bs : List Digest}
    (tail : Tail log kind count initial stop out bs) : Absorb log initial bs out := by
  induction tail with
  | start => exact .done
  | snoc _ _ _ _ _ call ih => exact absorb_snoc ih call

theorem Tail.offset {log : Log} {kind count stop : Nat} {initial out : Digest} {bs : List Digest}
    (tail : Tail log kind count initial stop out bs) (long : 6 ≤ count) :
    stop = min count (6 + bs.flatten.length) := by
  induction tail with
  | start => simp [Nat.min_eq_right long]
  | @snoc start stop left out data bs prior progress endEq size valid call ih =>
    have len : (bs ++ [data]).flatten.length = bs.flatten.length + 8 := by simp [size]
    rw [len]
    have startLt : start < count := Nat.lt_of_lt_of_le progress (endEq ▸ Nat.min_le_left _ _)
    have exactStart : start = 6 + bs.flatten.length := by omega
    rw [endEq, exactStart, Nat.add_assoc]

theorem Tail.digit {log : Log} {kind count stop : Nat} {initial out : Digest} {bs : List Digest}
    (tail : Tail log kind count initial stop out bs) (long : 6 ≤ count)
    (i : Nat) (hi : i < bs.flatten.length) (used : 6 + i < count) :
    ValidDigit kind count (6 + i) bs.flatten[i] := by
  induction tail with
  | start => simp at hi
  | @snoc start stop left out data bs prior progress endEq size valid call ih =>
    have startLt : start < count := Nat.lt_of_lt_of_le progress (endEq ▸ Nat.min_le_left _ _)
    have off := prior.offset long
    have exactStart : start = 6 + bs.flatten.length := by omega
    simp only [List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil] at hi ⊢
    by_cases earlier : i < bs.flatten.length
    · simpa only [List.getElem_append_left earlier] using ih earlier
    · rw [List.getElem_append_right (Nat.le_of_not_gt earlier)]
      have index : i - bs.flatten.length < data.length := by
        simp only [List.length_append] at hi
        omega
      have position : start + (i - bs.flatten.length) = 6 + i := by omega
      simpa only [position] using valid _ index (by rwa [position])

theorem message_parts {x y x' y' : F} {s t s' t' : Digest} (len : s.length = s'.length)
    (eq : [x, y] ++ s ++ t = [x', y'] ++ s' ++ t') :
    x = x' ∧ y = y' ∧ s = s' ∧ t = t' := by
  obtain ⟨xEq, rest⟩ := List.cons.inj eq
  obtain ⟨yEq, ds⟩ := List.cons.inj rest
  exact ⟨xEq, yEq, List.append_inj ds len⟩

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}

theorem Active.extendTail {a : Air} {r : Frame} {out : List Event} {log : Log}
    (h : Active key params events .chunk a r out) (bounds : Range.LookupBounds events)
    (checked : checkInventory key = true) (compress : UnitCompressLogged log events)
    (countBound : (cell r.cur 3).val < 2 ^ 28)
    {initial : Digest} {bs : List Digest}
    (prior : Tail log (cell r.cur 2).val (cell r.cur 3).val initial
      (cell r.cur 14).val (rowDigest r 258) bs) :
    Tail log (cell r.cur 2).val (cell r.cur 3).val initial (cell r.cur 15).val
      (rowDigest r 266) (bs ++ [Site.chunk.digits r]) := by
  obtain ⟨startBound, _, lt, endEq⟩ := h.chunkBounds checked bounds countBound
  refine .snoc prior lt endEq (by simp [Site.width]) ?_ (h.chunkLogged checked compress)
  intro i hi active
  have within : i < Site.chunk.width := by simpa using hi
  have valid := (h.digitFacts checked bounds startBound countBound within).1 active
  simpa only [Site.digits, Site.start, List.getElem_map, List.getElem_range] using valid

/-- Absorb the actual predecessor chain of a unit chunk request. The
anchor row supplies its type and count by uniqueness of the Expr store. -/
theorem tail_of_request {s : Site} {anchor : Air} {ar : Frame} {out : List Event} {log : Log}
    (root : Active key params events s anchor ar out)
    (batch : Batch key params pvs heights traces events) (checked : checkInventory key = true)
    (exprChecked : Expressions.checkInventory key = true) (compress : UnitCompressLogged log events)
    {stop : F} {initial result : Digest} (initialWidth : initial.length = 8)
    (request : ((93, [cell ar.cur 1, stop] ++ initial ++ result), (1 : F)) ∈ events) :
    ∃ bs, Tail log (cell ar.cur 2).val (cell ar.cur 3).val initial stop.val result bs := by
  induction rank : stop.val using Nat.strong_induction_on generalizing stop result with
  | ind n ih =>
    obtain ⟨a, r, out, chunk, message⟩ := chunk_of_request batch checked request
    obtain ⟨id, endEq, baseEq, resultEq⟩ := message_parts (by simp [rowDigest, initialWidth]) message
    obtain ⟨kind, count⟩ := chunk.sameFields root batch checked exprChecked id
    have small := chunk.countBound batch checked exprChecked
    have shape := chunk.chunkBounds checked batch.bounds small
    have prior : ∃ bs, Tail log (cell r.cur 2).val (cell r.cur 3).val initial
        (cell r.cur 14).val (rowDigest r 258) bs := by
      rcases chunk.chunkBranch checked with ⟨first, state⟩ | ⟨_, more⟩
      · rw [first, state, baseEq]
        exact ⟨[], .start⟩
      · have sent := chunk.chunkTail checked more
        rw [id, baseEq] at sent
        obtain ⟨bs, path⟩ := ih (cell r.cur 14).val (by rw [← rank, ← endEq]; exact shape.2.2.1)
          sent rfl
        exact ⟨bs, by simpa only [kind, count] using path⟩
    obtain ⟨bs, tail⟩ := prior
    exact ⟨_, by simpa only [kind, count, endEq, resultEq, rank] using
      chunk.extendTail batch.bounds checked compress small tail⟩

/-- Full terminal payload with pointwise range and canonicality facts. -/
structure Terminal (log : Log) (kind : Nat) (count : F) (digest : Digest) (xs : List F) : Prop where
  opening : Opening log (if kind = 9 then 24 else 25) count digest xs
  digit : ∀ i (hi : i < xs.length), ValidDigit kind count.val i xs[i]

theorem Terminal.canonical {log : Log} {count : F} {digest : Digest} {xs : List F}
    (h : Terminal log 9 count digest xs) : (natDigits xs).getLast? ≠ some 0 := by
  cases xs with
  | nil => simp [natDigits]
  | cons x tail =>
    let xs := x :: tail
    have hi : xs.length - 1 < xs.length := by simp [xs]
    have countEq := h.opening.length
    change xs.length = count.val at countEq
    have d := (h.digit _ hi).1 rfl
    have nonzero := d.2 (by omega)
    rw [natDigits, List.getLast?_map, List.getLast?_eq_getElem?, List.getElem?_eq_getElem hi]
    simp only [Option.map_some]
    intro zero
    have vz := congrArg Fin.val (Option.some.inj zero)
    change xs[xs.length - 1].val % Core.Arithmetic.base = 0 at vz
    exact nonzero (Fin.ext (by rwa [Nat.mod_eq_of_lt d.1] at vz))

theorem Active.terminalWithTail {a : Air} {r : Frame} {out : List Event} {log : Log}
    (h : Active key params events .header a r out)
    (checked : checkInventory key = true) (bounds : Range.LookupBounds events)
    (compress : UnitCompressLogged log events)
    (small : (cell r.cur 3).val < 2 ^ 28) {rest : List Digest}
    (enough : (cell r.cur 3).val ≤ 6 + rest.flatten.length)
    (path : Absorb log (rowDigest r 225) rest (rowDigest r 217))
    (valid : ∀ i (hi : i < rest.flatten.length), 6 + i < (cell r.cur 3).val →
      ValidDigit (cell r.cur 2).val (cell r.cur 3).val (6 + i) rest.flatten[i]) :
    Terminal log (cell r.cur 2).val (cell r.cur 3) (rowDigest r 217)
      ((Site.header.digits r ++ rest.flatten).take (cell r.cur 3).val) := by
  have tag : 24 + cell r.cur 12 = if (cell r.cur 2).val = 9 then (24 : F) else 25 := by
    rcases h.kind checked with ⟨kind, _, str⟩ | ⟨kind, _, str⟩ <;> rw [kind, str] <;> decide
  have width : (Site.header.digits r).length = 6 := by simp [Site.width]
  have len : ((Site.header.digits r ++ rest.flatten).take (cell r.cur 3).val).length =
      (cell r.cur 3).val := by
    simp only [List.length_take, List.length_append, width, Nat.min_eq_left enough]
  refine ⟨⟨?_, len⟩, ?_⟩
  · have compression := h.headerLogged checked compress
    rw [headerBlock, tag] at compression
    exact ⟨_, rest, .step compression path, rfl⟩
  · intro i hi
    have inRange : i < (cell r.cur 3).val := by rwa [len] at hi
    rw [List.getElem_take]
    by_cases inline : i < 6
    · rw [List.getElem_append_left (by simpa only [width] using inline)]
      have hd := (h.digitFacts checked bounds (show Site.header.start r < 2 ^ 28 from by change 0 < 2 ^ 28; decide)
        small (show i < Site.header.width from inline)).1 (by simpa [Site.start] using inRange)
      simpa only [Site.start, Nat.zero_add, Site.digits, List.getElem_map, List.getElem_range] using hd
    · rw [List.getElem_append_right (by rw [width]; omega)]
      have ind : i - 6 < rest.flatten.length := by
        simp only [List.length_take, List.length_append, width] at hi
        omega
      simpa only [width, show 6 + (i - 6) = i by omega] using valid _ ind (by omega)

theorem Active.terminal {a : Air} {r : Frame} {out : List Event} {log : Log}
    (h : Active key params events .header a r out)
    (batch : Batch key params pvs heights traces events)
    (checked : checkInventory key = true) (exprChecked : Expressions.checkInventory key = true)
    (compress : UnitCompressLogged log events) :
    ∃ rest : List Digest, Terminal log (cell r.cur 2).val (cell r.cur 3) (rowDigest r 217)
      ((Site.header.digits r ++ rest.flatten).take (cell r.cur 3).val) := by
  have small := h.countBound batch checked exprChecked
  rcases h.headerBranch checked batch.bounds small with ⟨long, count⟩ | ⟨_, count, eq⟩
  · obtain ⟨rest, path⟩ := tail_of_request h batch checked exprChecked compress
      (by simp [rowDigest]) (h.headerTail checked long)
    have enough := path.offset (by omega)
    exact ⟨_, h.terminalWithTail checked batch.bounds compress small (by omega)
      path.absorb (fun i hi => path.digit (by omega) i hi)⟩
  · exact ⟨_, h.terminalWithTail checked batch.bounds compress small (rest := [])
      (by simpa using count) (eq.symm ▸ Absorb.done) (by simp)⟩

end VLean.K.Literals
