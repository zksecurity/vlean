import Proof.K.Nested.Select.Alias

/-! NpPairs, NpPairsNo, NpPairLit and NpPairNo (buses 312 to 315), and the
class key buses NpKeyMatch and NpKeyMatchNo (310 and 311). -/

set_option autoImplicit false
namespace VLean.K.Nested.Select
open Swirl Expressions CoreSoundness
open Core.Families.Nested.PublicCheck
open Judgment.Application (Store)
open Judgment.Normal (Active provider_of_request)
open LevelNorm (Member Split on eq need natural)
open Infer (Bundle Unit readE readA)
open Apart (Header Identity bounds_at array_length)
open ConLeche (targetCanonParams)

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders} {B : Bundle} {H : Header} {digest : ConLeche.Literal → List F}
  {block first : F} {m : Member} {r : Frame}

/-- The class and parameter image which a pair of parameters is compared at. -/
def image (H : Header) (e : ConLeche.Expr) : ConLeche.Expr := H.absM (targetCanonParams H.pfvs e)

/-- `NpRepF` at the header parameters followed by `NpRepConst` at the header
arrays computes the image. -/
theorem image_of_requests
    (store : Store key params pvs heights traces events (Arrays.withLevels d traces))
    (checks : HelperChecks key) (reads : Outside events d traces block first B H)
    (ident : Identity events d traces B digest)
    {ps holes tHoles phs chs idLv shLv recLv elim names recs apps : F}
    (header : Unit events 223 [block, first, ps, holes, tHoles, phs, chs, idLv, shLv, recLv, elim,
      names, recs, apps]) {e mid out : F} (canon : Unit events 176 [e, ps, mid])
    (abs : Unit events 180 [mid, names, shLv, tHoles, out]) :
    readE B d traces out = image H (readE B d traces e) := by
  obtain ⟨table, types, members, levels⟩ := reads.header header
  rw [Apart.absM_of_request store checks.apart ident members levels types abs,
    Apart.canon_of_request store checks.apart reads.openers table canon, image]

/-- The array length of the header parameters. -/
theorem width_of_request
    (store : Store key params pvs heights traces events (Arrays.withLevels d traces))
    (reads : Outside events d traces block first B H) (live : Active params events m r)
    {start : Nat} (mem : Apps.arrayRecord m.selector start ∈ m.reads)
    {holes tHoles phs chs idLv shLv recLv elim names recs apps : F}
    (header : Unit events 223 [block, first, cell r.cur start, holes, tHoles, phs, chs, idLv, shLv,
      recLv, elim, names, recs, apps]) :
    H.pfvs.length = (cell r.cur (start+4)).val ∧ (cell r.cur (start+4)).val < 2 ^ 28 := by
  have len := array_length (B := B) store live mem
  rwa [(reads.header header).1] at len

/-- A constant without levels, read from its record and an empty level array. -/
theorem const_nil_of_live
    (store : Store key params pvs heights traces events (Arrays.withLevels d traces))
    (live : Active params events m r) {start : Nat} (mem : Apps.exprRecord m.selector start ∈ m.reads)
    (tag : cell r.cur (start+1) = 3) (nil : Arrays.readLevels traces (cell r.cur (start+3)) = []) :
    readE B d traces (cell r.cur start) = .const (name d (cell r.cur (start+2))) [] := by
  have read := (expr_const store live mem).2 tag
  simp only [readE, Shift.readTerm, read, nil, term, List.map_nil]
  rfl

theorem const_nil_iff
    (store : Store key params pvs heights traces events (Arrays.withLevels d traces))
    (live : Active params events m r) {start : Nat} (mem : Apps.exprRecord m.selector start ∈ m.reads)
    {N : ConLeche.Name} (h : readE B d traces (cell r.cur start) = .const N []) :
    cell r.cur (start+1) = 3 ∧ Arrays.readLevels traces (cell r.cur (start+3)) = [] ∧
      N = name d (cell r.cur (start+2)) := by
  simp only [readE, Shift.readTerm] at h
  generalize read : readExpr (Arrays.withLevels d traces) traces (cell r.cur start) = e at h
  cases e <;> simp only [term, reduceCtorEq] at h
  case const i us =>
    obtain ⟨tag, slot, levels⟩ := (expr_const store live mem).1 _ _ read
    simp only [ConLeche.Expr.const.injEq, List.map_eq_nil_iff] at h
    exact ⟨tag, levels ▸ h.2, by rw [← h.1, slot]; rfl⟩

/-- Every NpPairLit request denotes literal agreement of two parameters. -/
theorem npPairLit_of_request
    (store : Store key params pvs heights traces events (Arrays.withLevels d traces))
    (checks : HelperChecks key) (inventory : checkPairLit key = true) (aliases : checkAlias key = true)
    (reads : Outside events d traces block first B H)
    (views : Views events (Arrays.withLevels d traces) traces block first B.view)
    (ident : Identity events d traces B digest) {a b : F}
    (sent : Unit events 314 [block, first, a, b]) :
    ParamPairLit B.view H.absM H.pfvs (readE B d traces a) (readE B d traces b) := by
  obtain ⟨m, among, r, live, payload⟩ :=
    provider_of_request store.batch inventory (by decide : 314 ≠ 2) sent
  simp only [pairLitMembers, List.mem_cons, List.not_mem_nil, or_false] at among
  rcases among with rfl | rfl
  all_goals
    change [_, _, _, _] = _ at payload
    simp only [total, List.cons.injEq, and_true] at payload
    obtain ⟨rfl, rfl, rfl, rfl⟩ := payload
    have left := bounds_at (B := B) store live (start := 33) (by decide)
    have right := bounds_at (B := B) store live (start := 42) (by decide)
    have leftClosed : cell r.cur 38 = 0 := live.poly (e := c 38) (by decide)
    have rightClosed : cell r.cur 47 = 0 := live.poly (e := c 47) (by decide)
  · have header := live.request (bus := 223) (message := [c 51, c 90, c 120, c 93, c 153, c 127, c 76,
      c 100, c 147, c 134, c 83, c 113, c 140, c 106]) (by decide)
    have width := width_of_request store reads live (start := 120) (by decide) header
    have leftFree := Infer.le_at live (left := c 39) (right := c 124) (lo := 169) left.2.2 (by decide)
    have rightFree := Infer.le_at live (left := c 48) (right := c 124) (lo := 171) right.2.2 (by decide)
    have xa := image_of_requests store checks reads ident header
      (live.request (bus := 176) (message := [c 33, c 120, c 58]) (by decide))
      (live.request (bus := 180) (message := [c 58, c 113, c 147, c 153, c 160]) (by decide))
    have xb := image_of_requests store checks reads ident header
      (live.request (bus := 176) (message := [c 42, c 120, c 67]) (by decide))
      (live.request (bus := 180) (message := [c 67, c 113, c 147, c 153, c 160]) (by decide))
    refine ⟨?_, ?_, ?_, ?_, .inl (xa.symm.trans xb)⟩
    · rw [left.1, leftClosed]; rfl
    · rw [right.1, rightClosed]; rfl
    · rw [left.2.1, width.1]; exact leftFree
    · rw [right.2.1, width.1]; exact rightFree
  · have header := live.request (bus := 223) (message := [c 51, c 114, c 168, c 117, c 204, c 175,
      c 100, c 124, c 195, c 182, c 107, c 161, c 188, c 130]) (by decide)
    have width := width_of_request store reads live (start := 168) (by decide) header
    have leftFree := Infer.le_at live (left := c 39) (right := c 172) (lo := 229) left.2.2 (by decide)
    have rightFree := Infer.le_at live (left := c 48) (right := c 172) (lo := 231) right.2.2 (by decide)
    have xa := image_of_requests store checks reads ident header
      (live.request (bus := 176) (message := [c 33, c 168, c 82]) (by decide))
      (live.request (bus := 180) (message := [c 82, c 161, c 195, c 204, c 211]) (by decide))
    have xb := image_of_requests store checks reads ident header
      (live.request (bus := 176) (message := [c 42, c 168, c 91]) (by decide))
      (live.request (bus := 180) (message := [c 91, c 161, c 195, c 204, c 220]) (by decide))
    have pair := npAlias_of_request store aliases ident.slots views
      (live.request (bus := 316) (message := [c 51, c 114, c 137, c 58]) (by decide))
    have nilA := live.request (bus := 6) (message := [c 214, c 234, c 235, c 236, c 237, c 238]) (by decide)
    have nilB := live.request (bus := 6) (message := [c 223, c 239, c 240, c 241, c 242, c 243]) (by decide)
    have tagA : cell r.cur 234 = 0 := live.poly (e := c 234) (by decide)
    have tagB : cell r.cur 239 = 0 := live.poly (e := c 239) (by decide)
    simp only [List.map_cons, List.map_nil, total, tagA, tagB] at nilA nilB xa xb pair
    have constA := const_nil_of_live (B := B) store live (start := 211) (by decide)
      (live.column (col := 212) (rhs := k 3) (by decide)) (level_nil store nilA)
    have constB := const_nil_of_live (B := B) store live (start := 220) (by decide)
      (live.column (col := 221) (rhs := k 3) (by decide)) (level_nil store nilB)
    have swap := live.poly (e := .mul (c 201) (.add (k (-1)) (c 201))) (by decide)
    have shift := live.poly
      (e := .sub (.mul (c 201) (.add (c 58) (.mul (c 137) (k (-1))))) (c 233)) (by decide)
    have slotA : cell r.cur 213 = cell r.cur 137 + cell r.cur 233 :=
      live.column (rhs := .add (c 137) (c 233)) (by decide)
    have slotB : cell r.cur 222 = cell r.cur 58 + cell r.cur 233 * (-1) :=
      live.column (rhs := .add (c 58) (.mul (c 233) (k (-1)))) (by decide)
    simp only [total] at swap shift
    simp only [Nat.reduceAdd] at constA constB
    rw [constA] at xa
    rw [constB] at xb
    refine ⟨?_, ?_, ?_, ?_, .inr ⟨_, _, pair, ?_⟩⟩
    · rw [left.1, leftClosed]; rfl
    · rw [right.1, rightClosed]; rfl
    · rw [left.2.1, width.1]; exact leftFree
    · rw [right.2.1, width.1]; exact rightFree
    · change (image H _ = _ ∧ image H _ = _) ∨ (image H _ = _ ∧ image H _ = _)
      rw [← xa, ← xb]
      rcases (babyBear_mul_eq_zero _ _).mp swap with off | on'
      · have z : cell r.cur 233 = 0 := by rw [off] at shift; grind
        rw [slotA, slotB, z]
        exact .inl ⟨by congr 2; grind, by congr 2; grind⟩
      · have one : cell r.cur 201 = 1 := by grind
        have z : cell r.cur 233 = cell r.cur 58 + cell r.cur 137 * (-1) := by rw [one] at shift; grind
        rw [slotA, slotB, z]
        exact .inr ⟨by congr 2; grind, by congr 2; grind⟩

private theorem bit_on {p : Prop} [Decidable p] {b : F} (h : b = if p then 1 else 0) (t : p) : b = 1 :=
  h.trans (ite_eq_left t)

private theorem bit_off {p : Prop} [Decidable p] {b : F} (h : b = if p then 1 else 0) (t : ¬p) : b = 0 :=
  h.trans (ite_eq_right t)

/-- One failing bound excludes literal agreement. -/
private theorem scope_excludes {view : ConLeche.Env} {absM : ConLeche.Expr → ConLeche.Expr}
    {pfvs : List ConLeche.Expr} {a b : ConLeche.Expr}
    (h : a.bvarB ≠ 0 ∨ b.bvarB ≠ 0 ∨ pfvs.length < a.fvarB ∨ pfvs.length < b.fvarB) :
    ¬ ParamPairLit view absM pfvs a b := by
  rintro ⟨x, y, z, w, _⟩
  omega

/-- Every NpPairNo request denotes literal disagreement of two parameters. -/
theorem npPairNo_of_request
    (store : Store key params pvs heights traces events (Arrays.withLevels d traces))
    (checks : HelperChecks key) (inventory : checkPairNo key = true) (aliases : checkAliasNo key = true)
    (reads : Outside events d traces block first B H)
    (views : Views events (Arrays.withLevels d traces) traces block first B.view)
    (ident : Identity events d traces B digest) {a b : F}
    (sent : Unit events 315 [block, first, a, b]) :
    ¬ ParamPairLit B.view H.absM H.pfvs (readE B d traces a) (readE B d traces b) := by
  obtain ⟨m, among, r, live, payload⟩ :=
    provider_of_request store.batch inventory (by decide : 315 ≠ 2) sent
  simp only [pairNoMembers, List.mem_cons, List.not_mem_nil, or_false] at among
  rcases among with rfl | rfl | rfl
  all_goals
    change [_, _, _, _] = _ at payload
    simp only [total, List.cons.injEq, and_true] at payload
    obtain ⟨rfl, rfl, rfl, rfl⟩ := payload
  · have left := bounds_at (B := B) store live (start := 33) (by decide)
    have right := bounds_at (B := B) store live (start := 42) (by decide)
    have width := width_of_request store reads live (start := 102) (by decide) (live.request (bus := 223)
      (message := [c 51, c 72, c 102, c 75, c 135, c 109, c 58, c 82, c 129, c 116, c 65, c 95, c 122,
        c 88]) (by decide))
    have b0 := live.test (value := c 142) (bit := 145) (inverse := 146) (by decide)
    have b1 := live.test (value := .add (k (-1)) (c 142)) (bit := 147) (inverse := 148) (by decide)
    have b2 := live.test (value := .add (k (-2)) (c 142)) (bit := 149) (inverse := 150) (by decide)
    have b3 := live.test (value := .add (k (-3)) (c 142)) (bit := 151) (inverse := 152) (by decide)
    have sum := live.poly
      (e := .sub (.add (.add (.add (c 145) (c 147)) (c 149)) (c 151)) (k 1)) (by decide)
    have p0 := live.poly (e := .sub (.mul (.add (c 149) (c 151)) (c 106)) (c 153)) (by decide)
    have p1 := live.poly (e := .sub (.mul (c 145) (c 38)) (c 154)) (by decide)
    have p2 := live.poly (e := .sub (.mul (c 147) (c 47)) (c 155)) (by decide)
    have p3 := live.poly (e := .sub (.mul (c 149) (c 39)) (c 156)) (by decide)
    have p4 := live.poly (e := .sub (.mul (c 151) (c 48)) (c 157)) (by decide)
    have gap : (-1 + cell r.cur 153 * -1 + cell r.cur 154 + cell r.cur 155 + cell r.cur 156 +
        cell r.cur 157 : F).val < 2 ^ 28 :=
      live.bound (s := ⟨c 11, .add (.add (.add (.add (.add (k (-1)) (.mul (c 153) (k (-1)))) (c 154))
        (c 155)) (c 156)) (c 157), 158, 159⟩) (by decide) live.live
    simp only [total] at b0 b1 b2 b3 sum p0 p1 p2 p3 p4
    have positive {x : F} (h : (-1 + x : F).val < 2 ^ 28) : x ≠ 0 := by
      rintro rfl
      exact absurd h (by decide)
    have strict {x y : F} (small : y.val < 2 ^ 28) (h : (-1 + y * -1 + x : F).val < 2 ^ 28) :
        y.val < x.val := by
      have eq : 1 + y + (-1 + y * -1 + x) = x := by grind
      have val := congrArg Fin.val eq
      rw [Fin.val_add, valAddOne small, Nat.mod_eq_of_lt (by omega)] at val
      omega
    apply scope_excludes
    rw [left.1, right.1, left.2.1, right.2.1, width.1]
    by_cases w0 : cell r.cur 142 = 0
    · have o0 : cell r.cur 145 = 1 := bit_on b0 w0
      have o1 : cell r.cur 147 = 0 := bit_off b1 (by rw [w0]; decide)
      have o2 : cell r.cur 149 = 0 := bit_off b2 (by rw [w0]; decide)
      have o3 : cell r.cur 151 = 0 := bit_off b3 (by rw [w0]; decide)
      rw [o0] at p1; rw [o1] at p2; rw [o2] at p3; rw [o3] at p4; rw [o2, o3] at p0
      refine .inl fun z => positive (x := cell r.cur 38) ?_ (Fin.ext z)
      convert gap using 2
      grind
    by_cases w1 : cell r.cur 142 = 1
    · have o0 : cell r.cur 145 = 0 := bit_off b0 w0
      have o1 : cell r.cur 147 = 1 := bit_on b1 (by rw [w1]; decide)
      have o2 : cell r.cur 149 = 0 := bit_off b2 (by rw [w1]; decide)
      have o3 : cell r.cur 151 = 0 := bit_off b3 (by rw [w1]; decide)
      rw [o0] at p1; rw [o1] at p2; rw [o2] at p3; rw [o3] at p4; rw [o2, o3] at p0
      refine .inr (.inl fun z => positive (x := cell r.cur 47) ?_ (Fin.ext z))
      convert gap using 2
      grind
    have o0 : cell r.cur 145 = 0 := bit_off b0 w0
    have o1 : cell r.cur 147 = 0 := bit_off b1 (fun h => w1 (by grind))
    by_cases w2 : cell r.cur 142 = 2
    · have o2 : cell r.cur 149 = 1 := bit_on b2 (by rw [w2]; decide)
      have o3 : cell r.cur 151 = 0 := bit_off b3 (by rw [w2]; decide)
      rw [o0] at p1; rw [o1] at p2; rw [o2] at p3; rw [o3] at p4; rw [o2, o3] at p0
      refine .inr (.inr (.inl (strict width.2 ?_)))
      convert gap using 2
      grind
    · have o2 : cell r.cur 149 = 0 := bit_off b2 (fun h => w2 (by grind))
      have o3 : cell r.cur 151 = 1 := by rw [o0, o1, o2] at sum; grind
      rw [o0] at p1; rw [o1] at p2; rw [o2] at p3; rw [o3] at p4; rw [o2, o3] at p0
      refine .inr (.inr (.inr (strict width.2 ?_)))
      convert gap using 2
      grind
  · have header := live.request (bus := 223) (message := [c 51, c 90, c 120, c 93, c 153, c 127, c 76,
      c 100, c 147, c 134, c 83, c 113, c 140, c 106]) (by decide)
    have xa := image_of_requests store checks reads ident header
      (live.request (bus := 176) (message := [c 33, c 120, c 58]) (by decide))
      (live.request (bus := 180) (message := [c 58, c 113, c 147, c 153, c 160]) (by decide))
    have xb := image_of_requests store checks reads ident header
      (live.request (bus := 176) (message := [c 42, c 120, c 67]) (by decide))
      (live.request (bus := 180) (message := [c 67, c 113, c 147, c 153, c 169]) (by decide))
    have differs := Apart.neq_of_request store checks.apart ident
      (live.request (bus := 193) (message := [c 160, c 169]) (by decide))
    simp only [total] at xa xb differs
    have constant {start bit gate inv empty one : Nat}
        (mem : Apps.exprRecord noForm.selector start ∈ noForm.reads) {N : ConLeche.Name}
        (read : readE B d traces (cell r.cur start) = .const N [])
        (test : ∀ e ∈ Judgment.Normal.tagTests noForm.selector (.add (k (-3)) (c (start+1))) bit (bit+1),
          e ∈ noForm.zeros)
        (copy : eq noForm.selector bit (c gate) ∈ noForm.zeros)
        (array : (⟨6, [c (start+3), c (gate+1), c (gate+2), c (gate+3), c (gate+4), c (gate+5)],
          .mul (c noForm.selector) (c gate), 1⟩ : Interaction) ∈ noForm.reads)
        (product : on noForm.selector (.sub (.mul (c (gate+4)) (c (inv+1))) (c one)) ∈ noForm.zeros)
        (sums : (Swirl.Expr.mul (.mul (c noForm.selector) (c gate))
          (.sub (c one) (.add (k 1) (.mul (c inv) (k (-1)))))) ∈ noForm.zeros)
        (out : on noForm.selector (.sub (.mul (c bit) (c inv)) (c empty)) ∈ noForm.zeros) :
        cell r.cur empty = 1 := by
      obtain ⟨tag, nil, _⟩ := const_nil_iff store live mem read
      have one' := (live.tag (tag := 3) test).1 tag
      have gated : cell r.cur gate = 1 := (live.column copy).symm.trans one'
      have len := (level_nil_iff store (request_of_gate live (gate := c gate) gated array)).mp nil
      have p := live.poly product
      have s := live.zero sums
      have o := live.poly out
      simp only [total] at len p s o
      rw [live.live, gated] at s
      rw [len] at p
      rw [one'] at o
      grind
    rintro ⟨_, _, _, _, same | ⟨N, C, _, ⟨atA, atB⟩ | ⟨atA, atB⟩⟩⟩
    · change image H _ = image H _ at same
      rw [xa, xb, same, beq_self_eq_true] at differs
      exact absurd differs (by decide)
    all_goals
      change image H _ = _ at atA
      change image H _ = _ at atB
      have bitA := constant (start := 160) (bit := 182) (gate := 184) (inv := 190) (empty := 192)
        (one := 394) (by decide) (xa.trans atA) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide)
      have bitB := constant (start := 169) (bit := 193) (gate := 195) (inv := 201) (empty := 203)
        (one := 396) (by decide) (xb.trans atB) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide)
      have both := live.poly (e := .sub (.mul (c 192) (c 203)) (c 204)) (by decide)
      have clear : cell r.cur 204 = 0 := live.poly (e := c 204) (by decide)
      simp only [total, bitA, bitB, clear] at both
      exact absurd both (by decide)
  · have header := live.request (bus := 223) (message := [c 51, c 90, c 120, c 93, c 201, c 127, c 76,
      c 100, c 195, c 134, c 83, c 113, c 140, c 106]) (by decide)
    have xa := image_of_requests store checks reads ident header
      (live.request (bus := 176) (message := [c 33, c 120, c 58]) (by decide))
      (live.request (bus := 180) (message := [c 58, c 113, c 195, c 201, c 208]) (by decide))
    have xb := image_of_requests store checks reads ident header
      (live.request (bus := 176) (message := [c 42, c 120, c 67]) (by decide))
      (live.request (bus := 180) (message := [c 67, c 113, c 195, c 201, c 217]) (by decide))
    have differs := Apart.neq_of_request store checks.apart ident
      (live.request (bus := 193) (message := [c 208, c 217]) (by decide))
    have forward := npAliasNo_of_request store checks aliases ident.slots views
      (live.request (bus := 317) (message := [c 51, c 90, c 147, c 171]) (by decide))
    have backward := npAliasNo_of_request store checks aliases ident.slots views
      (live.request (bus := 317) (message := [c 51, c 90, c 171, c 147]) (by decide))
    have slotA : cell r.cur 210 = cell r.cur 147 := live.column (rhs := c 147) (by decide)
    have slotB : cell r.cur 219 = cell r.cur 171 := live.column (rhs := c 171) (by decide)
    simp only [total] at xa xb differs forward backward
    rintro ⟨_, _, _, _, same | ⟨N, C, pair, ⟨atA, atB⟩ | ⟨atA, atB⟩⟩⟩
    · change image H _ = image H _ at same
      rw [xa, xb, same, beq_self_eq_true] at differs
      exact absurd differs (by decide)
    all_goals
      change image H _ = _ at atA
      change image H _ = _ at atB
      have nameA := (const_nil_iff store live (start := 208) (by decide) (xa.trans atA)).2.2
      have nameB := (const_nil_iff store live (start := 217) (by decide) (xb.trans atB)).2.2
      simp only [Nat.reduceAdd, slotA, slotB] at nameA nameB
      subst nameA nameB
    · exact forward pair
    · exact backward pair

/-! ## Parameter arrays -/

theorem pairs_nil {view : ConLeche.Env} {absM : ConLeche.Expr → ConLeche.Expr}
    {pfvs : List ConLeche.Expr} : PairsLit view absM pfvs [] [] :=
  ⟨rfl, fun i a b h => by simp at h⟩

theorem pairs_cons {view : ConLeche.Env} {absM : ConLeche.Expr → ConLeche.Expr}
    {pfvs as bs : List ConLeche.Expr} {a b : ConLeche.Expr} (head : ParamPairLit view absM pfvs a b)
    (tail : PairsLit view absM pfvs as bs) : PairsLit view absM pfvs (a :: as) (b :: bs) := by
  refine ⟨congrArg (· + 1) tail.1, ?_⟩
  intro i x y hx hy
  cases i with
  | zero =>
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hx hy
    subst hx hy
    exact head
  | succ i => exact tail.2 i x y (by simpa using hx) (by simpa using hy)

/-- Every NpPairs request denotes literal agreement of two parameter suffixes. -/
theorem npPairs_of_request
    (store : Store key params pvs heights traces events (Arrays.withLevels d traces))
    (checks : HelperChecks key) (inventory : checkPairs key = true)
    (pairLit : ∀ {a b : F}, Unit events 314 [block, first, a, b] →
      ParamPairLit B.view H.absM H.pfvs (readE B d traces a) (readE B d traces b))
    {as bs j : F} (sent : Unit events 312 [block, first, as, bs, j]) :
    PairsLit B.view H.absM H.pfvs ((readA B d traces as).drop j.val) ((readA B d traces bs).drop j.val) := by
  induction rank : (readA B d traces as).length - j.val using Nat.strong_induction_on
    generalizing j with
  | ind _ ih =>
    obtain ⟨m, among, r, live, payload⟩ :=
      provider_of_request store.batch inventory (by decide : 312 ≠ 2) sent
    simp only [pairsMembers, List.mem_cons, List.not_mem_nil, or_false] at among
    rcases among with rfl | rfl
    all_goals
      change [_, _, _, _, _] = _ at payload
      simp only [total, List.cons.injEq, and_true] at payload
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := payload
    · have lenA := array_length (B := B) store live (start := 33) (by decide)
      have lenB := array_length (B := B) store live (start := 47) (by decide)
      have endA := Infer.le_at live (left := c 37) (right := c 57) (lo := 60) lenA.2 (by decide)
      have endB := Infer.le_at live (left := c 51) (right := c 57) (lo := 62) lenB.2 (by decide)
      have stopA := List.drop_eq_nil_of_le (lenA.1.trans_le endA)
      have stopB := List.drop_eq_nil_of_le (lenB.1.trans_le endB)
      simp only [total] at stopA stopB
      rw [stopA, stopB]
      exact pairs_nil
    · have left := Infer.drop_cons store checks.apart.infer.get B.names
        (live.request (bus := 8) (message := [c 42, c 75, c 33]) (by decide))
      have right := Infer.drop_cons store checks.apart.infer.get B.names
        (live.request (bus := 8) (message := [c 65, c 75, c 49]) (by decide))
      have small := live.natBound (col := 75) (by decide)
      have inside := (List.getElem?_eq_some_iff.mp (get_of_request (B := B) store checks
        (live.request (bus := 8) (message := [c 42, c 75, c 33]) (by decide)))).1
      have head := pairLit (live.request (bus := 314) (message := [c 58, c 72, c 33, c 49]) (by decide))
      have next : (1 + cell r.cur 75 : F).val = (cell r.cur 75).val + 1 := valAddOne small
      have rest := ih _ (by simp only [total] at inside ⊢; rw [← rank, next]; omega)
        (live.request (bus := 312)
          (message := [c 58, c 72, c 42, c 65, .add (k 1) (c 75)]) (by decide)) rfl
      simp only [total] at left right rest
      rw [next] at rest
      unfold readA at rest ⊢
      rw [left, right]
      exact pairs_cons head rest

/-- `Spec::maximum` of a length and an index, minus the index. -/
private theorem excess {len j bit out : F} (small : len.val < 2 ^ 28) (index : j.val < 2 ^ 28)
    (boolean : bit * (-1 + bit) = 0) (product : bit * (len + j * -1) - out = 0)
    (range : (len * -1 + j + out * 2 : F).val < 2 ^ 28) : out.val = len.val - j.val := by
  rcases (babyBear_mul_eq_zero _ _).mp boolean with off | on'
  · have zero : out = 0 := by rw [off] at product; grind
    have le := le28 (left := len) (right := j) small range (by rw [zero]; grind)
    rw [zero, Fin.val_zero]
    omega
  · have one : bit = 1 := by grind
    have eq : out = len - j := by rw [one] at product; grind
    have le := le28 (left := j) (right := len) index range (by rw [eq]; grind)
    rw [eq, Fin.sub_val_of_le (Fin.le_def.mpr le)]

/-- Every NpPairsNo request denotes disagreement of two parameter suffixes. -/
theorem npPairsNo_of_request
    (store : Store key params pvs heights traces events (Arrays.withLevels d traces))
    (checks : HelperChecks key) (inventory : checkPairsNo key = true)
    (pairNo : ∀ {a b : F}, Unit events 315 [block, first, a, b] →
      ¬ ParamPairLit B.view H.absM H.pfvs (readE B d traces a) (readE B d traces b))
    {as bs j : F} (sent : Unit events 313 [block, first, as, bs, j]) :
    ¬ PairsLit B.view H.absM H.pfvs ((readA B d traces as).drop j.val)
      ((readA B d traces bs).drop j.val) := by
  obtain ⟨m, among, r, live, payload⟩ :=
    provider_of_request store.batch inventory (by decide : 313 ≠ 2) sent
  simp only [pairsNoMembers, List.mem_cons, List.not_mem_nil, or_false] at among
  rcases among with rfl | rfl
  all_goals
    change [_, _, _, _, _] = _ at payload
    simp only [total, List.cons.injEq, and_true] at payload
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := payload
    rintro ⟨lengths, pairs⟩
  · have lenA := array_length (B := B) store live (start := 33) (by decide)
    have lenB := array_length (B := B) store live (start := 47) (by decide)
    have index := live.natBound (col := 57) (by decide)
    have overA := excess (len := cell r.cur 37) (j := cell r.cur 57) (bit := cell r.cur 60)
      (out := cell r.cur 61) lenA.2 index
      (live.poly (e := .mul (c 60) (.add (k (-1)) (c 60))) (by decide))
      (live.poly (e := .sub (.mul (c 60) (.add (c 37) (.mul (c 57) (k (-1))))) (c 61)) (by decide))
      (live.bound (s := ⟨c 7, .add (.add (.mul (c 37) (k (-1))) (c 57)) (.mul (c 61) (k 2)), 62, 63⟩)
        (by decide) live.live)
    have overB := excess (len := cell r.cur 51) (j := cell r.cur 57) (bit := cell r.cur 64)
      (out := cell r.cur 65) lenB.2 index
      (live.poly (e := .mul (c 64) (.add (k (-1)) (c 64))) (by decide))
      (live.poly (e := .sub (.mul (c 64) (.add (c 51) (.mul (c 57) (k (-1))))) (c 65)) (by decide))
      (live.bound (s := ⟨c 7, .add (.add (.mul (c 51) (k (-1))) (c 57)) (.mul (c 65) (k 2)), 66, 67⟩)
        (by decide) live.live)
    have ne := Replace.reject_of_live live (bit := 68)
      (value := .add (c 61) (.mul (c 65) (k (-1)))) (by decide)
    rw [List.length_drop, List.length_drop, lenA.1, lenB.1] at lengths
    exact Apart.differ ne (Fin.ext (overA.trans (lengths.trans overB.symm)))
  · have low := le28 (left := cell r.cur 78) (right := cell r.cur 75) (live.natBound (col := 78) (by decide))
      (live.bound (s := ⟨c 8, .add (c 75) (.mul (c 78) (k (-1))), 81, 82⟩) (by decide) live.live)
      (by simp only [total]; grind)
    have left := get_of_request (B := B) store checks
      (live.request (bus := 8) (message := [c 42, c 75, c 33]) (by decide))
    have right := get_of_request (B := B) store checks
      (live.request (bus := 8) (message := [c 65, c 75, c 49]) (by decide))
    simp only [total] at left right
    refine pairNo (live.request (bus := 315) (message := [c 58, c 72, c 33, c 49]) (by decide))
      (pairs ((cell r.cur 75).val - (cell r.cur 78).val) _ _ ?_ ?_)
    · rw [List.getElem?_drop, Nat.add_sub_cancel' low]; exact left
    · rw [List.getElem?_drop, Nat.add_sub_cancel' low]; exact right

/-! ## Class keys -/

/-- Every NpKeyMatch request denotes a literal match with the requested class. -/
theorem npKeyMatch_of_request
    (store : Store key params pvs heights traces events (Arrays.withLevels d traces))
    (checks : HelperChecks key) (inventory : checkKeyMatch key = true)
    (reads : Outside events d traces block first B H)
    (pairs : ∀ {as bs j : F}, Unit events 312 [block, first, as, bs, j] →
      PairsLit B.view H.absM H.pfvs ((readA B d traces as).drop j.val) ((readA B d traces bs).drop j.val))
    {i us ds : F} (sent : Unit events 310 [block, first, i, us, ds]) :
    ∃ M, H.classes[i.val]? = some M ∧
      KeyMatch B.view H.shape H.formerTys M (readL B traces us) (readA B d traces ds) := by
  obtain ⟨m, among, r, live, payload⟩ :=
    provider_of_request store.batch inventory (by decide : 310 ≠ 2) sent
  simp only [keyMatchMembers, List.mem_cons, List.not_mem_nil, or_false] at among
  subst among
  change [_, _, _, _, _] = _ at payload
  simp only [total, List.cons.injEq, and_true] at payload
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := payload
  obtain ⟨M, found, _, levels, majorDs, _, _, openers⟩ := reads.cls (live.request (bus := 232)
    (message := [c 33, c 50, c 40, c 62, c 93, c 86, c 108, c 105, c 99, c 102, c 53]) (by decide))
  have result := Substitution.code_eq_two (Apart.equivList_of_request (B := B) store checks.apart
    (live.request (bus := 215) (message := [c 93, c 111, k 0, k 2]) (by decide)))
  have rest := pairs (live.request (bus := 312) (message := [c 33, c 50, c 86, c 43, k 0]) (by decide))
  simp only [total, Fin.val_zero, List.drop_zero] at found levels majorDs result rest
  change ConLeche.Level.isEquivList (readL B traces _) (readL B traces _) = _ at result
  rw [levels] at result
  rw [majorDs] at rest
  refine ⟨M, found, result, ?_⟩
  rw [openers]
  exact rest

/-- Every NpKeyMatchNo request excludes a literal match with the class. -/
theorem npKeyMatchNo_of_request
    (store : Store key params pvs heights traces events (Arrays.withLevels d traces))
    (checks : HelperChecks key) (inventory : checkKeyMatchNo key = true)
    (reads : Outside events d traces block first B H)
    (pairsNo : ∀ {as bs j : F}, Unit events 313 [block, first, as, bs, j] →
      ¬ PairsLit B.view H.absM H.pfvs ((readA B d traces as).drop j.val)
        ((readA B d traces bs).drop j.val))
    {i us ds : F} (sent : Unit events 311 [block, first, i, us, ds]) :
    ∃ M, H.classes[i.val]? = some M ∧
      ¬ KeyMatch B.view H.shape H.formerTys M (readL B traces us) (readA B d traces ds) := by
  obtain ⟨m, among, r, live, payload⟩ :=
    provider_of_request store.batch inventory (by decide : 311 ≠ 2) sent
  simp only [keyMatchNoMembers, List.mem_cons, List.not_mem_nil, or_false] at among
  rcases among with rfl | rfl
  all_goals
    change [_, _, _, _, _] = _ at payload
    simp only [total, List.cons.injEq, and_true] at payload
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := payload
    obtain ⟨M, found, _, levels, majorDs, _, _, openers⟩ := reads.cls (live.request (bus := 232)
      (message := [c 33, c 50, c 40, c 62, c 93, c 86, c 108, c 105, c 99, c 102, c 53]) (by decide))
    simp only [total] at found levels majorDs
    refine ⟨M, found, fun same => ?_⟩
  · have result := Apart.equivList_of_request (B := B) store checks.apart
      (live.request (bus := 215) (message := [c 93, c 114, k 0, c 111]) (by decide))
    have bit := live.poly (e := .mul (c 111) (.add (k (-1)) (c 111))) (by decide)
    simp only [total] at result bit
    change Substitution.levelResultCode
      (ConLeche.Level.isEquivList (readL B traces _) (readL B traces _)) = _ at result
    rw [levels, same.1] at result
    rw [← result] at bit
    exact absurd bit (by decide)
  · have rest := pairsNo (live.request (bus := 313) (message := [c 33, c 50, c 86, c 43, k 0]) (by decide))
    simp only [total, Fin.val_zero, List.drop_zero] at rest
    rw [majorDs] at rest
    have pairs := same.2
    rw [openers] at pairs
    exact rest pairs

end VLean.K.Nested.Select
