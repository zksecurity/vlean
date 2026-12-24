import Proof.K.Nested.Iota.Reads
import Proof.K.Nested.View.Rows

/-! The lookups of one certificate key and the row readings used by several
`iota` rules. -/

set_option autoImplicit false
namespace VLean.K.Nested.Iota
open Swirl Expressions
open CoreSoundness (Names term level)
open Compare (Setting UnitRequest)
open Core.Families.Nested.PublicCheck (indexNames formals encode)
open Judgment.Normal (Active)
open LevelNorm (Member on eq need natural)
open Shift (readTerm readTerms)

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit

/-- The entries of one certificate key which the `iota` rules read. The block
is con-leche's shape `sh`, whose recursors all have the prefix length `pre`.
`large` is the number of universe parameters before those of the block. None
of these clauses mentions an equation of a recursor rule. -/
structure BlockReads (events : List Event) (d : Decoders) (traces : List (Option Trace))
    (names : Names) (b first : F) (sh : ConLeche.BlockShape) (pre large : Nat)
    (find : ConLeche.Name → Option ConLeche.ConstantInfo) (annotations : Nat → Option Nat) : Prop where
  header : ∀ {q nu np l nm nr na ns nc nmin nrt nt rp sort isProp rec : F},
    UnitRequest events 222
      [b, first, q, nu, np, l, nm, nr, na, ns, nc, nmin, nrt, nt, rp, sort, isProp, rec] →
    l.val = large ∧ nm.val = sh.k ∧ rp.val = pre
  recursor : ∀ {r slot ni tgt nr type cls gty : F},
    UnitRequest events 228 [b, first, r, slot, ni, tgt, nr, type, cls, gty] →
    ∃ rc, sh.recs[r.val]? = some rc ∧ rc.rP = pre ∧ rc.mI = pre + ni.val ∧ rc.tgt = tgt.val ∧
      rc.rules.length = nr.val ∧ rc.cvR.type = readTerm names d traces type
  rule : ∀ {r j ctor nf rhs gen : F}, UnitRequest events 229 [b, first, r, j, ctor, nf, rhs, gen] →
    ∃ rc rl, sh.recs[r.val]? = some rc ∧ rc.rules[j.val]? = some rl ∧
      rl.ctor = indexNames.constant (d.slot ctor) ∧ rl.nfields = nf.val
  constructor : ∀ {slot arity type np nf : F}, UnitRequest events 245 [b, first, slot, arity, type, np, nf] →
    ∃ cv parent, find (indexNames.constant (d.slot slot)) = some (.ctorInfo cv np.val nf.val parent) ∧
      cv.levelParams = formals arity.val ∧
      cv.type = encode cv.levelParams (readExpr d traces type) ∧
      Core.exprLpb (readExpr d traces type) ≤ arity.val
  annotation : ∀ {slot arity : F}, UnitRequest events 247 [b, first, slot, arity] →
    annotations (d.slot slot) = some arity.val

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders} {names : Names} {m : Member} {r : Frame}

local notation "v" => cell r.cur

/-! ### Arithmetic -/

theorem val_add {x y : F} (hx : x.val < 2 ^ 28) (hy : y.val < 2 ^ 28) :
    (x + y).val = x.val + y.val := by
  rw [Fin.val_add]
  omega

theorem sub_val {x y z : F} (hx : x.val < 2 ^ 28) (hy : y.val < 2 ^ 28) (sum : x + y = z) :
    x.val = z.val - y.val := by
  have eq := congrArg Fin.val sum
  rw [val_add hx hy] at eq
  omega

/-- A range-checked difference `y - x`. -/
theorem le_at (live : Active params events m r) {x y : F} {e : Swirl.Expr} {lo hi : Nat}
    (small : x.val < 2 ^ 28) (split : ⟨c m.selector, e, lo, hi⟩ ∈ m.splits)
    (value : total params r e = y - x) : x.val ≤ y.val :=
  le28 small (live.bound split live.live) value

/-- A range-checked difference `y - x - 1`. -/
theorem lt_at (live : Active params events m r) {x y : F} {e : Swirl.Expr} {lo hi : Nat}
    (small : x.val < 2 ^ 28) (split : ⟨c m.selector, e, lo, hi⟩ ∈ m.splits)
    (value : total params r e = y - x - 1) : x.val < y.val := by
  have bound : (total params r e).val < 2 ^ 28 := live.bound split live.live
  have sum : x + 1 + total params r e = y := by grind
  have eq := congrArg Fin.val sum
  rw [Fin.val_add, Fin.val_add] at eq
  change ((x.val + 1) % 2013265921 + _) % 2013265921 = _ at eq
  omega

/-- `Spec::truncated_sub`: the column `out` is `len - n`, and zero when `n`
exceeds `len`. -/
theorem truncated_at (live : Active params events m r) {len n out short long both lo hi : Nat}
    (bit : on m.selector (.mul (c short) (.add (k (-1)) (c short))) ∈ m.zeros)
    (longEq : on m.selector (.sub (.add (k 1) (.mul (c short) (k (-1)))) (c long)) ∈ m.zeros)
    (shortEq : eq m.selector short (c both) ∈ m.zeros)
    (exact_ : .mul (.mul (c m.selector) (c long)) (.sub (.add (c out) (c n)) (c len)) ∈ m.zeros)
    (zero : .mul (.mul (c m.selector) (c both)) (c out) ∈ m.zeros)
    (diff : ⟨.mul (c m.selector) (c both),
      .add (.add (k (-1)) (.mul (c len) (k (-1)))) (c n), lo, hi⟩ ∈ m.splits)
    (outBound : (v out).val < 2 ^ 28) (nBound : (v n).val < 2 ^ 28) (lenBound : (v len).val < 2 ^ 28) :
    (v out).val = (v len).val - (v n).val := by
  have bit := live.poly bit
  have longEq := live.poly longEq
  have shortEq := live.column shortEq
  have exact_ := live.zero exact_
  have zero := live.zero zero
  simp only [total, live.live, Fin.one_mul] at bit longEq shortEq exact_ zero
  rcases (babyBear_mul_eq_zero _ _).mp bit with off | on_
  · have one : v long = 1 := by grind
    rw [one, Fin.one_mul] at exact_
    have sum : v out + v n = v len := by grind
    have eq := congrArg Fin.val sum
    rw [val_add outBound nBound] at eq
    omega
  · have one : v both = 1 := by grind
    rw [one, Fin.one_mul] at zero
    have bound : (total params r (.add (.add (k (-1)) (.mul (c len) (k (-1)))) (c n))).val < 2 ^ 28 :=
      live.bound diff (by simp only [total, live.live, one]; rfl)
    have sum : v len + 1 + total params r (.add (.add (k (-1)) (.mul (c len) (k (-1)))) (c n)) = v n := by
      simp only [total]
      grind
    have eq := congrArg Fin.val sum
    rw [Fin.val_add, Fin.val_add] at eq
    change ((_ + 1) % 2013265921 + _) % 2013265921 = _ at eq
    rw [zero]
    change 0 = _
    omega

/-! ### Expression records -/

/-- The length of a requested expression array. -/
theorem terms_length (set : Setting key params pvs heights traces events d) (names : Names)
    (live : Active params events m r) {start : Nat} (mem : Apps.arrayRecord m.selector start ∈ m.reads) :
    (readTerms names d traces (v start)).length = (v (start+4)).val ∧ (v (start+4)).val < 2 ^ 28 := by
  have h := Occur.array_length set.store live mem
  exact ⟨by simpa only [readTerms, List.length_map] using h.1, h.2⟩

theorem levels_length (set : Setting key params pvs heights traces events d)
    (live : Active params events m r) {start : Nat}
    (mem : Judgment.Normal.record m.selector 6 start 6 ∈ m.reads) :
    (Arrays.readLevels traces (v start)).length = (v (start+4)).val ∧ (v (start+4)).val < 2 ^ 28 := by
  have view : Arrays.View .level traces (v start) (v (start+1)) (v (start+2)) (v (start+3))
      (v (start+4)) :=
    Arrays.view set.store.batch set.store.arrays (tail := [v (start+5)]) (live.record mem)
  exact ⟨by simpa only [Arrays.readLevels, List.length_map] using view.length, view.bound⟩

theorem terms_nil (set : Setting key params pvs heights traces events d) (names : Names)
    (live : Active params events m r) {start : Nat} (mem : Apps.arrayRecord m.selector start ∈ m.reads)
    (tag : on m.selector (c (start+1)) ∈ m.zeros) : readTerms names d traces (v start) = [] := by
  simp only [readTerms, View.array_nil set.store live mem tag, List.map_nil]

theorem bvar_at (set : Setting key params pvs heights traces events d) (names : Names)
    (live : Active params events m r) {start x : Nat}
    (record : Apps.exprRecord m.selector start ∈ m.reads)
    (tag : on m.selector (c (start+1)) ∈ m.zeros) (index : eq m.selector (start+2) (c x) ∈ m.zeros) :
    readTerm names d traces (v start) = .bvar (v x).val := by
  obtain ⟨row, decoded, ht, hx, _⟩ := Apps.expr_at set.store live record
  have zero := live.poly tag
  have index := live.column index
  simp only [total] at zero index
  simp [readTerm, decoded, construct, ht, hx, zero, index, term]

/-- A `∀` whose domain is the column `x`. -/
theorem forall_at (set : Setting key params pvs heights traces events d) (names : Names)
    (live : Active params events m r) {start x : Nat}
    (record : Apps.exprRecord m.selector start ∈ m.reads)
    (tag : eq m.selector (start+1) (k 6) ∈ m.zeros) (domain : eq m.selector (start+2) (c x) ∈ m.zeros) :
    ∃ body, readTerm names d traces (v start) = .forallE (readTerm names d traces (v x)) body := by
  obtain ⟨row, decoded, ht, hx, _⟩ := Apps.expr_at set.store live record
  have tag := live.column tag
  have domain := live.column domain
  simp only [total] at tag domain
  exact ⟨term names id (readExpr d traces (cell row 11)), by
    simp [readTerm, decoded, construct, ht, hx, tag, domain, term]⟩

/-- A constant whose levels are the column `us`. -/
theorem const_at (set : Setting key params pvs heights traces events d) (names : Names)
    (live : Active params events m r) {start us : Nat}
    (record : Apps.exprRecord m.selector start ∈ m.reads)
    (tag : eq m.selector (start+1) (k 3) ∈ m.zeros) (levels : eq m.selector (start+3) (c us) ∈ m.zeros) :
    readTerm names d traces (v start) =
      .const (names.constant (d.slot (v (start+2)))) (readLvls names traces (v us)) := by
  obtain ⟨row, decoded, ht, hx, hy, _⟩ := Apps.expr_at set.store live record
  have tag := live.column tag
  have levels := live.column levels
  simp only [total] at tag levels
  simp [readTerm, decoded, construct, ht, hx, hy, tag, levels, term, set.readLevels, readLvls]

theorem not_const (set : Setting key params pvs heights traces events d) (names : Names)
    (live : Active params events m r) {start : Nat}
    (record : Apps.exprRecord m.selector start ∈ m.reads) (kind : v (start+1) ≠ 3)
    (n : ConLeche.Name) (us : List ConLeche.Level) : readTerm names d traces (v start) ≠ .const n us := by
  obtain ⟨row, decoded, ht, _⟩ := Apps.expr_at set.store live record
  rw [readTerm, decoded, construct]
  split <;> simp [term, Core.Primitive.Literal.expr]
  next tag => exact absurd (ht.symm.trans (Fin.ext tag)) kind

theorem not_bvar (set : Setting key params pvs heights traces events d) (names : Names)
    (live : Active params events m r) {start : Nat}
    (record : Apps.exprRecord m.selector start ∈ m.reads) (kind : v (start+1) ≠ 0) (i : Nat) :
    readTerm names d traces (v start) ≠ .bvar i := by
  obtain ⟨row, decoded, ht, _⟩ := Apps.expr_at set.store live record
  have sentinel : readExpr d traces (v start) ≠ .bvar 0 := fun same =>
    kind ((Apps.sentinel_iff set.store (live.expr record).fields).mp same).1
  rw [construct] at decoded
  split at decoded
  case h_1 tag => exact absurd (ht.symm.trans (Fin.ext tag)) kind
  case h_12 => exact absurd decoded sentinel
  all_goals simp [readTerm, decoded, term, Core.Primitive.Literal.expr]

/-! ### Telescopes -/

theorem piTele_eq : ∀ e : ConLeche.Expr, e.piTele = (e.piBinders.1.length, e.piBinders.2)
  | .forallE t b => by simp [ConLeche.Expr.piTele, ConLeche.Expr.piBinders, piTele_eq b]
  | .bvar _ | .fvar _ _ | .sort _ | .const _ _ | .app _ _ | .lam _ _ | .letE _ _ _ | .lit _
  | .proj _ _ _ => rfl

theorem piResult_eq : ∀ e : ConLeche.Expr, e.piResult = e.piBinders.2
  | .forallE t b => by simp [ConLeche.Expr.piResult, ConLeche.Expr.piBinders, piResult_eq b]
  | .bvar _ | .fvar _ _ | .sort _ | .const _ _ | .app _ _ | .lam _ _ | .letE _ _ _ | .lit _
  | .proj _ _ _ => rfl

/-- A telescope with fewer binders than asked for cannot be stripped. -/
theorem stripPis_short : ∀ (n : Nat) (e : ConLeche.Expr), e.piBinders.1.length < n → e.stripPis n = none
  | n + 1, .forallE t b, short => by
    simp only [ConLeche.Expr.piBinders, List.length_cons] at short
    simp [ConLeche.Expr.stripPis, stripPis_short n b (by omega)]
  | 0, _, short => absurd short (by omega)
  | n + 1, .bvar _, _ | n + 1, .fvar _ _, _ | n + 1, .sort _, _ | n + 1, .const _ _, _
  | n + 1, .app _ _, _ | n + 1, .lam _ _, _ | n + 1, .letE _ _ _, _ | n + 1, .lit _, _
  | n + 1, .proj _ _ _, _ => rfl

theorem stripPis_length : ∀ (n : Nat) (e body : ConLeche.Expr) (ds : List ConLeche.Expr),
    e.stripPis n = some (ds, body) → ds.length = n
  | 0, e, body, ds, h => by
    simp only [ConLeche.Expr.stripPis, Option.some.injEq, Prod.mk.injEq] at h
    simp [← h.1]
  | n + 1, .forallE t b, body, ds, h => by
    simp only [ConLeche.Expr.stripPis, Option.map_eq_some_iff, Prod.mk.injEq] at h
    obtain ⟨⟨bs, e'⟩, tail, rfl, _⟩ := h
    simp [stripPis_length n b e' bs tail]
  | n + 1, .bvar _, _, _, h | n + 1, .fvar _ _, _, _, h | n + 1, .sort _, _, _, h
  | n + 1, .const _ _, _, _, h | n + 1, .app _ _, _, _, h | n + 1, .lam _ _, _, _, h
  | n + 1, .letE _ _ _, _, _, h | n + 1, .lit _, _, _, h | n + 1, .proj _ _ _, _, _, h => by
    simp [ConLeche.Expr.stripPis] at h

end VLean.K.Nested.Iota
