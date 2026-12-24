import Proof.K.Family.Tele.Rows

/-! A request on bus 76 opens a telescope in the sense of docs/rules.md §9.3.
The proof is an induction on the rank of the request: the earlier telescope
of the snoc rule has a smaller rank, and its bound comes from the row that
provides it. -/

set_option autoImplicit false
namespace VLean.K.Family.Tele
open Swirl Core Core.Families
open Expressions hiding childDifference
open Judgment.Normal (Active provider_of_request childDifference)
open Judgment.Stuck (array_nil array_snoc)
open LevelNorm (on eq need natural)
open CoreSoundness.Locality (Kept)

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit
local infixl:65 " +ₑ " => Swirl.Expr.add
local infixl:65 " -ₑ " => Swirl.Expr.sub
local infixl:70 " *ₑ " => Swirl.Expr.mul

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders} {Γ : Context} {r : Frame} {annotations : Nat → Option Nat}

theorem arrayFvb_append (xs : List Expr) (x : Expr) :
    arrayFvb (xs ++ [x]) = max (arrayFvb xs) x.fvb := by
  induction xs with
  | nil => simp [arrayFvb]
  | cons y ys ih =>
    simp only [arrayFvb, List.cons_append, List.foldr_cons] at ih ⊢
    rw [ih, Nat.max_assoc]

/-- What an opened telescope provides, apart from its variables' order. -/
structure Telescope (annotations : Nat → Option Nat) (Γ : Context) (raw : Bool)
    (block shared : List Expr) (start : Nat) (t : Expr) (xs ds : List Expr) (z : Expr) : Prop where
  binders : Binders annotations Γ raw shared.length t xs ds z
  count : ds.length = xs.length
  closed : z.lbr = 0
  bound : z.fvb ≤ max t.fvb (arrayFvb xs)
  /-- The first binders are the block's parameters. -/
  parameters : ∀ i x, i < shared.length → xs[i]? = some x → shared[i]? = some x
  /-- Their domains do not mention the block. -/
  independent : ∀ i A, i < shared.length → ds[i]? = some A → Occurs A block false
  /-- The domains from the one-based position `start` on are types. -/
  sorts : ∀ i A, start ≠ 0 → start ≤ i + 1 → ds[i]? = some A → ∃ u, HasSort Γ A u

theorem Telescope.opens {raw : Bool} {block shared xs ds : List Expr} {start : Nat} {t z : Expr}
    (h : Telescope annotations Γ raw block shared start t xs ds z)
    (all : shared.length ≤ xs.length) :
    Opens annotations Γ raw shared.length t xs ds z :=
  h.binders.opens h.closed all

theorem getElem?_snoc {α : Type} {xs : List α} {y x : α} {i : Nat} (h : (xs ++ [y])[i]? = some x) :
    xs[i]? = some x ∨ (i = xs.length ∧ y = x) := by
  rcases Nat.lt_trichotomy i xs.length with lt | same | gt
  · exact .inl (by rwa [List.getElem?_append_left lt] at h)
  · subst same
    simp only [List.getElem?_concat_length, Option.some.injEq] at h
    exact .inr ⟨rfl, h⟩
  · rw [List.getElem?_eq_none (by simp; omega)] at h
    cases h

theorem getElem?_of_get {xs : List Expr} {i : Nat} {x : Expr} (get : Get xs i x) :
    xs[i]? = some x := by
  induction get with
  | get_last p x i len =>
    have : i = p.length := by simpa using len.symm
    simp [this]
  | get_prev p x tail i before entry ih =>
    have : i < p.length := by simpa using before
    rw [List.getElem?_append_left this]
    exact ih

/-- The rank of a telescope request, from the row that provides it. -/
theorem telescope_rank (sup : Support key params pvs heights traces events d)
    (checked : checkTelescope key = true) {t block shared raw start xs ds z rank : F}
    (sent : ((76, [t, block, shared, raw, start, xs, ds, z, rank]), (1 : F)) ∈ events) :
    rank.val < 2 ^ 28 := by
  obtain ⟨m, among, r, live, message⟩ :=
    provider_of_request sup.store.batch checked (by decide : 76 ≠ 2) sent
  simp only [telescopeMembers, List.mem_cons, List.not_mem_nil, or_false] at among
  rcases among with rfl | rfl <;>
    simp only [telescopeNil, telescopeSnoc, telescopeMessage, List.map_cons, List.map_nil, total,
      List.cons.injEq, and_true] at message <;>
    obtain ⟨_, _, _, _, _, _, _, _, rfl⟩ := message <;> exact live.natBound (by decide)

/-- The raw flag of a telescope is a bit. -/
def rawBit (raw : F) : Bool := raw == 1

/-- A range check of `right - left - 2`. -/
private theorem two_below {left right diff : F} (leftBound : left.val < 2 ^ 28)
    (diffBound : diff.val < 2 ^ 28) (difference : diff = right - left - 2) :
    left.val + 2 ≤ right.val := by
  have sum : left + diff + 2 = right := by grind
  have value := congrArg Fin.val sum
  rw [Fin.val_add, Fin.val_add] at value
  change ((left.val + diff.val) % 2013265921 + 2) % 2013265921 = right.val at value
  omega

section Snoc

variable (sup : Support key params pvs heights traces events d)
  (live : Active params events telescopeSnoc r)
include sup live

private theorem local_read : readExpr d traces (cell r.cur 174) =
    .fvar (cell r.cur 88).val (readExpr d traces (cell r.cur 29)) := by
  obtain ⟨row, src, ht, hx, hy, _⟩ := Nested.Apps.expr_at sup.store live (start := 174) (by decide)
  have tag := live.column (col := 175) (rhs := k 1) (by decide)
  have index := live.column (col := 176) (rhs := c 88) (by decide)
  have type := live.column (col := 177) (rhs := c 29) (by decide)
  simp only [total] at tag index type
  rw [src]
  simp [construct, ht, hx, hy, tag, index, type]

private theorem pi_read : readExpr d traces (cell r.cur 125) =
    .pi (readExpr d traces (cell r.cur 2)) (readExpr d traces (cell r.cur 70)) := by
  obtain ⟨row, src, ht, hx, hy, _⟩ := Nested.Apps.expr_at sup.store live (start := 125) (by decide)
  have tag := live.column (col := 126) (rhs := k 6) (by decide)
  have domain := live.column (col := 127) (rhs := c 2) (by decide)
  have body := live.column (col := 128) (rhs := c 70) (by decide)
  simp only [total] at tag domain body
  rw [src]
  simp [construct, ht, hx, hy, tag, domain, body]

/-- The local's index is at least the bound of the three terms it follows. -/
private theorem fresh_of_live :
    (readExpr d traces (cell r.cur 165)).fvb ≤ (cell r.cur 88).val ∧
    (readExpr d traces (cell r.cur 125)).fvb ≤ (cell r.cur 88).val ∧
    arrayFvb (Arrays.readArray d traces (cell r.cur 111)) ≤ (cell r.cur 88).val := by
  have store := sup.store
  have at_expr {start lo : Nat} (read : Nested.Apps.exprRecord 1 start ∈ telescopeSnoc.reads)
      (split : ⟨c 1, c 88 +ₑ c (start+6) *ₑ k (-1), lo, lo+1⟩ ∈ telescopeSnoc.splits) :
      (readExpr d traces (cell r.cur start)).fvb ≤ (cell r.cur 88).val := by
    have request := (live.expr (start := start) read).fields
    rw [(store.batch.unit_attributes store.expressions store.agrees request).2.1]
    exact le28 (Arrays.entry_bounds store.batch store.expressions request).2 (live.bound split live.live)
      (by simp only [total]; grind)
  refine ⟨at_expr (start := 165) (lo := 262) (by decide) (by decide),
    at_expr (start := 125) (lo := 264) (by decide) (by decide), ?_⟩
  have request : ((5, [cell r.cur 111, cell r.cur 112, cell r.cur 113, cell r.cur 114, cell r.cur 115,
      cell r.cur 116, cell r.cur 117]), (1 : F)) ∈ events :=
    live.record (bus := 5) (start := 111) (width := 7) (by decide)
  have attributes := (Arrays.expression_array store.batch store.expressions store.arrays store.agrees
    request).2.2.1
  have bound := live.bound (s := ⟨c 1, c 88 +ₑ c 117 *ₑ k (-1), 260, 261⟩) (by decide) live.live
  have eq : arrayFvb (Arrays.readArray d traces (cell r.cur 111)) = (cell r.cur 117).val :=
    attributes.fvb_eq
  rw [eq]
  exact le28 attributes.fvb_lt bound (by simp only [total]; grind)

/-- A shared binder is the parameter at its position, and its domain does not
mention the block. A binder after the parameters carries the stripped domain. -/
private theorem shared_of_live
    (known : (Arrays.readArray d traces (cell r.cur 118)).length ≤ (cell r.cur 115).val →
      Kept (Known params traces events d annotations) (readExpr d traces (cell r.cur 2))) :
    ((cell r.cur 115).val < (Arrays.readArray d traces (cell r.cur 118)).length ∧
      (Arrays.readArray d traces (cell r.cur 118))[(cell r.cur 115).val]? =
        some (readExpr d traces (cell r.cur 174)) ∧
      Occurs (readExpr d traces (cell r.cur 2)) (Arrays.readArray d traces (cell r.cur 63)) false) ∨
    ((Arrays.readArray d traces (cell r.cur 118)).length ≤ (cell r.cur 115).val ∧
      Strips annotations (readExpr d traces (cell r.cur 2)) (readExpr d traces (cell r.cur 29))) := by
  have ⟨paramCount, paramBound⟩ : (Arrays.readArray d traces (cell r.cur 118)).length =
      (cell r.cur 122).val ∧ (cell r.cur 122).val < 2 ^ 28 :=
    live.arrayLength sup.store (start := 118) (by decide)
  have countBound : (cell r.cur 115).val < 2 ^ 28 :=
    (live.arrayLength sup.store (start := 111) (by decide)).2
  have same := live.column (col := 153) (rhs := c 255) (by decide)
  simp only [total] at same
  rcases bit_of_live live (bit := 153) (by decide) with off | on'
  · right
    have zero : cell r.cur 255 = 0 := same.symm.trans off
    have diff := gated_bound live (gate := no 255) (value := c 115 +ₑ c 122 *ₑ k (-1)) (lo := 258)
      (by decide) (no_eq_one zero)
    have le : (Arrays.readArray d traces (cell r.cur 118)).length ≤ (cell r.cur 115).val := by
      rw [paramCount]
      exact le28 paramBound diff (by simp only [total]; grind)
    have carried := gated_eq live (gate := no 255) (left := c 156) (right := c 29) (by decide)
      (no_eq_one zero)
    simp only [total] at carried
    have strips := sup.strips (known le)
      (live.request (bus := 79) (message := [c 2, c 156]) (by decide))
    simp only [total, carried] at strips
    exact ⟨le, strips⟩
  · left
    have one : cell r.cur 255 = 1 := same.symm.trans on'
    have diff := gated_bound live (gate := c 255) (value := k (-1) +ₑ c 115 *ₑ k (-1) +ₑ c 122)
      (lo := 256) (by decide) one
    have lt := (Range.lt28 countBound paramBound diff (by simp only [total]; grind)).1
    have get := Arrays.get sup.store.batch sup.store.arrays sup.gets
      (gated_request live (gate := 255) (bus := 8) (message := [c 118, c 115, c 174]) (by decide) one)
      (readExpr d traces)
    exact ⟨by rw [paramCount]; exact lt, getElem?_of_get get,
      sup.absent (gated_request live (gate := 255) (bus := 47) (message := [c 2, c 63, k 0])
        (by decide) one)⟩

/-- A domain from the one-based position `start` on is checked to be a type. -/
private theorem index_of_live
    (below : Point.Below key params pvs traces events (d.reading traces) Γ (cell r.cur 190).val)
    (positive : (cell r.cur 101).val ≠ 0) (position : (cell r.cur 101).val ≤ (cell r.cur 115).val + 1) :
    ∃ u, HasSort Γ (readExpr d traces (cell r.cur 2)) u := by
  have countBound : (cell r.cur 115).val < 2 ^ 28 :=
    (live.arrayLength sup.store (start := 111) (by decide)).2
  have enabled : cell r.cur 229 = 1 := by
    rcases optional_of_live live (difference := c 101) (bit := 227) (gate := 229) (by decide) with
      ⟨zero, _⟩ | ⟨_, one⟩
    · exact absurd (congrArg Fin.val zero) positive
    · exact one
  have square := live.zero (e := (c 1 *ₑ c 229) *ₑ c 268) (by decide)
  have squareEq := live.poly (e := c 230 *ₑ (k (-1) +ₑ c 230) -ₑ c 268) (by decide)
  have past := live.poly (e := c 229 *ₑ c 230 -ₑ c 231) (by decide)
  have index := live.poly (e := c 229 *ₑ no 230 -ₑ c 236) (by decide)
  have one : cell r.cur 1 = 1 := live.live
  simp only [total, one, enabled, no, Fin.one_mul] at square squareEq past index
  have bit : cell r.cur 230 = 0 := by
    rw [square] at squareEq
    rcases (babyBear_mul_eq_zero _ _).mp (by grind : cell r.cur 230 * (-1 + cell r.cur 230) = 0) with
      zero | isOne
    · exact zero
    · have later : cell r.cur 231 = 1 := by grind
      have diff := gated_bound live (gate := c 231) (value := k (-2) +ₑ c 101 +ₑ c 115 *ₑ k (-1))
        (lo := 232) (by decide) later
      have gap := two_below (right := cell r.cur 101) countBound diff (by simp only [total]; grind)
      exact absurd gap (by omega)
  exact sort_of_live sup live (gate := 236) (type := 20) (sort := 11) (check := 245) (red := 251)
    (skip := 237) (on' := 250) (bit := 248) (loC := 246) (loR := 252) (by decide) (by decide)
    (by decide) (by decide) (by decide) below (by rw [bit] at index; grind)

/-- One more binder. -/
private theorem snoc_of_live
    (below : Point.Below key params pvs traces events (d.reading traces) Γ (cell r.cur 190).val)
    (known : ∀ A ∈ (Arrays.readArray d traces (cell r.cur 91)).drop
      (Arrays.readArray d traces (cell r.cur 118)).length, Kept (Known params traces events d annotations) A)
    (rest : (∀ A ∈ (Arrays.readArray d traces (cell r.cur 134)).drop
        (Arrays.readArray d traces (cell r.cur 118)).length,
          Kept (Known params traces events d annotations) A) →
      Telescope annotations Γ (rawBit (cell r.cur 141)) (Arrays.readArray d traces (cell r.cur 63))
        (Arrays.readArray d traces (cell r.cur 118)) (cell r.cur 101).val
        (readExpr d traces (cell r.cur 165)) (Arrays.readArray d traces (cell r.cur 111))
        (Arrays.readArray d traces (cell r.cur 134)) (readExpr d traces (cell r.cur 79))) :
    Telescope annotations Γ (rawBit (cell r.cur 141)) (Arrays.readArray d traces (cell r.cur 63))
      (Arrays.readArray d traces (cell r.cur 118)) (cell r.cur 101).val
      (readExpr d traces (cell r.cur 165)) (Arrays.readArray d traces (cell r.cur 183))
      (Arrays.readArray d traces (cell r.cur 91)) (readExpr d traces (cell r.cur 144)) := by
  have store := sup.store
  have domains : Arrays.readArray d traces (cell r.cur 91) =
      Arrays.readArray d traces (cell r.cur 134) ++ [readExpr d traces (cell r.cur 2)] :=
    array_snoc live store (start := 91) (prior := 134) (entry := 2) (by decide)
      (live.column (rhs := k 1) (by decide)) (live.column (rhs := c 134) (by decide))
      (live.column (rhs := c 2) (by decide))
  have locals : Arrays.readArray d traces (cell r.cur 183) =
      Arrays.readArray d traces (cell r.cur 111) ++ [readExpr d traces (cell r.cur 174)] :=
    array_snoc live store (start := 183) (prior := 111) (entry := 174) (by decide)
      (live.column (rhs := k 1) (by decide)) (live.column (rhs := c 111) (by decide))
      (live.column (rhs := c 174) (by decide))
  have empty : Arrays.readArray d traces (cell r.cur 104) = [] :=
    array_nil live store (start := 104) (by decide) (live.poly (e := c 105) (by decide))
  have single : Arrays.readArray d traces (cell r.cur 56) = [readExpr d traces (cell r.cur 174)] := by
    have snoc := array_snoc live store (start := 56) (prior := 104) (entry := 174) (by decide)
      (live.column (rhs := k 1) (by decide)) (live.column (rhs := c 104) (by decide))
      (live.column (rhs := c 174) (by decide))
    rw [snoc, empty, List.nil_append]
  have prior := rest (fun A mem => known A (by
    rw [domains]
    obtain ⟨i, at_i⟩ := List.mem_iff_getElem?.mp mem
    refine List.mem_iff_getElem?.mpr ⟨i, ?_⟩
    rw [List.getElem?_drop] at at_i ⊢
    rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp at_i).1]
    exact at_i))
  have length : (Arrays.readArray d traces (cell r.cur 111)).length = (cell r.cur 115).val :=
    (live.arrayLength store (start := 111) (by decide)).1
  have last : (Arrays.readArray d traces (cell r.cur 118)).length ≤ (cell r.cur 115).val →
      Kept (Known params traces events d annotations) (readExpr d traces (cell r.cur 2)) := by
    intro le
    refine known _ ?_
    rw [domains, List.drop_append_of_le_length (by rw [prior.count, length]; exact le)]
    exact List.mem_append_right _ (List.mem_singleton_self _)
  have shared := shared_of_live sup live last
  obtain ⟨freshSource, freshPi, freshLocals⟩ := fresh_of_live sup live
  have own : natural telescopeSnoc.selector 190 ∈ telescopeSnoc.splits := by decide
  have localEq := local_read sup live
  have piEq := pi_read sup live
  have resultClosed : (readExpr d traces (cell r.cur 144)).lbr = 0 :=
    (store.lbr (live.expr (start := 144) (by decide))).trans
      (congrArg Fin.val (live.poly (e := c 149) (by decide)))
  have inst := sup.inst (live.request (bus := 10) (message := [c 70, c 56, k 0, c 144]) (by decide))
  simp only [total] at inst
  rw [single, localEq] at inst
  have wellScoped := scoped_of_request store (live.expr (start := 174) (by decide)).fields
  rw [localEq] at wellScoped
  have head : readExpr d traces (cell r.cur 79) = readExpr d traces (cell r.cur 125) ∨
      (rawBit (cell r.cur 141) = false ∧
        Red Γ.1 Γ.2 (readExpr d traces (cell r.cur 79)) (readExpr d traces (cell r.cur 125))) := by
    have flag := live.column (col := 141) (rhs := c 254) (by decide)
    simp only [total] at flag
    rcases bit_of_live live (bit := 141) (by decide) with off | on'
    · rcases reduces_of_live sup live (parent := 190) (source := 79) (target := 125) (child := 201)
        (lo := 202) (bit := 198) (gate := 200) (difference := c 79 +ₑ c 125 *ₑ k (-1)) own (by decide)
        (fun h => by simp only [total] at h; grind) (by decide) (by decide) below with same | red
      · exact .inl same
      · exact .inr ⟨by simp [rawBit, off], red⟩
    · have same := gated_eq live (gate := c 254) (left := c 79) (right := c 125) (by decide)
        (flag.symm.trans on')
      exact .inl (congrArg _ same)
  have annotation : Converts Γ (readExpr d traces (cell r.cur 2)) (readExpr d traces (cell r.cur 29)) ∧
      (readExpr d traces (cell r.cur 2) = readExpr d traces (cell r.cur 29) ∨
        ∃ u, HasSort Γ (readExpr d traces (cell r.cur 29)) u) := by
    rcases optional_of_live live (difference := c 2 +ₑ c 29 *ₑ k (-1)) (bit := 204) (gate := 206)
      (by decide) with ⟨zero, _⟩ | ⟨_, enabled⟩
    · have same : cell r.cur 2 = cell r.cur 29 := by simp only [total] at zero; grind
      exact ⟨.inl (congrArg _ same), .inl (congrArg _ same)⟩
    · obtain ⟨lt, provider⟩ := child_rank sup live (parent := 190) (child := 207) (lo := 208)
        (bus := 21) (gate := c 206) (pre := [cell r.cur 2, cell r.cur 29, 0]) (by decide) own (by decide)
        enabled (gated_request live (gate := 206) (bus := 21) (message := [c 2, c 29, k 0, c 207])
          (by decide) enabled)
      exact ⟨.inr (below.defeq (mode := false) lt provider),
        .inr (sort_of_live sup live (gate := 206) (type := 47) (sort := 38) (check := 218) (red := 224)
          (skip := 210) (on' := 223) (bit := 221) (loC := 219) (loR := 225) (by decide) (by decide)
          (by decide) (by decide) (by decide) below enabled)⟩
  have cursorFresh : (readExpr d traces (cell r.cur 79)).fvb ≤ (cell r.cur 88).val :=
    prior.bound.trans (Nat.max_le.mpr ⟨freshSource, freshLocals⟩)
  have resultBound : (readExpr d traces (cell r.cur 144)).fvb ≤ (cell r.cur 88).val + 1 := by
    refine inst_fvb inst (fun x mem => ?_) ?_
    · rw [List.mem_singleton.mp mem]
      simp [Expr.fvb]
    · have := freshPi
      rw [piEq] at this
      simp only [Expr.fvb, Nat.max_le] at this
      omega
  rw [piEq] at head freshPi
  rw [locals, domains, localEq]
  exact {
    binders := .snoc prior.binders head
      (fun le => by
        rcases shared with ⟨lt, _⟩ | ⟨_, strips⟩
        · rw [length] at le
          exact absurd le (by omega)
        · exact strips)
      annotation.1 annotation.2 ⟨cursorFresh, freshPi⟩ wellScoped prior.closed inst
    count := by simp [prior.count]
    closed := resultClosed
    bound := by
      rw [arrayFvb_append]
      refine resultBound.trans ?_
      simp only [Expr.fvb]
      omega
    parameters := by
      intro i x small entry
      rcases getElem?_snoc entry with old | ⟨rfl, rfl⟩
      · exact prior.parameters i x small old
      · rcases shared with ⟨_, get, _⟩ | ⟨le, _⟩
        · rw [length, ← localEq]
          exact get
        · rw [length] at small
          exact absurd small (by omega)
    independent := by
      intro i A small entry
      rcases getElem?_snoc entry with old | ⟨rfl, rfl⟩
      · exact prior.independent i A small old
      · rcases shared with ⟨_, _, absent⟩ | ⟨le, _⟩
        · exact absent
        · rw [prior.count, length] at small
          exact absurd small (by omega)
    sorts := by
      intro i A positive position entry
      rcases getElem?_snoc entry with old | ⟨rfl, rfl⟩
      · exact prior.sorts i A positive position old
      · rw [prior.count, length] at position
        exact index_of_live sup live below positive position }

end Snoc

/-- A request on bus 76 opens a telescope. The judgments are used only below
the rank of the request, and the annotation map only at the constants in the
domains of the binders after the parameters. -/
theorem telescope_of_request (sup : Support key params pvs heights traces events d)
    (checked : checkTelescope key = true) {t block shared raw start xs ds z rank : F}
    (sent : ((76, [t, block, shared, raw, start, xs, ds, z, rank]), (1 : F)) ∈ events)
    (below : Point.Below key params pvs traces events (d.reading traces) Γ rank.val)
    (known : ∀ A ∈ (Arrays.readArray d traces ds).drop (Arrays.readArray d traces shared).length,
      Kept (Known params traces events d annotations) A) :
    Telescope annotations Γ (rawBit raw) (Arrays.readArray d traces block)
      (Arrays.readArray d traces shared) start.val (readExpr d traces t)
      (Arrays.readArray d traces xs) (Arrays.readArray d traces ds) (readExpr d traces z) := by
  induction height : rank.val using Nat.strong_induction_on generalizing xs ds z rank with
  | ind _ ih =>
    obtain ⟨m, among, r, live, message⟩ :=
      provider_of_request sup.store.batch checked (by decide : 76 ≠ 2) sent
    simp only [telescopeMembers, List.mem_cons, List.not_mem_nil, or_false] at among
    rcases among with rfl | rfl
    all_goals
      simp only [telescopeNil, telescopeSnoc, telescopeMessage, List.map_cons, List.map_nil, total,
        List.cons.injEq, and_true] at message
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := message
    · have store := sup.store
      have closed : (readExpr d traces (cell r.cur 29)).lbr = 0 :=
        (store.lbr (live.expr (start := 29) (by decide))).trans
          (congrArg Fin.val (live.poly (e := c 34) (by decide)))
      rw [array_nil live store (start := 38) (by decide) (live.poly (e := c 39) (by decide)),
        array_nil live store (start := 9) (by decide) (live.poly (e := c 10) (by decide))]
      exact ⟨.nil closed, rfl, closed, Nat.le_max_left .., by simp, by simp, by simp⟩
    · have request := live.request (bus := 76)
        (message := telescopeMessage 165 63 118 141 101 111 134 79 195) (by decide)
      have lt := live.child_lt (parent := 190) (child := 195) (lo := 196) (hi := 197) (by decide)
        (by decide) (telescope_rank sup checked request)
      exact snoc_of_live sup live below known fun knownPrior =>
        ih _ (height ▸ lt) request
          ⟨fun h => below.check (h.trans lt), fun h => below.infer (h.trans lt),
            fun h => below.red (h.trans lt), fun h => below.defeq (h.trans lt)⟩ knownPrior rfl

end VLean.K.Family.Tele
