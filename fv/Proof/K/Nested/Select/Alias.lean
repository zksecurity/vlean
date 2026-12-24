import Proof.K.Nested.Select.Leaves

/-! NpAlias (bus 316) and NpAliasNo (bus 317). -/

set_option autoImplicit false
namespace VLean.K.Nested.Select
open Swirl Expressions CoreSoundness
open Core.Families.Nested.PublicCheck
open Judgment.Application (Store)
open Judgment.Normal (Active provider_of_request)
open LevelNorm (Member Split on eq need natural)
open Infer (Unit)

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders} {block first : F} {view : ConLeche.Env} {m : Member} {r : Frame}

local notation "v" => cell r.cur

/-! ## Encodings of the terms which the alias rules read -/

theorem name_injective (slots : Function.Injective d.slot) {i j : F} (h : name d i = name d j) : i = j :=
  slots (by simpa [name, indexNames] using h)

theorem name_ne_zero (i : F) : name d i ≠ ConLeche.natZeroName := by
  simp [name, indexNames, ConLeche.natZeroName]

theorem encode_const {ps : List ConLeche.Name} {i : Nat} :
    encode ps (.const i []) = .const (indexNames.constant i) [] := by
  simp [encode, term, declarationNames]

theorem const_of_encode {ps : List ConLeche.Name} {e : VLean.Expr} {C : ConLeche.Name}
    (h : encode ps e = .const C []) : ∃ i, e = .const i [] ∧ indexNames.constant i = C := by
  cases e <;> simp [encode, term, declarationNames] at h
  case const i us => exact ⟨i, by rw [h.2], h.1⟩

theorem sort_of_encode {ps : List ConLeche.Name} {e : VLean.Expr} {s : ConLeche.Level}
    (h : encode ps e = .sort s) :
    ∃ u, e = .sort u ∧ level (declarationNames indexNames ps) u = s := by
  cases e <;> simp [encode, term] at h
  case sort u => exact ⟨u, rfl, h⟩

/-- On levels without parameters the encoding is injective. -/
theorem closed_level_injective {n : Names} : ∀ {u u' : VLean.Level}, Core.lpb u ≤ 0 → Core.lpb u' ≤ 0 →
    level n u = level n u' → u = u' := by
  intro u
  induction u with
  | zero => intro u' _ _ h; cases u' <;> simp [level] at h; rfl
  | param i => intro u' small; simp [Core.lpb] at small
  | succ u ih =>
    intro u' small small' h
    cases u' <;> simp [level] at h
    exact congrArg _ (ih small small' h)
  | max a b iha ihb =>
    intro u' small small' h
    cases u' <;> simp [level] at h
    simp only [Core.lpb, Nat.max_le] at small small'
    rw [iha small.1 small'.1 h.1, ihb small.2 small'.2 h.2]
  | imax a b iha ihb =>
    intro u' small small' h
    cases u' <;> simp [level] at h
    simp only [Core.lpb, Nat.max_le] at small small'
    rw [iha small.1 small'.1 h.1, ihb small.2 small'.2 h.2]

theorem expr_sort
    (store : Store key params pvs heights traces events (Arrays.withLevels d traces))
    (live : Active params events m r) {start : Nat} (mem : Apps.exprRecord m.selector start ∈ m.reads) :
    (∀ u, readExpr (Arrays.withLevels d traces) traces (v start) = .sort u → v (start+1) = 2) ∧
    (v (start+1) = 2 → readExpr (Arrays.withLevels d traces) traces (v start) =
      .sort (Levels.read traces (v (start+2)))) := by
  obtain ⟨row, value, ht, hx, hy, _⟩ := Apps.expr_at store live mem
  constructor
  · intro u read
    rw [value] at read
    simp only [construct, ht, hx, hy] at read
    split at read
    case h_3 tag => exact Fin.ext tag
    all_goals injection read
  · intro tag
    rw [value]
    simp only [construct, ht, hx, hy, tag]
    rfl

/-- The level bound which the alias rules check on their own view requests. -/
theorem level_le (live : Active params events m r) {col lo : Nat}
    (own : natural m.selector col ∈ m.splits)
    (split : ⟨c m.selector, .add (k 2) (.mul (c col) (k (-1))), lo, lo + 1⟩ ∈ m.splits) :
    (v col).val ≤ 2 :=
  le28 (right := 2) (live.natBound own) (live.bound split live.live) (by simp only [total]; grind)

private theorem nil_of_length {α : Type} {xs : List α} {n : F} (len : xs.length = n.val) (zero : n = 0) :
    xs = [] :=
  List.length_eq_zero_iff.mp (len.trans (by rw [zero]; rfl))

/-- Every NpAlias request denotes a nullary alias of a nullary family. -/
theorem npAlias_of_request
    (store : Store key params pvs heights traces events (Arrays.withLevels d traces))
    (inventory : checkAlias key = true) (slots : Function.Injective d.slot)
    (views : Views events (Arrays.withLevels d traces) traces block first view) {n i : F}
    (sent : Unit events 316 [block, first, n, i]) : AliasPair view (name d n) (name d i) := by
  obtain ⟨m, among, r, live, payload⟩ :=
    provider_of_request store.batch inventory (by decide : 316 ≠ 2) sent
  simp only [aliasMembers, List.mem_cons, List.not_mem_nil, or_false] at among
  subst among
  change [_, _, _, _] = _ at payload
  simp only [total, List.cons.injEq, and_true] at payload
  obtain ⟨rfl, rfl, rfl, rfl⟩ := payload
  have ne : cell r.cur 96 ≠ cell r.cur 47 := by
    have h := Replace.reject_of_live live (bit := 157)
      (value := .add (.mul (c 47) (k (-1))) (c 96)) (by decide)
    intro same
    apply h
    simp only [total, same]
    grind
  obtain ⟨cvN, hint, foundN, arityN, typeN, _⟩ := views.defn (live.request (bus := 243)
    (message := [c 40, c 93, c 126, c 96, c 120, c 129, c 148]) (by decide))
    (level_le live (col := 126) (lo := 159) (by decide) (by decide))
  obtain ⟨cvC, caps, foundC, arityC, typeC, _⟩ := views.ind (live.request (bus := 241)
    (message := [c 40, c 93, c 74, c 47, c 71, c 77, c 138, c 123, c 33, c 86]) (by decide))
    (level_le live (col := 74) (lo := 166) (by decide) (by decide))
  simp only [total] at foundN arityN typeN foundC arityC typeC
  have noneN := nil_of_length arityN (live.poly (e := c 120) (by decide))
  have noneC := nil_of_length arityC (live.poly (e := c 71) (by decide))
  have sortN := (expr_sort store live (start := 129) (by decide)).2 (live.column (rhs := k 2) (by decide))
  have sortC := (expr_sort store live (start := 77) (by decide)).2 (live.column (rhs := k 2) (by decide))
  have idN : cell r.cur 131 = cell r.cur 141 := live.column (rhs := c 141) (by decide)
  have idC : cell r.cur 79 = cell r.cur 141 := live.column (rhs := c 141) (by decide)
  have value := (expr_const store live (start := 148) (by decide)).2
    (live.column (rhs := k 3) (by decide))
  have target : cell r.cur 150 = cell r.cur 47 := live.column (rhs := c 47) (by decide)
  have levelsSent := live.request (bus := 6) (message := [c 151, c 161, c 162, c 163, c 164, c 165])
    (by decide)
  have tag : cell r.cur 161 = 0 := live.poly (e := c 161) (by decide)
  simp only [List.map_cons, List.map_nil, total, tag] at levelsSent
  have levels := level_nil store levelsSent
  simp only [Nat.reduceAdd] at sortN sortC value
  rw [levels, target] at value
  rw [idN] at sortN
  rw [idC] at sortC
  rw [value, encode_const] at foundN
  rw [sortN, noneN] at typeN
  rw [sortC, noneC] at typeC
  refine ⟨fun same => ne (name_injective slots same), name_ne_zero _,
    ⟨cvN, hint, _, foundN, noneN, typeN⟩, ⟨cvC, caps, _, foundC, noneC, typeC⟩, ?_⟩
  intro cvN' cvC' hint' caps' s t atN sortN' atC sortC'
  have sameN := foundN.symm.trans atN
  have sameC := foundC.symm.trans atC
  simp only [Option.some.injEq, ConLeche.ConstantInfo.defnInfo.injEq,
    ConLeche.ConstantInfo.indInfo.injEq] at sameN sameC
  rw [← sameN.1, typeN] at sortN'
  rw [← sameC.1, typeC] at sortC'
  injection sortN' with sortN'
  injection sortC' with sortC'
  exact sortN'.symm.trans sortC'

/-- Every NpAliasNo request denotes a pair which is not an alias pair. -/
theorem npAliasNo_of_request
    (store : Store key params pvs heights traces events (Arrays.withLevels d traces))
    (checks : HelperChecks key) (inventory : checkAliasNo key = true) (slots : Function.Injective d.slot)
    (views : Views events (Arrays.withLevels d traces) traces block first view) {n i : F}
    (sent : Unit events 317 [block, first, n, i]) : ¬ AliasPair view (name d n) (name d i) := by
  obtain ⟨m, among, r, live, payload⟩ :=
    provider_of_request store.batch inventory (by decide : 317 ≠ 2) sent
  simp only [aliasNoMembers, List.mem_cons, List.not_mem_nil, or_false] at among
  rcases among with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    change [_, _, _, _] = _ at payload
    simp only [total, List.cons.injEq, and_true] at payload
    obtain ⟨rfl, rfl, rfl, rfl⟩ := payload
    intro pair
  · exact pair.ne rfl
  · obtain ⟨cv, hint, _, found, _⟩ := pair.alias
    exact views.notDefn (live.request (bus := 244) (message := [c 33, c 64, c 67, k 3]) (by decide))
      _ _ _ found
  · obtain ⟨cv, hint, _, found, _⟩ := pair.alias
    obtain ⟨cv', hint', found', _⟩ := views.defn (live.request (bus := 243)
      (message := [c 36, c 67, c 70, c 73, c 33, c 97, c 106]) (by decide))
      (level_le live (col := 70) (lo := 118) (by decide) (by decide))
    simp only [total] at found'
    have same := found'.symm.trans found
    simp only [Option.some.injEq, ConLeche.ConstantInfo.defnInfo.injEq] at same
    obtain ⟨j, read, target⟩ := const_of_encode same.2.1
    obtain ⟨kind, slot, levels⟩ := (expr_const store live (start := 106) (by decide)).1 _ _ read
    simp only [Nat.reduceAdd] at kind slot levels
    have slot : cell r.cur 108 = cell r.cur 43 := 
      name_injective slots ((congrArg indexNames.constant slot).symm.trans target)
    have zero := live.test (value := c 115) (bit := 120) (inverse := 121) (by decide)
    have one := live.test (value := .add (k (-1)) (c 115)) (bit := 122) (inverse := 123) (by decide)
    have two := live.test (value := .add (k (-2)) (c 115)) (bit := 124) (inverse := 125) (by decide)
    have sum := live.poly (e := .sub (.add (.add (c 120) (c 122)) (c 124)) (k 1)) (by decide)
    have g0 : cell r.cur 120 = cell r.cur 126 := live.column (rhs := c 126) (by decide)
    have g1 : cell r.cur 122 = cell r.cur 127 := live.column (rhs := c 127) (by decide)
    have g2 : cell r.cur 124 = cell r.cur 128 := live.column (rhs := c 128) (by decide)
    have bits : cell r.cur 126 = 1 ∨ cell r.cur 127 = 1 ∨ cell r.cur 128 = 1 := by
      rw [← g0, ← g1, ← g2]
      by_cases h0 : cell r.cur 120 = 1
      · exact .inl h0
      by_cases h1 : cell r.cur 122 = 1
      · exact .inr (.inl h1)
      refine .inr (.inr ?_)
      have z0 : cell r.cur 120 = 0 := by
        rw [zero] at h0 ⊢
        split at h0 <;> simp_all
      have z1 : cell r.cur 122 = 0 := by
        rw [one] at h1 ⊢
        split at h1 <;> simp_all
      simp only [total, z0, z1] at sum
      grind
    rcases bits with on' | on' | on'
    · apply nonzero_of_gated live (gate := c 126) (value := .add (k (-3)) (c 107)) (bit := 129)
        (inverse := 130) (right := 394) on' (by decide) (by decide) (by decide)
      simp only [total, kind]
      decide
    · apply nonzero_of_gated live (gate := c 127) (value := .add (.mul (c 43) (k (-1))) (c 108))
        (bit := 131) (inverse := 132) (right := 396) on' (by decide) (by decide) (by decide)
      simp only [total, slot]
      grind
    · have record := request_of_gate live (gate := c 128) (bus := 6)
        (message := [c 109, c 133, c 134, c 135, c 136, c 137]) on' (by decide)
      exact nonzero_of_gated live (gate := c 128) (value := c 136) (bit := 138) (inverse := 139)
        (right := 398) on' (by decide) (by decide) (by decide)
        ((level_nil_iff store record).mp levels.symm)
  · obtain ⟨cv, caps, _, found, _⟩ := pair.family
    exact views.notInd (live.request (bus := 244) (message := [c 33, c 64, c 40, k 0]) (by decide))
      _ _ found
  · obtain ⟨cv, hint, _, found, none, sort⟩ := pair.alias
    obtain ⟨cv', hint', found', arity, type, _⟩ := views.defn (live.request (bus := 243)
      (message := [c 36, c 67, c 70, c 73, c 33, c 97, c 106]) (by decide))
      (level_le live (col := 70) (lo := 118) (by decide) (by decide))
    simp only [total] at found' arity type
    have same := found'.symm.trans found
    simp only [Option.some.injEq, ConLeche.ConstantInfo.defnInfo.injEq] at same
    rw [same.1, none] at arity
    rw [same.1, sort] at type
    obtain ⟨u, read, _⟩ := sort_of_encode type.symm
    have kind := (expr_sort store live (start := 97) (by decide)).1 _ read
    have bit := live.poly (e := .mul (c 115) (.add (k (-1)) (c 115))) (by decide)
    have copy : cell r.cur 115 = cell r.cur 120 := live.column (rhs := c 120) (by decide)
    simp only [total, copy] at bit
    rcases (babyBear_mul_eq_zero _ _).mp bit with off | on'
    · apply nonzero_of_gated live (gate := .add (k 1) (.mul (c 120) (k (-1)))) (value := c 33)
        (bit := 121) (inverse := 122) (right := 394) (by simp only [total, off]; decide) (by decide)
        (by decide) (by decide)
      exact Fin.ext arity.symm
    · apply nonzero_of_gated live (gate := c 120) (value := .add (k (-2)) (c 98)) (bit := 123)
        (inverse := 124) (right := 396) (by simp only [total]; grind) (by decide) (by decide) (by decide)
      simp only [total, kind]
      decide
  · obtain ⟨cv, caps, _, found, none, sort⟩ := pair.family
    obtain ⟨cv', caps', found', arity, type, _⟩ := views.ind (live.request (bus := 241)
      (message := [c 43, c 81, c 84, c 50, c 40, c 117, c 114, c 111, c 33, c 74]) (by decide))
      (level_le live (col := 84) (lo := 129) (by decide) (by decide))
    simp only [total] at found' arity type
    have same := found'.symm.trans found
    simp only [Option.some.injEq, ConLeche.ConstantInfo.indInfo.injEq] at same
    rw [same.1, none] at arity
    rw [same.1, sort] at type
    obtain ⟨u, read, _⟩ := sort_of_encode type.symm
    have kind := (expr_sort store live (start := 117) (by decide)).1 _ read
    have bit := live.poly (e := .mul (c 126) (.add (k (-1)) (c 126))) (by decide)
    have copy : cell r.cur 126 = cell r.cur 131 := live.column (rhs := c 131) (by decide)
    simp only [total, copy] at bit
    rcases (babyBear_mul_eq_zero _ _).mp bit with off | on'
    · apply nonzero_of_gated live (gate := .add (k 1) (.mul (c 131) (k (-1)))) (value := c 40)
        (bit := 132) (inverse := 133) (right := 394) (by simp only [total, off]; decide) (by decide)
        (by decide) (by decide)
      exact Fin.ext arity.symm
    · apply nonzero_of_gated live (gate := c 131) (value := .add (k (-2)) (c 118)) (bit := 134)
        (inverse := 135) (right := 396) (by simp only [total]; grind) (by decide) (by decide) (by decide)
      simp only [total, kind]
      decide
  · obtain ⟨cvN, hintN, s, atN, noneN, typeN⟩ := pair.alias
    obtain ⟨cvC, capsC, t, atC, noneC, typeC⟩ := pair.family
    have equal := pair.sameSort _ _ _ _ _ _ atN typeN atC typeC
    obtain ⟨cv, hint, found, arity, type, scope⟩ := views.defn (live.request (bus := 243)
      (message := [c 40, c 93, c 126, c 96, c 120, c 129, c 155]) (by decide))
      (level_le live (col := 126) (lo := 164) (by decide) (by decide))
    obtain ⟨cv', caps', found', arity', type', scope'⟩ := views.ind (live.request (bus := 241)
      (message := [c 40, c 93, c 74, c 47, c 71, c 77, c 138, c 123, c 33, c 86]) (by decide))
      (level_le live (col := 74) (lo := 166) (by decide) (by decide))
    simp only [total] at found arity type scope found' arity' type' scope'
    have sameN := found.symm.trans atN
    have sameC := found'.symm.trans atC
    simp only [Option.some.injEq, ConLeche.ConstantInfo.defnInfo.injEq,
      ConLeche.ConstantInfo.indInfo.injEq] at sameN sameC
    have sortN := (expr_sort store live (start := 129) (by decide)).2
      (live.column (rhs := k 2) (by decide))
    have sortC := (expr_sort store live (start := 77) (by decide)).2
      (live.column (rhs := k 2) (by decide))
    have idN : cell r.cur 131 = cell r.cur 141 := live.column (rhs := c 141) (by decide)
    have idC : cell r.cur 79 = cell r.cur 148 := live.column (rhs := c 148) (by decide)
    simp only [Nat.reduceAdd] at sortN sortC
    rw [idN] at sortN
    rw [idC] at sortC
    rw [sameN.1, noneN] at arity type
    rw [sameC.1, noneC] at arity' type'
    rw [sortN] at type scope
    rw [sortC] at type' scope'
    rw [← arity] at scope
    rw [← arity'] at scope'
    rw [typeN] at type
    rw [typeC, ← equal] at type'
    have levels := type.symm.trans type'
    simp only [encode, term, ConLeche.Expr.sort.injEq] at levels
    exact Levels.clNeq_of_request store.batch checks.apart.infer.levels checks.apart.levelNeq
      (live.request (bus := 217) (message := [c 141, c 148]) (by decide))
      (closed_level_injective scope scope' levels)

end VLean.K.Nested.Select
