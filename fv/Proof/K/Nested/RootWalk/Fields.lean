import Proof.K.Nested.RootWalk.Premises

/-! `NpFields` and `NpAbsCtor`, buses 293 and 294: the sorts of the fields of
an opened constructor, and the abstracted root constructors. -/

set_option autoImplicit false
namespace VLean.K.Nested.RootWalk
open Swirl Expressions CoreSoundness
open Core.Families.Nested
open Core.Families.Nested.PublicCheck
open Judgment.Application (Store)
open Judgment.Normal (Active provider_of_request)
open LevelNorm (Member Split on eq need natural)
open Infer (Bundle Unit readE readA)
open Select (name readL)

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit
local infixl:65 " +ₑ " => Swirl.Expr.add
local infixl:70 " *ₑ " => Swirl.Expr.mul

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders} {B : Bundle} {K : Block} {block first : F}

/-! ## Levels -/

theorem leq_names {names : Names} (injective : Function.Injective names.levelParam) (u v : VLean.Level) :
    ConLeche.Level.leq (Substitution.namedLevel u) (Substitution.namedLevel v) =
      ConLeche.Level.leq (level names u) (level names v) := by
  have m : Apart.Matching (Apart.ByIndex names) := Apart.byIndex_matching injective
  have hu := (Apart.renamed_level names u).simplify m
  have hv := (Apart.renamed_level names v).simplify m
  simp only [ConLeche.Level.leq, Apart.leqCore_renamed m _ hu hv]

/-- ClLeqTop at the names of the bundle. -/
theorem leq_of_request
    (store : Store key params pvs heights traces events (Arrays.withLevels d traces))
    (checks : HelperChecks key) {l r res : F} (sent : Unit events 213 [l, r, res]) :
    Substitution.levelResultCode (ConLeche.Level.leq (level B.names (Levels.read traces l))
      (level B.names (Levels.read traces r))) = res := by
  rw [← leq_names (Apart.bundle_levels_injective B)]
  exact Substitution.clLeqTop_of_request store.batch checks.apart.leqTop
    (Apart.simpReads store checks.apart) (Apart.leqReads store checks.apart) sent

theorem code_eq_two {x : Option Bool} (h : Substitution.levelResultCode x = 2) : x = some true := by
  cases x with
  | none => exact absurd h (by decide)
  | some b => cases b with
    | false => exact absurd h (by decide)
    | true => rfl

theorem bit_injective {x y : Bool} (h : Occur.bit x = Occur.bit y) : x = y := by
  cases x <;> cases y <;> first | rfl | exact absurd h (by decide)

/-! ## The fields -/

/-- The condition of `FieldsAt` at one opened field. -/
def FieldOk (B : Bundle) (isProp large : Bool) (s : ConLeche.Level) (nP : Nat)
    (idx : List ConLeche.Expr) (l : Nat) (fv : ConLeche.Expr) : Prop :=
  ∃ u, InferAt B.source B.stage B.params B.view (nP + l) fv.fvarTypeD (.sort u) ∧
    FieldSortOk isProp large s idx fv u

private theorem typed_field
    (store : Store key params pvs heights traces events (Arrays.withLevels d traces))
    (checks : HelperChecks key) {b : F} (reads : Infer.Reads events d traces block first b B)
    {m : Member} {r : Frame} (live : Active params events m r) {start type sort univ : Nat}
    {fvs j nP h : F}
    (record : Apps.exprRecord m.selector start ∈ m.reads)
    (tag : cell r.cur (start+1) = 1) (ty : cell r.cur (start+3) = cell r.cur type)
    (sortRecord : Apps.exprRecord m.selector sort ∈ m.reads)
    (sortTag : eq m.selector (sort+1) (k 2) ∈ m.zeros)
    (sortLevel : cell r.cur (sort+2) = cell r.cur univ)
    (get : Unit events 8 [fvs, j, cell r.cur start])
    (infer : Unit events 253 [block, first, b, h, j + nP, cell r.cur type, cell r.cur sort])
    (jSmall : j.val < 2 ^ 28) (nSmall : nP.val < 2 ^ 28) {fv : ConLeche.Expr}
    (found : (readA B d traces fvs)[j.val]? = some fv) :
    InferAt B.source B.stage B.params B.view (nP.val + j.val) fv.fvarTypeD
      (.sort (level B.names (Levels.read traces (cell r.cur univ)))) := by
  have entry := terms_get (B := B) store checks get
  obtain rfl : readE B d traces (cell r.cur start) = fv := Option.some.inj (entry.symm.trans found)
  have typed : InferAt B.source B.stage B.params B.view (j + nP).val
      (readE B d traces (cell r.cur type)) (readE B d traces (cell r.cur sort)) :=
    Infer.npInfer_of_request store checks.apart.infer checks.apart.inferRows reads infer
  rw [Select.val_add_small jSmall nSmall] at typed
  have value := Infer.sort_at B.names store live sortRecord sortTag
  rw [sortLevel] at value
  have type' : (readE B d traces (cell r.cur start)).fvarTypeD = readE B d traces (cell r.cur type) := by
    obtain ⟨_, read, ht, hx, hy, _⟩ := Apps.expr_at store live record
    simp only [readE, Shift.readTerm, read, construct, ht, hx, hy, tag, ty]
    rfl
  rw [type', ← value]
  exact typed

private theorem zero_level
    (store : Store key params pvs heights traces events (Arrays.withLevels d traces))
    (checks : HelperChecks key) {m : Member} {r : Frame} (live : Active params events m r) {start : Nat}
    (mem : LevelNorm.level m.selector start ∈ m.reads)
    (off : on m.selector (c (start+1)) ∈ m.zeros) : Levels.read traces (cell r.cur start) = .zero :=
  (LevelMax.record store.batch checks.apart.infer.levels (live.request (bus := 4) mem)).shape.isZero
    (live.poly off)

/-- Every NpFields request checks the sorts of the opened fields from its
index on, at the bundle which it names. -/
theorem npFields_of_request
    (store : Store key params pvs heights traces events (Arrays.withLevels d traces))
    (checks : HelperChecks key) (inventory : checkFields key = true) {b : F}
    (reads : Infer.Reads events d traces block first b B) {isProp large s nP fvs idx j : F}
    (sent : Unit events 293 [block, first, b, isProp, large, s, nP, fvs, idx, j]) {prop elim : Bool}
    (propBit : isProp = Occur.bit prop) (elimBit : large = Occur.bit elim)
    {l : Nat} (later : j.val ≤ l) {fv : ConLeche.Expr} (found : (readA B d traces fvs)[l]? = some fv) :
    FieldOk B prop elim (level B.names (Levels.read traces s)) nP.val (readA B d traces idx) l fv := by
  induction rank : 2 ^ 28 - j.val using Nat.strong_induction_on generalizing j with
  | ind _ ih =>
    obtain ⟨m, among, r, live, payload⟩ :=
      provider_of_request store.batch inventory (by decide : 293 ≠ 2) sent
    simp only [fieldsMembers, List.mem_cons, List.not_mem_nil, or_false] at among
    rcases among with rfl | rfl | rfl | rfl | rfl
    all_goals
      change [_, _, _, _, _, _, _, _, _, _] = _ at payload
      simp only [total, List.cons.injEq, and_true] at payload
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := payload
      subst rank
    · have length : (readA B d traces (cell r.cur 99)).length = (cell r.cur 103).val :=
        (Apart.array_length store live (start := 99) (by decide)).1
      have stop : cell r.cur 116 = cell r.cur 103 := live.column (rhs := c 103) (by decide)
      have inside := (List.getElem?_eq_some_iff.mp found).1
      rw [length, ← stop] at inside
      omega
    · obtain ⟨next, less⟩ := Select.next_index (live.natBound (col := 140) (by decide))
      rcases Nat.lt_or_ge (cell r.cur 140).val l with after | here
      · exact ih _ less (live.request (bus := 293) (message := [c 89, c 99, c 86, c 137, c 143,
          c 149, c 146, c 120, c 130, k 1 +ₑ c 140]) (by decide)) (by simp only [total]; omega) rfl
      obtain rfl : (cell r.cur 140).val = l := Nat.le_antisymm later here
      have typed := typed_field store checks reads live (start := 111) (type := 102) (sort := 156)
        (univ := 165) (by decide) (live.column (rhs := k 1) (by decide))
        (live.column (rhs := c 102) (by decide)) (by decide) (by decide)
        (live.column (rhs := c 165) (by decide))
        (live.request (bus := 8) (message := [c 120, c 140, c 111]) (by decide))
        (live.request (bus := 253) (message := [c 89, c 99, c 86, c 127, c 140 +ₑ c 146, c 102,
          c 156]) (by decide))
        (live.natBound (col := 140) (by decide)) (live.natBound (col := 146) (by decide)) found
      refine ⟨_, typed, ?_⟩
      obtain rfl : prop = true :=
        bit_injective (propBit.symm.trans (live.column (col := 137) (rhs := k 1) (by decide)))
      obtain rfl : elim = false :=
        bit_injective (elimBit.symm.trans (live.poly (e := c 143) (by decide)))
      exact ⟨fun h => absurd h (by decide), fun _ h => absurd h (by decide)⟩
    · obtain ⟨next, less⟩ := Select.next_index (live.natBound (col := 140) (by decide))
      rcases Nat.lt_or_ge (cell r.cur 140).val l with after | here
      · exact ih _ less (live.request (bus := 293) (message := [c 89, c 99, c 86, c 137, c 143,
          c 149, c 146, c 120, c 130, k 1 +ₑ c 140]) (by decide)) (by simp only [total]; omega) rfl
      obtain rfl : (cell r.cur 140).val = l := Nat.le_antisymm later here
      have typed := typed_field store checks reads live (start := 111) (type := 102) (sort := 156)
        (univ := 165) (by decide) (live.column (rhs := k 1) (by decide))
        (live.column (rhs := c 102) (by decide)) (by decide) (by decide)
        (live.column (rhs := c 165) (by decide))
        (live.request (bus := 8) (message := [c 120, c 140, c 111]) (by decide))
        (live.request (bus := 253) (message := [c 89, c 99, c 86, c 127, c 140 +ₑ c 146, c 102,
          c 156]) (by decide))
        (live.natBound (col := 140) (by decide)) (live.natBound (col := 146) (by decide)) found
      refine ⟨_, typed, ?_⟩
      obtain rfl : prop = true :=
        bit_injective (propBit.symm.trans (live.column (col := 137) (rhs := k 1) (by decide)))
      have code := Apart.equiv_of_request (B := B) store checks.apart
        (live.request (bus := 214) (message := [c 165, c 172, k 2]) (by decide))
      simp only [total] at code
      rw [zero_level store checks live (start := 172) (by decide) (by decide)] at code
      refine ⟨fun h => absurd h (by decide), fun _ _ => ?_⟩
      rw [show ConLeche.Level.isEquiv (level B.names (Levels.read traces (cell r.cur 165))) .zero =
        some true from code_eq_two code]
      rfl
    · obtain ⟨next, less⟩ := Select.next_index (live.natBound (col := 143) (by decide))
      rcases Nat.lt_or_ge (cell r.cur 143).val l with after | here
      · exact ih _ less (live.request (bus := 293) (message := [c 89, c 102, c 86, c 140, c 146,
          c 152, c 149, c 123, c 133, k 1 +ₑ c 143]) (by decide)) (by simp only [total]; omega) rfl
      obtain rfl : (cell r.cur 143).val = l := Nat.le_antisymm later here
      have typed := typed_field store checks reads live (start := 114) (type := 105) (sort := 159)
        (univ := 168) (by decide) (live.column (rhs := k 1) (by decide))
        (live.column (rhs := c 105) (by decide)) (by decide) (by decide)
        (live.column (rhs := c 168) (by decide))
        (live.request (bus := 8) (message := [c 123, c 143, c 114]) (by decide))
        (live.request (bus := 253) (message := [c 89, c 102, c 86, c 130, c 143 +ₑ c 149, c 105,
          c 159]) (by decide))
        (live.natBound (col := 143) (by decide)) (live.natBound (col := 149) (by decide)) found
      refine ⟨_, typed, ?_⟩
      obtain rfl : prop = true :=
        bit_injective (propBit.symm.trans (live.column (col := 140) (rhs := k 1) (by decide)))
      have member := containsReads (B := B) store checks.contains
        (live.request (bus := 68) (message := [c 133, c 114, k 1]) (by decide))
      have entry := terms_get (B := B) store checks
        (live.request (bus := 8) (message := [c 123, c 143, c 114]) (by decide))
      obtain rfl : readE B d traces (cell r.cur 114) = fv := Option.some.inj (entry.symm.trans found)
      refine ⟨fun h => absurd h (by decide), fun _ _ => ?_⟩
      rw [Bool.or_eq_true]
      exact .inr (List.contains_iff_mem.mpr member)
    · obtain ⟨next, less⟩ := Select.next_index (live.natBound (col := 81) (by decide))
      rcases Nat.lt_or_ge (cell r.cur 81).val l with after | here
      · exact ih _ less (live.request (bus := 293) (message := [c 30, c 40, c 27, c 78, c 84,
          c 90, c 87, c 61, c 71, k 1 +ₑ c 81]) (by decide)) (by simp only [total]; omega) rfl
      obtain rfl : (cell r.cur 81).val = l := Nat.le_antisymm later here
      have typed := typed_field store checks reads live (start := 52) (type := 43) (sort := 97)
        (univ := 106) (by decide) (live.column (rhs := k 1) (by decide))
        (live.column (rhs := c 43) (by decide)) (by decide) (by decide)
        (live.column (rhs := c 106) (by decide))
        (live.request (bus := 8) (message := [c 61, c 81, c 52]) (by decide))
        (live.request (bus := 253) (message := [c 30, c 40, c 27, c 68, c 81 +ₑ c 87, c 43,
          c 97]) (by decide))
        (live.natBound (col := 81) (by decide)) (live.natBound (col := 87) (by decide)) found
      refine ⟨_, typed, ?_⟩
      obtain rfl : prop = false :=
        bit_injective (propBit.symm.trans (live.poly (e := c 78) (by decide)))
      have code := leq_of_request (B := B) store checks
        (live.request (bus := 213) (message := [c 106, c 90, k 2]) (by decide))
      exact ⟨fun _ => code_eq_two code, fun h => absurd h (by decide)⟩

/-- Every NpAbsCtor request checks the abstracted form of a constructor with
the requested field count. -/
theorem npAbsCtor_of_request
    (store : Store key params pvs heights traces events (Arrays.withLevels d traces))
    (checks : HelperChecks key) (fields : checkFields key = true) (inventory : checkAbsCtor key = true)
    (reads : Outside events d traces block first B K) {i nF nf : F}
    (sent : Unit events 294 [block, first, i, nF, nf]) (x : ConLeche.ConstantVal × Nat)
    (count : x.2 = nF.val) :
    AbsCtorAt B.source B.stage B.params B.view K.ctx x (readE B d traces nf) := by
  obtain ⟨m, among, r, live, payload⟩ :=
    provider_of_request store.batch inventory (by decide : 294 ≠ 2) sent
  simp only [absCtorMembers, List.mem_singleton] at among
  subst among
  change [_, _, _, _, _] = _ at payload
  simp only [total, List.cons.injEq, and_true] at payload
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := payload
  obtain ⟨nP, lps, sort, prop⟩ := reads.counts (live.request (bus := 222)
    (message := [c 86, c 117, c 201, c 184, c 253, c 153, c 150, c 172, c 163, c 178, c 166, c 169,
      c 175, c 181, c 210, c 229, c 147, c 220]) (by decide))
  obtain ⟨_, _, _, _, names, _⟩ := reads.header (live.request (bus := 223)
    (message := [c 86, c 117, c 187, c 134, c 236, c 194, c 120, c 141, c 223, c 204, c 127, c 256,
      c 213, c 156]) (by decide))
  have size : (readN B d traces (cell r.cur 256)).length = (cell r.cur 260).val ∧
      (cell r.cur 260).val < 2 ^ 28 := names_length store live (start := 256) (by decide)
  have defined := Occur.npLpIn_of_request store checks.apart.infer.levels checks.apart.infer.levelConcat
    checks.levelIn checks.levelArrayIn checks.paramsIn (Occur.LevelRangeReads.production d traces events)
    B.names (live.request (bus := 190) (message := [c 263, c 153, c 153 +ₑ c 184]) (by decide))
  have opened := Tele.npOpen_of_request store checks.open_ checks.apart.infer.concat
    checks.apart.infer.one B.names (live.request (bus := 202)
      (message := [c 263, c 250, c 253 +ₑ c 260, c 281, c 272]) (by decide))
  have sorts := live.request (bus := 293) (message := [c 86, c 117, k 1, c 147, k 0, c 229,
    c 253 +ₑ c 260, c 281, c 243, k 0]) (by decide)
  have empty := array_empty store live (start := 243) (by decide) (by decide)
  have base := Select.val_add_small (live.natBound (col := 253) (by decide)) size.2
  simp only [total] at nP lps sort prop names defined opened
  have top : (cell r.cur 253 + cell r.cur 260 : F).val = K.ctx.hiAt 0 := by
    rw [base, hiAt_eq, nP, ← names, size.1]
    omega
  refine ⟨?_, readA B d traces (cell r.cur 281), readE B d traces (cell r.cur 272), ?_, ?_⟩
  · change (readE B d traces (cell r.cur 263)).allLevelParamsDefined K.shape.lps = true
    rw [lps]
    exact defined
  · rw [count, ← top]
    exact opened
  · intro l fv found
    have ok := npFields_of_request store checks fields reads.infer sorts (elim := false) prop rfl
      (l := l) (Nat.zero_le _) found
    have idx : readA B d traces (cell r.cur 243) = [] := by
      simp only [readA, Shift.readTerms, empty, List.map_nil]
    simp only [total] at ok
    rw [idx, ← sort, top] at ok
    exact ok

end VLean.K.Nested.RootWalk
