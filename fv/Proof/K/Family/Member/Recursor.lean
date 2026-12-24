import Proof.K.Family.Member.Former

/-! The recursor's type of a member of a staged block. The row builds the
motive's type and the recursor's type by closing over the indices, the major
premise and the prefix that all members share, and checks the result at a
rank below the block's last rank. The types of all entries are available
there. With several members the row clears the K flag. -/

set_option autoImplicit false
namespace VLean.K.Family.Member
open Swirl Core Core.Families
open Expressions hiding childDifference
open LevelNorm (on eq need natural)
open Judgment.Normal (Active childDifference previous)
open Judgment.Stuck (array_snoc)

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit
local infixl:65 " +ₑ " => Swirl.Expr.add
local infixl:65 " -ₑ " => Swirl.Expr.sub
local infixl:70 " *ₑ " => Swirl.Expr.mul

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders} {r : Frame} {Γ : Context} {b : Block} {m : Families.Member}

/-- The order of the shared prefix that the block's seal checks: the motives
lie above the parameters, and the minor premises above both. The order of the
parameters comes from each member's row. -/
structure PrefixOrder (paramList motives minors : List VLean.Expr) : Prop where
  above : LocalsAfter motives (arrayFvb paramList)
  last : LocalsAfter minors (arrayFvb (paramList ++ motives))

theorem PrefixOrder.ordered {paramList motives minors : List VLean.Expr}
    (h : PrefixOrder paramList motives minors) (params : LocalsAfter paramList 0) :
    LocalsAfter (paramList ++ motives ++ minors) 0 :=
  localsAfter_append (localsAfter_append params h.above) h.last

variable (sup : Support key params pvs heights traces events d) (live : Active params events member r)
include sup live

/-- The parameters are ordered local variables. -/
theorem params_ordered : LocalsAfter (Arrays.readArray d traces (cell r.cur 219)) 0 := by
  have h := sup.locals (live.request (bus := 64) (message := [c 79, k 0]) (by decide))
  simp only [total, variables_read sup live] at h
  exact localsAfter_left h

/-- The motive lies above the parameters. -/
theorem motive_above : LocalsAfter [readExpr d traces (cell r.cur 166)]
    (arrayFvb (Arrays.readArray d traces (cell r.cur 219))) := by
  have ⟨fvb, bound⟩ := array_fvb sup live (start := 219) (by decide)
  simp only [Nat.reduceAdd] at fvb bound
  have above : (cell r.cur 225).val ≤ (cell r.cur 168).val := le28 bound
    (live.bound (s := ⟨c 0, c 168 +ₑ c 225 *ₑ k (-1), 465, 466⟩) (by decide) live.live)
    (by simp only [total]; grind)
  rw [motive_read sup live, fvb]
  exact .locals_after_snoc [] _ _ _ (Nat.zero_le _) above (.locals_after_nil _)

/-- The indices lie above the prefix, and the major premise above both. -/
theorem locals_ordered (shared : LocalsAfter (Arrays.readArray d traces (cell r.cur 226)) 0) :
    LocalsAfter (Arrays.readArray d traces (cell r.cur 226) ++
      Arrays.readArray d traces (cell r.cur 110) ++ [readExpr d traces (cell r.cur 127)]) 0 := by
  have indices := sup.locals (live.request (bus := 64) (message := [c 110, c 232]) (by decide))
  have ⟨prefixFvb, prefixBound⟩ := array_fvb sup live (start := 226) (by decide)
  have ⟨fullFvb, fullBound⟩ := array_fvb sup live (start := 79) (by decide)
  simp only [total, Nat.reduceAdd] at indices prefixFvb prefixBound fullFvb fullBound
  rw [← prefixFvb] at indices
  have abovePrefix : (cell r.cur 232).val ≤ (cell r.cur 129).val := le28 prefixBound
    (live.bound (s := ⟨c 0, c 129 +ₑ c 232 *ₑ k (-1), 467, 468⟩) (by decide) live.live)
    (by simp only [total]; grind)
  have aboveIndices : (cell r.cur 85).val ≤ (cell r.cur 129).val := le28 fullBound
    (live.bound (s := ⟨c 0, c 85 *ₑ k (-1) +ₑ c 129, 469, 470⟩) (by decide) live.live)
    (by simp only [total]; grind)
  rw [variables_read sup live, arrayFvb_concat] at fullFvb
  rw [major_read sup live]
  refine .locals_after_snoc _ _ _ _ ?_ (Nat.zero_le _) (localsAfter_append shared indices)
  rw [arrayFvb_concat]
  omega

/-- The sort of the motive: a universe parameter for large elimination. -/
theorem motive_sort (block : ReadsBlockData d traces r b) : readExpr d traces (cell r.cur 175) =
    .sort (if b.large then .param 0 else .zero) := by
  rw [sort_read sup live (start := 175) (by decide) (live.column (rhs := k 2) (by decide)), sup.level,
    block.large]
  have record := (LevelMax.record sup.tele.store.batch sup.levelRows
    (live.request (bus := 4) (message := [c 177, c 471, c 472, c 473, c 474, c 475, c 476])
      (by decide))).shape
  have kind : cell r.cur 471 = cell r.cur 124 := live.column (rhs := c 124) (by decide)
  have index : cell r.cur 472 = 0 := live.poly (e := c 472) (by decide)
  simp only [total] at record
  congr 1
  rcases large_bit live with off | on'
  · rw [off] at kind
    rw [off]
    exact record.isZero kind
  · rw [on'] at kind
    rw [on']
    simpa [index] using record.isParam kind

/-- The motive's type is the product over the indices and the major premise. -/
theorem motive_shape (block : ReadsBlockData d traces r b) (own : ReadsMemberData d traces r b m) :
    ClosePi Abs (.pi (apps (recursiveFamily b m) (Arrays.readArray d traces (cell r.cur 219) ++
        Arrays.readArray d traces (cell r.cur 110))) (.sort (if b.large then .param 0 else .zero)))
      (Arrays.readArray d traces (cell r.cur 110)) (readExpr d traces (cell r.cur 193)) := by
  have closed := sup.close (live.request (bus := 62) (message := [c 184, c 110, c 193]) (by decide))
  have tail := sup.tele.store.pi (live.expr (start := 184) (by decide)).fields
    (live.column (rhs := k 6) (by decide))
  have domain : cell r.cur 186 = cell r.cur 150 := live.column (rhs := c 150) (by decide)
  have body : cell r.cur 187 = cell r.cur 175 := live.column (rhs := c 175) (by decide)
  simp only [Nat.reduceAdd, domain, body, major_type sup live block own,
    motive_sort sup live block] at tail
  simp only [total, tail] at closed
  exact closed

/-- The array that the row closes over first: the indices and the major premise. -/
theorem major_args : Arrays.readArray d traces (cell r.cur 136) =
    Arrays.readArray d traces (cell r.cur 110) ++ [readExpr d traces (cell r.cur 127)] := by
  have store := sup.tele.store
  have joined := sup.concat (live.request (bus := 60) (message := [c 110, c 143, c 136]) (by decide))
  have last := array_snoc live store (start := 143) (prior := 145) (entry := 127) (by decide)
    (live.column (rhs := k 1) (by decide)) rfl (live.column (rhs := c 127) (by decide))
  have length := (live.arrayLength store (start := 143) (by decide)).1
  have one : cell r.cur 147 = 1 := live.column (rhs := k 1) (by decide)
  rw [last, List.length_append, List.length_singleton, one] at length
  have empty : Arrays.readArray d traces (cell r.cur 145) = [] :=
    List.length_eq_zero_iff.mp (by simpa using length)
  simp only [total] at joined
  rw [joined, last, empty, List.nil_append]

/-- The recursor's type closes the motive at the indices and the major
premise over the prefix, the indices and the major premise. -/
theorem type_shape (own : ReadsMemberData d traces r b m) :
    ClosePi Abs (.app (apps (readExpr d traces (cell r.cur 166))
        (Arrays.readArray d traces (cell r.cur 110))) (readExpr d traces (cell r.cur 127)))
      (Arrays.readArray d traces (cell r.cur 226) ++ Arrays.readArray d traces (cell r.cur 110) ++
        [readExpr d traces (cell r.cur 127)]) m.recursor.type := by
  have inner := sup.close (live.request (bus := 62) (message := [c 53, c 136, c 278]) (by decide))
  have outer := sup.close (live.request (bus := 62) (message := [c 278, c 226, c 236]) (by decide))
  have atMajor := sup.apps (live.request (bus := 61) (message := [c 166, c 110, c 2]) (by decide))
  have result := sup.tele.store.app (live.expr (start := 53) (by decide)).fields
    (live.column (rhs := k 4) (by decide))
  have head : cell r.cur 55 = cell r.cur 2 := live.column (rhs := c 2) (by decide)
  have major : cell r.cur 56 = cell r.cur 127 := live.column (rhs := c 127) (by decide)
  simp only [total] at inner outer atMajor
  simp only [Nat.reduceAdd, head, major, atMajor] at result
  rw [result, major_args sup live] at inner
  rw [own.recursorType, List.append_assoc]
  exact closePi_append inner outer

/-- The recursor premises of the family rule. The motive and the major
premise are the row's, and the judgments are those below the last rank. -/
theorem recursor_shape (block : ReadsBlockData d traces r b) (own : ReadsMemberData d traces r b m)
    (ctors : List MutualConstructorLayout)
    (shared : LocalsAfter (Arrays.readArray d traces (cell r.cur 226)) 0)
    (below : Point.Below key params pvs traces events (d.reading traces) Γ (cell r.cur 372).val) :
    IndexedRecursorShape Γ b m (Arrays.readArray d traces (cell r.cur 226))
      (layout d traces r ctors).indices (layout d traces r ctors).motive
      (.fvar (layout d traces r ctors).majorDepth (apps (recursiveFamily b m)
        (Arrays.readArray d traces (cell r.cur 219) ++ (layout d traces r ctors).indices)))
      (apps (recursiveFamily b m)
        (Arrays.readArray d traces (cell r.cur 219) ++ (layout d traces r ctors).indices))
      (layout d traces r ctors).motiveType := by
  have motive : (layout d traces r ctors).motive = readExpr d traces (cell r.cur 166) :=
    (motive_read sup live).symm
  have major : VLean.Expr.fvar (layout d traces r ctors).majorDepth (apps (recursiveFamily b m)
      (Arrays.readArray d traces (cell r.cur 219) ++ (layout d traces r ctors).indices)) =
        readExpr d traces (cell r.cur 127) := by
    rw [major_read sup live, major_type sup live block own]
    rfl
  rw [motive, major]
  refine ⟨locals_ordered sup live shared, motive_shape sup live block own, type_shape sup live own, ?_⟩
  obtain ⟨bound, provider⟩ := sup.tele.routing.ranked (bus := 18)
    (pre := [cell r.cur 236, cell r.cur 260]) (by decide)
    (live.request (bus := 18) (message := [c 236, c 260, c 477]) (by decide))
  have lt := live.child_lt (parent := 372) (child := 477) (lo := 478) (hi := 479) (by decide)
    (by decide) bound
  have checked := below.check lt provider
  have sort := sort_read sup live (start := 260) (by decide) (live.column (rhs := k 2) (by decide))
  change Check Γ.1 Γ.2 (readExpr d traces (cell r.cur 236)) (readExpr d traces (cell r.cur 260)) at checked
  rw [sort] at checked
  rw [own.recursorType]
  exact ⟨_, checked⟩

/-- With several members no recursor has the K rule. -/
theorem not_k (block : ReadsBlockData d traces r b) (own : ReadsMemberData d traces r b m)
    (several : 2 ≤ b.members.length) : m.isK = false := by
  have length := (live.arrayLength sup.tele.store (start := 22) (by decide)).1
  rw [block.members, List.length_map] at length
  have test := live.test (value := k (-1) +ₑ c 26) (bit := 458) (inverse := 459) (by decide)
  have ne : total params r (k (-1) +ₑ c 26) ≠ 0 := by
    intro zero
    simp only [total] at zero
    have one : cell r.cur 26 = 1 := by grind
    rw [one] at length
    exact absurd (length ▸ several) (by decide)
  replace test := test.trans (ite_eq_right ne)
  have single := live.poly (e := c 462 *ₑ c 458 -ₑ c 463) (by decide)
  have zero := live.poly (e := c 122 *ₑ c 463 -ₑ c 464) (by decide)
  have flag : cell r.cur 86 = cell r.cur 464 := live.column (rhs := c 464) (by decide)
  simp only [total, test] at single zero
  have off : cell r.cur 86 = 0 := by grind
  rw [own.isK, off]
  decide

end VLean.K.Family.Member
