import Proof.K.Nested.Replace.Walk
import Proof.K.Nested.ArrayOps.Take

set_option autoImplicit false
namespace VLean.K.Nested.Replace
open Swirl Expressions CoreSoundness
open Judgment.Application (Store)
open Judgment.Normal (Active provider_of_request)
open Shift (readTerm readTerms TakeReads)

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders} {r : Frame} {names : Names}

local notation "atC" => cell r.cur
local notation "tr" => readTerm names d traces

private theorem abs_hit (store : Store key params pvs heights traces events d)
    (get : Arrays.checkGet key = true) (take : TakeReads events (Arrays.readArray d traces))
    (members : MemberReads events d traces) (inj : Function.Injective names.constant)
    (live : Active params events absHit r) :
    tr (atC 139) = (Operation.const 132 158 125).apply names d traces r (tr (atC 107)) := by
  have src := const_at (names := names) store live (start := 107) (by decide) (by decide)
  have slot := live.column (col := 109) (rhs := c 83) (by decide)
  have us := live.column (col := 110) (rhs := c 158) (by decide)
  have index := first_member store get take members names inj live
    (slot := 83) (xs := 132) (i := 155) (entry := 116) (pre := 148)
    (by intro it mem; exact List.mem_cons_of_mem _ (List.mem_append_left _ mem))
    (by decide) (by decide)
  have image := lookup store get (live.request (bus := 8) (message := [c 125, c 155, c 139]) (by decide))
  simp only [total] at slot us image
  simp [Operation.apply, src, slot, us, ConLeche.targetAbs, index, List.getD_eq_getElem?_getD,
    readTerms, List.getElem?_map, image]

private theorem abs_range (store : Store key params pvs heights traces events d)
    (get : Arrays.checkGet key = true) (take : TakeReads events (Arrays.readArray d traces))
    (members : MemberReads events d traces) (inj : Function.Injective names.constant)
    (live : Active params events absRange r) :
    tr (atC 107) = (Operation.const 132 149 125).apply names d traces r (tr (atC 107)) := by
  have src := const_at (names := names) store live (start := 107) (by decide) (by decide)
  have slot := live.column (col := 109) (rhs := c 83) (by decide)
  have us := live.column (col := 110) (rhs := c 149) (by decide)
  have index := first_member store get take members names inj live
    (slot := 83) (xs := 132) (i := 146) (entry := 116) (pre := 139)
    (by intro it mem; exact List.mem_cons_of_mem _ (List.mem_append_left _ mem))
    (by decide) (by decide)
  obtain ⟨len, bound⟩ := array_length store live (start := 125) (by decide)
  have diff := live.bound (s := ⟨c 49, .add (.mul (c 129) (k (-1))) (c 146), 155, 156⟩)
    (by decide) live.live
  have le := le28 (right := atC 146) bound diff (by simp only [total]; grind)
  have image : (Arrays.readArray d traces (atC 125))[(atC 146).val]? = none :=
    List.getElem?_eq_none (len ▸ le)
  simp only [total] at slot us
  simp [Operation.apply, src, slot, us, ConLeche.targetAbs, index, List.getD_eq_getElem?_getD,
    readTerms, List.getElem?_map, image]

private theorem abs_member (store : Store key params pvs heights traces events d)
    (members : MemberReads events d traces) (inj : Function.Injective names.constant)
    (live : Active params events absMember r) :
    tr (atC 107) = (Operation.const 123 130 116).apply names d traces r (tr (atC 107)) := by
  have src := const_at (names := names) store live (start := 107) (by decide) (by decide)
  have slot := live.column (col := 109) (rhs := c 83) (by decide)
  have us := live.column (col := 110) (rhs := c 130) (by decide)
  have missing := member_miss names inj members (live.request (message := [c 83, c 123, k 0]) (by decide))
  simp only [total] at missing slot us
  simp [Operation.apply, src, slot, us, ConLeche.targetAbs, missing]

private theorem abs_levels (store : Store key params pvs heights traces events d)
    (levelStore : K.Levels.checkAir key = true)
    (clNeq : Levels.checkClNeq key = true) (lConcat : Levels.checkLConcat key = true)
    (neq : Levels.checkNpLvNeqA key = true) (decoder : d.readLevels = Arrays.readLevels traces)
    (inj : Function.Injective names.levelParam) (live : Active params events absLevels r) :
    tr (atC 83) = (Operation.const 99 106 92).apply names d traces r (tr (atC 83)) := by
  have src := const_at (names := names) store live (start := 83) (by decide) (by decide)
  have us := live.column (col := 86) (rhs := c 112) (by decide)
  have different := levels_ne store levelStore clNeq lConcat neq decoder names inj
    (live.request (message := [c 112, c 106]) (by decide))
  simp only [total] at different us
  simp [Operation.apply, src, us, ConLeche.targetAbs, different]

/-- Every checked unit request on bus 180 reads K67 on the decoded term.
The first matching name selects the hole. If that index is out of bounds,
K67 leaves the constant unchanged. -/
theorem npRepConst_of_request (store : Store key params pvs heights traces events d)
    (checked : checkConst key = true) (get : Arrays.checkGet key = true)
    (take : ArrayOps.checkTake key = true) (concat : Judgment.Stuck.checkConcat key = true)
    (members : MemberReads events d traces)
    (levelStore : K.Levels.checkAir key = true)
    (clNeq : Levels.checkClNeq key = true) (lConcat : Levels.checkLConcat key = true)
    (neq : Levels.checkNpLvNeqA key = true) (decoder : d.readLevels = Arrays.readLevels traces)
    (names : Names) (constantNames : Function.Injective names.constant)
    (levelNames : Function.Injective names.levelParam)
    {e xs us holes out : F} (sent : ((180, [e, xs, us, holes, out]), (1 : F)) ∈ events) :
    readTerm names d traces out = ConLeche.targetAbs (readNames names d traces xs)
      (readLevels names d us) (readTerms names d traces holes) (readTerm names d traces e) := by
  have takeReads : TakeReads events (Arrays.readArray d traces) := ArrayOps.takeReads store take concat
  induction rank : sizeOf (readTerm names d traces e) using Nat.strong_induction_on generalizing e out with
  | ind _ ih =>
    obtain ⟨m, among, r, live, message⟩ :=
      provider_of_request store.batch checked (by decide : 180 ≠ 2) sent
    simp only [constMembers, List.mem_cons, List.not_mem_nil, or_false] at among
    rcases among with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      simp only [leaf, literal, absHit, absRange, absMember, absLevels, compound, member,
        Operation.args, List.map_cons, List.map_nil, total, List.cons.injEq, and_true] at message
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := message
    · exact leaf_of_live store (.inl rfl) live
    · exact leaf_of_live store (.inr (.inl rfl)) live
    · exact leaf_of_live store (.inr (.inr rfl)) live
    · exact literal_of_live store live
    · exact abs_hit store get takeReads members constantNames live
    · exact abs_range store get takeReads members constantNames live
    · exact abs_member store members constantNames live
    · exact abs_levels store levelStore clNeq lConcat neq decoder levelNames live
    all_goals
      first
      | refine binary_of_live store (by decide) live ?_ (fun _ => rfl)
      | refine let_of_live store live ?_
      | refine proj_of_live store live ?_
      intro old new smaller request
      exact ih _ (rank ▸ smaller) request rfl

end VLean.K.Nested.Replace
