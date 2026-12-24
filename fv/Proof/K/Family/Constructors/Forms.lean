import Proof.K.Family.Constructors.Step

/-! The forms of the three constructor rows: the constructor type, its minor
premise and the body of its rule. -/

set_option autoImplicit false
namespace VLean.K.Family.Constructors
open Swirl Expressions Core Core.Families
open LevelNorm (on eq need natural)
open Judgment.Application (Store)
open Judgment.Normal (Active)

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit
local infixl:65 " +ₑ " => Swirl.Expr.add
local infixl:65 " -ₑ " => Swirl.Expr.sub
local infixl:70 " *ₑ " => Swirl.Expr.mul

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders} {r : Frame}

/-- A step of the loop at one header: the row extends a shorter prefix by one
constructor. -/
def Step (traces : List (Option Trace)) (events : List Event) (d : Decoders) (K : Key)
    (q first nu recTy : F) (name recName : List F) (large : Bool) (isK xs rules cursor flag : F) : Prop :=
  ∃ (x : Item) (xs' rules' cursor' flag' : F),
    Extends traces events d K isK xs rules cursor flag x xs' rules' cursor' flag' ∧
      Good traces events d K q first nu recTy name recName large
        (Arrays.readArray d traces K.ctors).length (Arrays.readArray d traces xs').length x

variable {K : Key} {q first nu ty recTy : F} {name recName : List F} {large : Bool} {u : Level}

theorem step_nullary (set : Setting key params pvs heights traces events d)
    (live : Active params events nullary r)
    (keys : K.fields = [cell r.cur 4, cell r.cur 5, cell r.cur 6, cell r.cur 7, cell r.cur 8,
      cell r.cur 12, cell r.cur 11])
    (H : Header traces events d K q first nu ty recTy name recName large u) :
    Step traces events d K q first nu recTy name recName large (cell r.cur 234) (cell r.cur 16)
      (cell r.cur 17) (cell r.cur 187) (cell r.cur 217) := by
  have store := set.store
  obtain ⟨grow, good, _, _, inside, length, total_, small, _, body⟩ :=
    step_common set .nullary live (fields := 0) rfl false rfl keys H
  change (cell r.cur 170).val = _ at length
  change (cell r.cur 182).val = _ at total_
  refine ⟨_, _, _, _, _, grow, good (.nullary rfl rfl ?_ ?_ ?_)⟩
  · have type := node_const store live (id := 74) (start := 159) (by decide) (by decide)
    rw [show cell r.cur (159 + 1) = cell r.cur 4 from live.column (rhs := c 4) (by decide),
      show cell r.cur (159 + 2) = cell r.cur 7 from live.column (rhs := c 7) (by decide)] at type
    simp only [Key.fields, List.cons.injEq] at keys
    rw [← keys.1, ← keys.2.2.2.1, H.plain] at type
    exact type
  · have minor := node_app store live (id := 186) (start := 193) (by decide) (by decide)
    have fn := node_bvar store live (id := 194) (start := 201) (by decide) (by decide)
    rw [show cell r.cur (201 + 1) = -1 + cell r.cur 170 from
      live.column (rhs := k (-1) +ₑ c 170) (by decide), pred_val (by omega), length] at fn
    rw [show readExpr d traces (cell r.cur (193 + 1)) = _ from fn,
      show cell r.cur (193 + 2) = cell r.cur 14 from live.column (rhs := c 14) (by decide)] at minor
    exact minor
  · have tail := node_bvar store live (id := 19) (start := 209) (by decide) (by decide)
    rw [show cell r.cur (209 + 1) = cell r.cur 170 * -1 + cell r.cur 182 from
      live.column (rhs := c 170 *ₑ k (-1) +ₑ c 182) (by decide),
      sub_val (by rw [length, total_]; omega), length, total_] at tail
    rw [tail, ← Nat.sub_sub, Nat.sub_right_comm] at body
    exact body

/-- `n - (j+1) + 1` for an ordinal `j` of `n`. -/
private theorem depth_val {x y : F} {n j : Nat} (small : n < 2 ^ 28) (hx : x.val = j + 1)
    (hy : y.val = n) (inside : j < n) : (1 + x * -1 + y).val = n - j := by
  have shape : 1 + x * -1 + y = 1 + (x * -1 + y) := by grind
  have inner := sub_val (x := x) (y := y) (by omega)
  rw [shape, succ_val (by omega), inner]
  omega

theorem step_unary (set : Setting key params pvs heights traces events d)
    (live : Active params events unary r)
    (keys : K.fields = [cell r.cur 4, cell r.cur 5, cell r.cur 6, cell r.cur 7, cell r.cur 8,
      cell r.cur 12, cell r.cur 11])
    (H : Header traces events d K q first nu ty recTy name recName large u) :
    Step traces events d K q first nu recTy name recName large (cell r.cur 330) (cell r.cur 16)
      (cell r.cur 17) (cell r.cur 195) 1 := by
  have store := set.store
  obtain ⟨grow, good, _, _, inside, length, total_, small, _, body⟩ :=
    step_common set .unary live (fields := 1) rfl true rfl keys H
  change (cell r.cur 178).val = _ at length
  change (cell r.cur 190).val = _ at total_
  simp only [Key.fields, List.cons.injEq, and_true] at keys
  obtain ⟨former, _, _, plain, head, major, _⟩ := keys
  refine ⟨_, _, _, _, _, grow, good (.recursive rfl rfl ?_ ?_ ?_)⟩
  · have type := node_pi store live (id := 74) (start := 159) (by decide) (by decide)
    have domain := node_const store live (id := 161) (start := 167) (by decide) (by decide)
    rw [show cell r.cur (167 + 1) = cell r.cur 4 from live.column (rhs := c 4) (by decide),
      show cell r.cur (167 + 2) = cell r.cur 7 from live.column (rhs := c 7) (by decide),
      ← former, ← plain, H.plain] at domain
    rw [show cell r.cur (159 + 1) = cell r.cur 161 from live.column (rhs := c 161) (by decide),
      show readExpr d traces (cell r.cur (159 + 2)) = _ from domain] at type
    exact type
  · have outer := node_pi store live (id := 194) (start := 201) (by decide) (by decide)
    have inner := node_pi store live (id := 203) (start := 209) (by decide) (by decide)
    have hyp := node_app store live (id := 210) (start := 217) (by decide) (by decide)
    have hypFn := node_bvar store live (id := 218) (start := 225) (by decide) (by decide)
    have hypArg := node_bvar store live (id := 219) (start := 233) (by decide) (by decide)
    have result := node_app store live (id := 211) (start := 241) (by decide) (by decide)
    have resultFn := node_bvar store live (id := 242) (start := 249) (by decide) (by decide)
    have applied := node_app store live (id := 243) (start := 257) (by decide) (by decide)
    have arg := node_bvar store live (id := 259) (start := 265) (by decide) (by decide)
    rw [show cell r.cur (225 + 1) = cell r.cur 178 from live.column (rhs := c 178) (by decide),
      length] at hypFn
    rw [show cell r.cur (233 + 1) = 0 from live.poly (e := c 234) (by decide)] at hypArg
    rw [show cell r.cur (249 + 1) = 1 + cell r.cur 178 from
      live.column (rhs := k 1 +ₑ c 178) (by decide), succ_val (by omega), length] at resultFn
    rw [show cell r.cur (265 + 1) = 1 from live.column (rhs := k 1) (by decide)] at arg
    rw [show cell r.cur (257 + 1) = cell r.cur 14 from live.column (rhs := c 14) (by decide),
      show readExpr d traces (cell r.cur (257 + 2)) = _ from arg] at applied
    rw [show readExpr d traces (cell r.cur (241 + 1)) = _ from resultFn,
      show readExpr d traces (cell r.cur (241 + 2)) = _ from applied] at result
    rw [show readExpr d traces (cell r.cur (217 + 1)) = _ from hypFn,
      show readExpr d traces (cell r.cur (217 + 2)) = _ from hypArg] at hyp
    rw [show readExpr d traces (cell r.cur (209 + 1)) = _ from hyp,
      show readExpr d traces (cell r.cur (209 + 2)) = _ from result] at inner
    rw [show cell r.cur (201 + 1) = cell r.cur 12 from live.column (rhs := c 12) (by decide),
      show readExpr d traces (cell r.cur (201 + 2)) = _ from inner, ← major] at outer
    exact outer
  · have outer := node_lam store live (id := 19) (start := 273) (by decide) (by decide)
    have app := node_app store live (id := 275) (start := 281) (by decide) (by decide)
    have minor := node_app store live (id := 282) (start := 289) (by decide) (by decide)
    have minorFn := node_bvar store live (id := 290) (start := 297) (by decide) (by decide)
    have minorArg := node_bvar store live (id := 291) (start := 305) (by decide) (by decide)
    have call := bvarApp_of_request store set.checked
      (live.request (bus := 50) (message := [c 283, c 8, k 0, k 2 +ₑ c 190]) (by decide))
    have count : (2 + cell r.cur 190).val = (Arrays.readArray d traces K.ctors).length + 2 := by
      have small' : (cell r.cur 190).val < 2 ^ 28 := total_ ▸ small
      rw [show 2 + cell r.cur 190 = 1 + (1 + cell r.cur 190) by grind, Fin.val_add, succ_val small']
      change (1 + ((cell r.cur 190).val + 1)) % 2013265921 = _
      rw [show (cell r.cur 190).val = _ from total_] at small' ⊢
      omega
    simp only [total] at call
    rw [count, ← head] at call
    rw [show cell r.cur (297 + 1) = 1 + cell r.cur 178 * -1 + cell r.cur 190 from
      live.column (rhs := k 1 +ₑ (c 178 *ₑ k (-1)) +ₑ c 190) (by decide),
      depth_val small length total_ inside] at minorFn
    rw [show cell r.cur (305 + 1) = 0 from live.poly (e := c 306) (by decide)] at minorArg
    rw [show readExpr d traces (cell r.cur (289 + 1)) = _ from minorFn,
      show readExpr d traces (cell r.cur (289 + 2)) = _ from minorArg] at minor
    rw [show readExpr d traces (cell r.cur (281 + 1)) = _ from minor,
      show readExpr d traces (cell r.cur (281 + 2)) = _ from call] at app
    rw [show cell r.cur (273 + 1) = cell r.cur 12 from live.column (rhs := c 12) (by decide),
      show readExpr d traces (cell r.cur (273 + 2)) = _ from app, ← major] at outer
    rw [outer] at body
    simpa [directRecursiveBody, bvarArgs] using body

theorem step_field (set : Setting key params pvs heights traces events d)
    (live : Active params events field r)
    (keys : K.fields = [cell r.cur 4, cell r.cur 5, cell r.cur 6, cell r.cur 7, cell r.cur 8,
      cell r.cur 12, cell r.cur 11])
    (H : Header traces events d K q first nu ty recTy name recName large u) :
    Step traces events d K q first nu recTy name recName large (cell r.cur 296) (cell r.cur 16)
      (cell r.cur 17) (cell r.cur 201) (cell r.cur 279) := by
  have store := set.store
  obtain ⟨grow, good, rank, span, inside, length, total_, small, us, body⟩ :=
    step_common set .field live (fields := 1) rfl false rfl keys H
  change (cell r.cur 184).val = _ at length
  change (cell r.cur 196).val = _ at total_
  simp only [Key.fields, List.cons.injEq, and_true] at keys
  obtain ⟨former, _, _, plain, head, major, prop⟩ := keys
  refine ⟨_, _, _, _, _, grow, good (.field (cell r.cur 161) (cell r.cur 21) rfl rfl ?_ ?_ ?_ ?_ ?_ ?_)⟩
  · exact prop.trans (live.poly (e := c 11) (by decide))
  · have type := node_pi store live (id := 75) (start := 160) (by decide) (by decide)
    have target := node_const store live (id := 162) (start := 168) (by decide) (by decide)
    rw [show cell r.cur (168 + 1) = cell r.cur 4 from live.column (rhs := c 4) (by decide),
      show cell r.cur (168 + 2) = cell r.cur 7 from live.column (rhs := c 7) (by decide),
      ← former, ← plain, H.plain] at target
    rw [show readExpr d traces (cell r.cur (160 + 2)) = _ from target] at type
    exact type
  · refine ⟨cell r.cur 176, ?_, ?_, ?_⟩
    · rw [former]
      exact live.request (bus := 54) (message := [c 4, c 13, c 161, c 176]) (by decide)
    · rw [← rank]
      exact live.bound (s := ⟨c 2, k (-1) +ₑ c 22 +ₑ (c 176 *ₑ k (-1)), 177, 178⟩) (by decide) live.live
    · rw [← span]
      exact live.bound (s := ⟨c 2, k (-1) +ₑ c 20 +ₑ (c 176 *ₑ k (-1)), 179, 180⟩) (by decide) live.live
  · exact ⟨_, live.request (bus := 12) (message := [c 161, c 146, c 21]) (by decide), us⟩
  · have outer := node_pi store live (id := 200) (start := 207) (by decide) (by decide)
    have result := node_app store live (id := 209) (start := 215) (by decide) (by decide)
    have resultFn := node_bvar store live (id := 216) (start := 223) (by decide) (by decide)
    have applied := node_app store live (id := 217) (start := 231) (by decide) (by decide)
    have arg := node_bvar store live (id := 233) (start := 239) (by decide) (by decide)
    rw [show cell r.cur (223 + 1) = cell r.cur 184 from live.column (rhs := c 184) (by decide),
      length] at resultFn
    rw [show cell r.cur (239 + 1) = 0 from live.poly (e := c 240) (by decide)] at arg
    rw [show cell r.cur (231 + 1) = cell r.cur 14 from live.column (rhs := c 14) (by decide),
      show readExpr d traces (cell r.cur (231 + 2)) = _ from arg] at applied
    rw [show readExpr d traces (cell r.cur (215 + 1)) = _ from resultFn,
      show readExpr d traces (cell r.cur (215 + 2)) = _ from applied] at result
    rw [show cell r.cur (207 + 1) = cell r.cur 21 from live.column (rhs := c 21) (by decide),
      show readExpr d traces (cell r.cur (207 + 2)) = _ from result] at outer
    exact outer
  · have outer := node_lam store live (id := 19) (start := 247) (by decide) (by decide)
    have app := node_app store live (id := 249) (start := 255) (by decide) (by decide)
    have fn := node_bvar store live (id := 256) (start := 263) (by decide) (by decide)
    have arg := node_bvar store live (id := 257) (start := 271) (by decide) (by decide)
    rw [show cell r.cur (263 + 1) = 1 + cell r.cur 184 * -1 + cell r.cur 196 from
      live.column (rhs := k 1 +ₑ (c 184 *ₑ k (-1)) +ₑ c 196) (by decide),
      depth_val small length total_ inside] at fn
    rw [show cell r.cur (271 + 1) = 0 from live.poly (e := c 272) (by decide)] at arg
    rw [show readExpr d traces (cell r.cur (255 + 1)) = _ from fn,
      show readExpr d traces (cell r.cur (255 + 2)) = _ from arg] at app
    rw [show cell r.cur (247 + 1) = cell r.cur 21 from live.column (rhs := c 21) (by decide),
      show readExpr d traces (cell r.cur (247 + 2)) = _ from app] at outer
    rw [outer] at body
    exact body

end VLean.K.Family.Constructors
