import Proof.K.Nested.Compare.Rows

/-! `NpLS` and `NpScalar`. `NpLS` has no rank: a request made by its `pi`
rule reads the domain and codomain of the decoded terms, so the recursion
descends on the size of the left term. `NpScalar` is not recursive. -/

set_option autoImplicit false
namespace VLean.K.Nested.Compare
open Swirl Expressions CoreSoundness
open Core.Families.Nested.PublicCheck
open Judgment.Normal (Active provider_of_request)
open Shift (readTerm)

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders} {B : Bundle} {r : Frame}

local notation "v" => cell r.cur

/-- A unit `NpLS(x, y)` lookup. -/
theorem npLS_of_request (set : Setting key params pvs heights traces events d)
    (checked : Judgment.Normal.checkBus key 266 lsMembers = true)
    {names : Names} (distinct : Function.Injective names.levelParam)
    {x y : F} (sent : UnitRequest events 266 [x, y]) :
    LevelShape (readTerm names d traces x) (readTerm names d traces y) := by
  induction size : sizeOf (readTerm names d traces x) using Nat.strong_induction_on
      generalizing x y with
  | ind _ ih =>
    obtain ⟨m, among, r, live, message⟩ :=
      provider_of_request set.store.batch checked (by decide : 266 ≠ 2) sent
    simp only [lsMembers, List.mem_cons, List.not_mem_nil, or_false] at among
    rcases among with rfl | rfl | rfl
    · change [cell r.cur 17, cell r.cur 17] = [x, y] at message
      simp only [List.cons.injEq, and_true] at message
      obtain ⟨rfl, rfl⟩ := message
      exact .refl _
    · change [cell r.cur 70, cell r.cur 79] = [x, y] at message
      simp only [List.cons.injEq, and_true] at message
      obtain ⟨rfl, rfl⟩ := message
      have left := sort_at set live (start := 70) (x := 56) (by decide) (by decide)
      have right := sort_at set live (start := 79) (x := 63) (by decide) (by decide)
      have equal := clEq_true set.store.batch set.checks.levels distinct
        (live.request (bus := 214) (message := [c 56, c 63, k 2]) (by decide))
      simp only [readTerm, left, right, term]
      exact .sort _ _ equal
    · change [cell r.cur 92, cell r.cur 101] = [x, y] at message
      simp only [List.cons.injEq, and_true] at message
      obtain ⟨rfl, rfl⟩ := message
      have left := pi_at set live (start := 92) (x := 56) (y := 74) (by decide) (by decide)
      have right := pi_at set live (start := 101) (x := 65) (y := 83) (by decide) (by decide)
      simp only [readTerm, left, right, term] at size ⊢
      refine .pi (ih _ ?_ (live.request (bus := 266) (message := [c 56, c 65]) (by decide)) rfl)
        (ih _ ?_ (live.request (bus := 266) (message := [c 74, c 83]) (by decide)) rfl)
      all_goals
        rw [← size]
        simp +arith [readTerm]

/-- The meaning of `NpScalar(K, b, h, x, y)`. -/
abbrev ScalarMeaning (B : Bundle) (d : Decoders) (traces : List (Option Trace)) (x y : F) : Prop :=
  ScalarCompare B.stage B.params B.view (readTerm B.names d traces x) (readTerm B.names d traces y)

/-- The view entry of a stored wrapper, with its application. -/
private abbrev Wrapped (B : Bundle) (wrapped type : ConLeche.Expr) : Prop :=
  ∃ (slot u : ConLeche.Name) (second : ConLeche.Expr) (level : ConLeche.Level)
    (value : ConLeche.Expr), WrapperAt B.view slot u second ∧ wrapped = wrapperApp slot level type value

private theorem one_name {ps : List ConLeche.Name} (arity : ps.length = (1 : F).val) :
    ∃ u, ps = [u] := List.length_eq_one_iff.mp arity

private theorem wrapped_of_reads {block first b lvl slot ty value : F}
    (reads : Reads events d traces block first b B) (stored : lvl.val ≤ (stageCode b).val)
    (sent : UnitRequest events 243 [block, first, lvl, slot, 1, ty, value])
    {a bb second app arg target : VLean.Expr} {w u : Level}
    (typeEq : readExpr d traces ty = .pi a (.pi bb (.sort w)))
    (valueEq : readExpr d traces value = .lam (.sort (.param 0)) (.lam second (.bvar 1)))
    (appEq : app = .app (.app (.const (d.slot slot) [u]) target) arg) :
    Wrapped B (term B.names id app) (term B.names id target) := by
  obtain ⟨cv, hint, found, arity, type, _⟩ := reads.viewDefn sent stored
  obtain ⟨p, only⟩ := one_name arity
  refine ⟨indexNames.constant (d.slot slot), p, encode [p] second, CoreSoundness.level B.names u, term B.names id arg,
    ⟨cv, hint, encode [p] a, encode [p] bb, CoreSoundness.level (declarationNames indexNames [p]) w, ?_, only, ?_⟩, ?_⟩
  · rw [found, valueEq, only]
    rfl
  · rw [type, typeEq, only]
    rfl
  · rw [appEq]
    rfl

/-- The view entry of a stored type alias: a monomorphic definition of a sort. -/
private theorem alias_of_reads {block first b lvl slot ty value : F}
    (reads : Reads events d traces block first b B) (stored : lvl.val ≤ (stageCode b).val)
    (sent : UnitRequest events 243 [block, first, lvl, slot, 0, ty, value]) {u : Level}
    (typeEq : readExpr d traces ty = .sort u) :
    ValueAliasAt B.view (indexNames.constant (d.slot slot)) (readTerm B.names d traces value) := by
  obtain ⟨cv, hint, found, arity, type, bound⟩ := reads.viewDefn sent stored
  have none : cv.levelParams = [] := List.length_eq_zero_iff.mp arity
  refine ⟨cv, hint, CoreSoundness.level (declarationNames indexNames cv.levelParams) u, ?_, none, ?_⟩
  · rw [found, encode, term_closed (n := declarationNames indexNames cv.levelParams)
      (n' := B.names) rfl (Nat.le_zero.mp bound)]
  · rw [type, typeEq]
    rfl

section Members

variable (set : Setting key params pvs heights traces events d)
include set

private theorem wrapper_of_live {rev : Bool} (live : Active params events (wrapper rev) r)
    (reads : Reads events d traces (v 86) (v 135) (v 65) B) :
    Wrapped B (readTerm B.names d traces (v 261)) (readTerm B.names d traces (v 230)) ∧
      EncodedRigid B.stage B.params (readTerm B.names d traces (v 230)) := by
  obtain ⟨ps, stageEq, _⟩ := bundle_at live (b := 65) (ps := 193) (low := 270) (high := 271)
    (lo := 272) (by cases rev <;> decide) (by cases rev <;> decide)
  have stored := early_at live (lvl := 166) (lo := 278) stageEq (by cases rev <;> decide)
    (.inl (by cases rev <;> decide))
  have view := live.request (bus := 243) (message := [c 86, c 135, c 166, c 93, k 1, c 117, c 126])
    (by cases rev <;> decide)
  have rigid := live.request (bus := 258) (message := [c 86, c 135, stage 65 193, c 193, c 230])
    (by cases rev <;> decide)
  simp only [List.map_cons, List.map_nil, stageEq] at rigid
  simp only [total, ps] at view rigid
  have a0 := app_at set live (start := 261) (x := 175) (y := 252) (by cases rev <;> decide) (by cases rev <;> decide)
  have a1 := app_at set live (start := 175) (x := 141) (y := 230) (by cases rev <;> decide) (by cases rev <;> decide)
  have a2 := const_at set live (start := 141) (x := 93) (y := 239) (by cases rev <;> decide) (by cases rev <;> decide)
  have us := levels_single set live (start := 239) (nil := 169) (head := 159) (by cases rev <;> decide)
    (by cases rev <;> decide) (by cases rev <;> decide) (by cases rev <;> decide)
  have l0 := lam_at set live (start := 126) (x := 212) (y := 150) (by cases rev <;> decide) (by cases rev <;> decide)
  have l1 := sort_at set live (start := 212) (x := 196) (by cases rev <;> decide) (by cases rev <;> decide)
  have l2 := lam_at set live (start := 150) (x := 203) (y := 68) (by cases rev <;> decide) (by cases rev <;> decide)
  have l3 := bvar_at set live (start := 68) (by cases rev <;> decide) (by cases rev <;> decide) (by cases rev <;> decide)
  have param := param_at set live (start := 196) (by cases rev <;> decide) (by cases rev <;> decide) (by cases rev <;> decide)
  have p0 := pi_at set live (start := 117) (x := 56) (y := 184) (by cases rev <;> decide) (by cases rev <;> decide)
  have p1 := pi_at set live (start := 184) (x := 77) (y := 221) (by cases rev <;> decide) (by cases rev <;> decide)
  have p2 := sort_at set live (start := 221) (x := 245) (by cases rev <;> decide) (by cases rev <;> decide)
  rw [a1, a2, us] at a0
  rw [l1, l2, l3, param] at l0
  rw [p1, p2] at p0
  exact ⟨wrapped_of_reads reads stored view p0 l0 a0, reads.rigid rigid⟩

private theorem wrapperAlias_of_live {rev : Bool} (live : Active params events (wrapperAlias rev) r)
    (reads : Reads events d traces (v 129) (v 187) (v 108) B) :
    Wrapped B (readTerm B.names d traces (v 313)) (readTerm B.names d traces (v 282)) ∧
      ∃ C T, readTerm B.names d traces (v 282) = .const C [] ∧ ValueAliasAt B.view C T ∧
        EncodedRigid B.stage B.params T := by
  obtain ⟨ps, stageEq, _⟩ := bundle_at live (b := 108) (ps := 245) (low := 322) (high := 323)
    (lo := 324) (by cases rev <;> decide) (by cases rev <;> decide)
  have stored := early_at live (lvl := 218) (lo := 330) stageEq (by cases rev <;> decide)
    (.inl (by cases rev <;> decide))
  have storedAlias := early_at live (lvl := 89) (lo := 332) stageEq (by cases rev <;> decide)
    (.inr (by cases rev <;> decide))
  have view := live.request (bus := 243) (message := [c 129, c 187, c 218, c 145, k 1, c 169, c 178])
    (by cases rev <;> decide)
  have aliasView := live.request (bus := 243) (message := [c 129, c 187, c 89, c 65, k 0, c 99, c 136])
    (by cases rev <;> decide)
  have rigid := live.request (bus := 258) (message := [c 129, c 187, stage 108 245, c 245, c 136])
    (by cases rev <;> decide)
  simp only [List.map_cons, List.map_nil, stageEq] at rigid
  simp only [total, ps] at view aliasView rigid
  have a0 := app_at set live (start := 313) (x := 227) (y := 304) (by cases rev <;> decide) (by cases rev <;> decide)
  have a1 := app_at set live (start := 227) (x := 193) (y := 282) (by cases rev <;> decide) (by cases rev <;> decide)
  have a2 := const_at set live (start := 193) (x := 145) (y := 291) (by cases rev <;> decide) (by cases rev <;> decide)
  have us := levels_single set live (start := 291) (nil := 221) (head := 211) (by cases rev <;> decide)
    (by cases rev <;> decide) (by cases rev <;> decide) (by cases rev <;> decide)
  have nil := levels_nil set live (start := 221) (by cases rev <;> decide) (by cases rev <;> decide)
  have l0 := lam_at set live (start := 178) (x := 264) (y := 202) (by cases rev <;> decide) (by cases rev <;> decide)
  have l1 := sort_at set live (start := 264) (x := 248) (by cases rev <;> decide) (by cases rev <;> decide)
  have l2 := lam_at set live (start := 202) (x := 255) (y := 111) (by cases rev <;> decide) (by cases rev <;> decide)
  have l3 := bvar_at set live (start := 111) (by cases rev <;> decide) (by cases rev <;> decide) (by cases rev <;> decide)
  have param := param_at set live (start := 248) (by cases rev <;> decide) (by cases rev <;> decide) (by cases rev <;> decide)
  have p0 := pi_at set live (start := 169) (x := 56) (y := 236) (by cases rev <;> decide) (by cases rev <;> decide)
  have p1 := pi_at set live (start := 236) (x := 120) (y := 273) (by cases rev <;> decide) (by cases rev <;> decide)
  have p2 := sort_at set live (start := 273) (x := 297) (by cases rev <;> decide) (by cases rev <;> decide)
  have type := const_at set live (start := 282) (x := 65) (y := 221) (by cases rev <;> decide) (by cases rev <;> decide)
  have sort := sort_at set live (start := 99) (x := 92) (by cases rev <;> decide) (by cases rev <;> decide)
  rw [a1, a2, us] at a0
  rw [l1, l2, l3, param] at l0
  rw [p1, p2] at p0
  refine ⟨wrapped_of_reads reads stored view p0 l0 a0, _, _, ?_,
    alias_of_reads reads storedAlias aliasView sort, reads.rigid rigid⟩
  rw [readTerm, type, nil]
  rfl

private theorem aliased_of_live {rev : Bool} (live : Active params events (aliased rev) r)
    (reads : Reads events d traces (v 59) (v 108) (v 56) B) :
    ∃ C, readTerm B.names d traces (v 90) = .const C [] ∧
      ValueAliasAt B.view C (readTerm B.names d traces (v 126)) ∧
        EncodedRigid B.stage B.params (readTerm B.names d traces (v 126)) := by
  obtain ⟨ps, stageEq, _⟩ := bundle_at live (b := 56) (ps := 123) (low := 142) (high := 143)
    (lo := 144) (by cases rev <;> decide) (by cases rev <;> decide)
  have stored := early_at live (lvl := 114) (lo := 150) stageEq (by cases rev <;> decide)
    (.inl (by cases rev <;> decide))
  have view := live.request (bus := 243) (message := [c 59, c 108, c 114, c 66, k 0, c 99, c 126])
    (by cases rev <;> decide)
  have rigid := live.request (bus := 258) (message := [c 59, c 108, stage 56 123, c 123, c 126])
    (by cases rev <;> decide)
  simp only [List.map_cons, List.map_nil, stageEq] at rigid
  simp only [total, ps] at view rigid
  have type := const_at set live (start := 90) (x := 66) (y := 117) (by cases rev <;> decide) (by cases rev <;> decide)
  have nil := levels_nil set live (start := 117) (by cases rev <;> decide) (by cases rev <;> decide)
  have sort := sort_at set live (start := 99) (x := 135) (by cases rev <;> decide) (by cases rev <;> decide)
  refine ⟨_, ?_, alias_of_reads reads stored view sort, reads.rigid rigid⟩
  rw [readTerm, type, nil]
  rfl

omit set in
private theorem head_of_live {right : Bool} (live : Active params events (head right) r)
    (reads : Reads events d traces (v 59) (v 66) (v 56) B) : ScalarMeaning B d traces (v 90) (v 99) := by
  obtain ⟨ps, stageEq, _⟩ := bundle_at live (b := 56) (ps := 78) (low := 108) (high := 109)
    (lo := 110) (by cases right <;> decide) (by cases right <;> decide)
  have rigid := live.request (bus := 258) (message := [c 59, c 66, stage 56 78, c 78, c 81])
    (by cases right <;> decide)
  simp only [List.map_cons, List.map_nil, stageEq] at rigid
  simp only [total, ps] at rigid
  refine .head (reads.rigid rigid)
    (reads.headReduction (live.request (bus := 255) (message := [c 72, c 90, c 81]) (by cases right <;> decide)))
    (reads.headReduction (live.request (bus := 255) (message := [c 75, c 99, c 81]) (by cases right <;> decide)))
    ?_
  rw [Bool.or_eq_true]
  cases right
  · exact .inl (reads.nonProof (live.request (bus := 261) (message := [c 59, c 66, c 56, c 90, k 1]) (by decide)))
  · exact .inr (reads.nonProof (live.request (bus := 261) (message := [c 59, c 66, c 56, c 99, k 1]) (by decide)))

/-- A unit `NpScalar(K, b, h, x, y)` lookup. -/
theorem npScalar_of_request (checked : checkInventory key = true) {block first b h x y : F}
    (reads : Reads events d traces block first b B)
    (sent : UnitRequest events 265 [block, first, b, h, x, y]) : ScalarMeaning B d traces x y := by
  simp only [checkInventory, buses, List.all_cons, List.all_nil, Bool.and_eq_true] at checked
  obtain ⟨_, _, scalar, shape, _⟩ := checked
  obtain ⟨m, among, r, live, message⟩ :=
    provider_of_request set.store.batch scalar (by decide : 265 ≠ 2) sent
  simp only [scalarMembers, List.mem_cons, List.not_mem_nil, or_false] at among
  rcases among with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    change [_, _, _, _, _, _] = [block, first, b, h, x, y] at message
    simp only [total, List.cons.injEq, and_true] at message
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := message
  · exact .levels (npLS_of_request set shape B.distinct
      (live.request (bus := 266) (message := [c 72, c 81]) (by decide)))
  · obtain ⟨⟨slot, u, second, l, value, stored, app⟩, rigid⟩ := wrapper_of_live set live reads
    rw [ScalarMeaning, app]
    exact .wrapper _ _ _ _ _ _ stored rigid
  · obtain ⟨⟨slot, u, second, l, value, stored, app⟩, rigid⟩ := wrapper_of_live set live reads
    rw [ScalarMeaning, app]
    exact .wrapperRev _ _ _ _ _ _ stored rigid
  · obtain ⟨⟨slot, u, second, l, value, stored, app⟩, C, T, const, aliased, rigid⟩ :=
      wrapperAlias_of_live set live reads
    rw [ScalarMeaning, app, const]
    exact .wrapperAlias _ _ _ _ _ _ _ stored aliased rigid
  · obtain ⟨⟨slot, u, second, l, value, stored, app⟩, C, T, const, aliased, rigid⟩ :=
      wrapperAlias_of_live set live reads
    rw [ScalarMeaning, app, const]
    exact .wrapperAliasRev _ _ _ _ _ _ _ stored aliased rigid
  · obtain ⟨C, const, stored, rigid⟩ := aliased_of_live set live reads
    rw [ScalarMeaning, const]
    exact .alias _ _ stored rigid
  · obtain ⟨C, const, stored, rigid⟩ := aliased_of_live set live reads
    rw [ScalarMeaning, const]
    exact .aliasRev _ _ stored rigid
  · exact head_of_live live reads
  · exact head_of_live live reads

end Members

end VLean.K.Nested.Compare
