import Proof.K.Nested.Infer.Premises

set_option autoImplicit false
namespace VLean.K.Nested.Infer
open Swirl Expressions CoreSoundness
open Core.Families.Nested.PublicCheck
open FamilySoundness.NestedSourceView (lvInst termI instantiate_term foldr_lpb_le)
open Judgment.Application (Store)
open Judgment.Normal (Active)
open LevelNorm (need)

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders} {B : Bundle} {r : Frame}

local notation "v" => cell r.cur

theorem sort_of_live (store : Store key params pvs heights traces events (Arrays.withLevels d traces))
    (checks : HelperChecks key) (h : Active params events sort r) :
    InferMeaning B d traces (v 66) (v 69) (v 91) := by
  have expr := sort_at B.names store h (start := 69) (by decide) (by decide)
  have ty := sort_at B.names store h (start := 91) (by decide) (by decide)
  have u := h.column (col := 71) (rhs := c 100) (by decide)
  have su := h.column (col := 93) (rhs := c 84) (by decide)
  have succ := LevelMax.record store.batch checks.levels
    (h.request (bus := 4) (message := (List.range' 84 7).map c) (by decide))
  -- The level constructor's input is the same level read by the expression.
  have shape := (succ.shape.isSucc (h.column (col := 85) (rhs := k 2) (by decide))).2
  simp only [total] at u su shape
  change readE B d traces (v 69) = _ at expr
  change readE B d traces (v 91) = _ at ty
  unfold InferMeaning
  rw [expr, ty, u, su, shape, show v 86 = v 100 from h.column (col := 86) (rhs := c 100) (by decide)]
  exact .sort _ _

theorem fvar_of_live (store : Store key params pvs heights traces events (Arrays.withLevels d traces))
    (h : Active params events fvar r) :
    InferMeaning B d traces (v 27) (v 30) (v 48) := by
  have src := Tele.fvar_at B.names store h (start := 30) (index := c 45) (type := 48)
    (by decide) (by decide) (by decide) (by decide)
  change readE B d traces (v 30) = _ at src
  unfold InferMeaning
  rw [src]
  exact .fvar _ _ _ (below_at h (child := 45) (parent := 27) (lo := 57) (by decide) (by decide) (by decide))

private theorem level_specialize (N : Names) (us : List Level) (u : Level)
    (bound : Core.lpb u ≤ us.length) :
    level N (Substitution.substLevel (Substitution.positionalLookup us) u) =
      lvInst (us.map (level N)) u := by
  induction u with
  | param i =>
    have inside : i < us.length := by simpa [Core.lpb] using bound
    simp [Substitution.substLevel, Substitution.positionalLookup, lvInst,
      List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem inside]
  | _ => simp_all [Substitution.substLevel, Core.lpb, level, lvInst, Nat.max_le]

private theorem term_specialize (N : Names) (us : List Level) (e : VLean.Expr)
    (bound : Core.exprLpb e ≤ us.length) :
    term N id (Substitution.substExpr (Substitution.positionalLookup us) e) =
      termI N (us.map (level N)) e := by
  induction e with
  | const slot levels =>
    have every := foldr_lpb_le (by simpa [Core.exprLpb] using bound)
    simp only [Substitution.substExpr, term, termI, List.map_map]
    congr 1
    apply List.map_congr_left
    intro u hu
    exact level_specialize N us u (every u hu)
  | _ => simp_all [Substitution.substExpr, Core.exprLpb, term, termI, level_specialize, Nat.max_le]

private theorem const_at (store : Store key params pvs heights traces events (Arrays.withLevels d traces))
    {m : LevelNorm.Member} (h : Active params events m r) {start slot us : Nat}
    (record : Apps.exprRecord m.selector start ∈ m.reads)
    (tag : LevelNorm.eq m.selector (start+1) (k 3) ∈ m.zeros)
    (name : LevelNorm.eq m.selector (start+2) (c slot) ∈ m.zeros)
    (levels : LevelNorm.eq m.selector (start+3) (c us) ∈ m.zeros) :
    readE B d traces (v start) = .const (indexNames.constant (d.slot (v slot)))
      ((Arrays.readLevels traces (v us)).map (level B.names)) := by
  obtain ⟨row, decoded, ht, hx, hy, _⟩ := Apps.expr_at store h record
  simp only [readE, Shift.readTerm, decoded, construct, ht, hx, hy, h.column tag, h.column name,
    h.column levels, total]
  rfl

theorem const_of_live (store : Store key params pvs heights traces events (Arrays.withLevels d traces))
    (checks : HelperChecks key) (h : Active params events const r)
    (reads : Reads events d traces (v 28) (v 71) (v 25) B) :
    InferMeaning B d traces (v 59) (v 62) (v 83) := by
  have expr := const_at (B := B) store h (start := 62) (slot := 35) (us := 101)
    (by decide) (by decide) (by decide) (by decide)
  have code := (bundle_at h (b := 25) (ps := 80) (low := 107) (high := 108) (lo := 109)
    (by decide) (by intro z hz; exact List.mem_append_right _ hz)
    (by intro s hs; exact List.mem_append_right _ hs)).1
  have diff := h.bound (s := ⟨c 13, .add (.add (c 25) (.mul (c 77) (k (-1))))
    (.mul (c 80) (k (-1))), 115, 116⟩) (by decide) h.live
  have lvl : (v 77).val ≤ (stageCode (v 25)).val :=
    le28 (h.natBound (col := 77) (by decide)) diff (by
      simp only [total, stageCode, ← code]
      grind)
  obtain ⟨ci, stored, arity, nd, ty, scope⟩ := reads.viewAny
    (h.request (bus := 240) (message := [c 28, c 71, c 77, c 35, c 22, c 92]) (by decide)) lvl
  simp only [total] at ty scope arity stored
  have arr := levelView store h (start := 101) (by decide)
  have len : (Arrays.readLevels traces (v 101)).length = ci.toConstantVal.levelParams.length := by
    rw [Arrays.readLevels, List.length_map, arr.length,
      show v 105 = v 22 from h.column (col := 105) (rhs := c 22) (by decide), arity]
  have subst := Substitution.npLInst_of_request store checks.levels checks.get checks.levelConcat
    checks.levelSubst checks.levelArray checks.levelExpr
    (h.request (bus := 174) (message := [c 92, c 101, c 83]) (by decide))
  simp only [total] at subst
  have result : readE B d traces (v 83) =
      ci.toConstantVal.type.instantiateLevelParams ci.toConstantVal.levelParams
        ((Arrays.readLevels traces (v 101)).map (level B.names)) := by
    change term B.names id (Substitution.readTerm d traces (v 83)) = _
    rw [subst, term_specialize _ _ _ (by rw [len, arity]; exact scope), ty]
    symm
    exact instantiate_term B.names _ ((Arrays.readLevels traces (v 101)).map (level B.names))
      nd (by rw [List.length_map]; exact len) _ (arity ▸ scope)
  unfold InferMeaning
  rw [expr, result]
  exact .const _ _ ((Arrays.readLevels traces (v 101)).map (level B.names)) ci stored
    (by rw [List.length_map]; exact len)

theorem nat_of_live (store : Store key params pvs heights traces events (Arrays.withLevels d traces))
    (h : Active params events nat r) (reads : Reads events d traces (v 59) (v 78) (v 56) B) :
    InferMeaning B d traces (v 66) (v 69) (v 108) := by
  have ty := const_at (B := B) store h (start := 108) (slot := 84) (us := 117)
    (by decide) (by decide) (by decide) (by decide)
  have arr := levelView store h (start := 117) (by decide)
  have nil := (arr.cases.resolve_right (by
    rintro ⟨tag, _⟩
    have off : v 118 = 0 := h.poly (e := c 118) (by decide)
    change v 118 = 1 at tag
    rw [off] at tag
    exact (by decide : (0 : F) ≠ 1) tag)).2
  obtain ⟨row, src, tag, _, _, _⟩ := Apps.expr_at store h (start := 69) (by decide)
  simp only [construct, tag, h.column (col := 70) (rhs := k 9) (by decide), total,
    Core.Primitive.Literal.expr] at src
  have bound := reads.natBound (h.request (bus := 102) (message := [c 69]) (by decide)) src
  obtain ⟨template, rank, address, stored, support⟩ :=
    reads.natSlot (h.request (bus := 248) (message := [c 59, c 78, k 0, c 84]) (by decide))
  unfold InferMeaning
  rw [ty, Arrays.readLevels, nil]
  change InferAt _ _ _ _ _ (term B.names id (readExpr _ _ _)) _
  rw [src]
  exact .nat _ _ _ rank template address stored support bound

theorem string_of_live (store : Store key params pvs heights traces events (Arrays.withLevels d traces))
    (h : Active params events string r) (reads : Reads events d traces (v 59) (v 78) (v 56) B) :
    InferMeaning B d traces (v 66) (v 69) (v 108) := by
  have ty := const_at (B := B) store h (start := 108) (slot := 84) (us := 117)
    (by decide) (by decide) (by decide) (by decide)
  have arr := levelView store h (start := 117) (by decide)
  have nil := (arr.cases.resolve_right (by
    rintro ⟨tag, _⟩
    have off : v 118 = 0 := h.poly (e := c 118) (by decide)
    change v 118 = 1 at tag
    rw [off] at tag
    exact (by decide : (0 : F) ≠ 1) tag)).2
  obtain ⟨row, src, tag, _, _, _⟩ := Apps.expr_at store h (start := 69) (by decide)
  simp only [construct, tag, h.column (col := 70) (rhs := k 10) (by decide), total] at src
  obtain ⟨template, rank, address, stored, support⟩ :=
    reads.stringSlot (h.request (bus := 248) (message := [c 59, c 78, k 1, c 84]) (by decide))
  unfold InferMeaning
  rw [ty, Arrays.readLevels, nil]
  change InferAt _ _ _ _ _ (term B.names id (readExpr _ _ _)) _
  rw [src]
  exact .string _ _ _ rank template address stored support

end VLean.K.Nested.Infer
