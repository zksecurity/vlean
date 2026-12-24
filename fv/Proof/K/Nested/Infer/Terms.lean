import Proof.K.Nested.Infer.Premises

set_option autoImplicit false
namespace VLean.K.Nested.Infer
open Swirl Expressions CoreSoundness
open Core.Families.Nested.PublicCheck
open Judgment.Application (Store)
open Judgment.Normal (Active)

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders} {B : Bundle} {r : Frame}

local notation "v" => cell r.cur

theorem app_of_live (store : Store key params pvs heights traces events (Arrays.withLevels d traces))
    (checks : HelperChecks key) (h : Active params events app r)
    (reads : Reads events d traces (v 29) (v 75) (v 26) B)
    (below : InferBelow events B d traces (v 29) (v 75) (v 26) (v 78)) :
    InferMeaning B d traces (v 45) (v 57) (v 120) := by
  obtain ⟨row, src, tag, fst, snd, _⟩ := Apps.expr_at store h (start := 57) (by decide)
  have shape : readE B d traces (v 57) = .app (readE B d traces (v 66)) (readE B d traces (v 17)) := by
    simp only [readE, Shift.readTerm, src, construct, tag, fst, snd,
      h.column (col := 58) (rhs := k 4) (by decide), h.column (col := 59) (rhs := c 66) (by decide),
      h.column (col := 60) (rhs := c 17) (by decide), total]
    rfl
  have piShape := forall_at B.names store h (start := 90) (dom := 48) (body := 36)
    (by decide) (by decide) (by decide) (by decide)
  have code := (bundle_at h (b := 26) (ps := 99) (low := 129) (high := 130) (lo := 131)
    (by decide) (by intro z hz; exact List.mem_append_right _ hz)
    (by intro s hs; exact List.mem_append_right _ hs)).1
  have fn := below (h := v 84) (below_at h (lo := 137) (parent := 78) (by decide) (by decide) (by decide))
    (h.request (bus := 253) (message := [c 29, c 75, c 26, c 84, c 45, c 66, c 111]) (by decide))
  have norm := head_at reads code
    (h.request (bus := 257)
      (message := [c 29, c 75, .add (c 26) (.mul (c 99) (k (-1))), c 99, c 87, c 111, c 90]) (by decide))
  have arg := below (h := v 81) (below_at h (lo := 141) (parent := 78) (by decide) (by decide) (by decide))
    (h.request (bus := 253) (message := [c 29, c 75, c 26, c 81, c 45, c 17, c 102]) (by decide))
  have agree := reads.compare
    (h.request (bus := 267) (message := [c 29, c 75, c 26, c 45, c 102, c 48]) (by decide))
  have inst := instOne (B := B) store checks
    (h.request (bus := 165) (message := [c 36, c 17, k 0, c 120]) (by decide))
  simp only [total] at norm inst
  change readE B d traces (v 90) = _ at piShape
  rw [piShape] at norm
  unfold InferMeaning
  rw [shape, inst]
  exact .app _ _ _ _ _ _ _ fn norm arg agree

theorem pi_of_live (store : Store key params pvs heights traces events (Arrays.withLevels d traces))
    (checks : HelperChecks key) (h : Active params events pi r)
    (reads : Reads events d traces (v 25) (v 62) (v 22) B)
    (below : InferBelow events B d traces (v 25) (v 62) (v 22) (v 65)) :
    InferMeaning B d traces (v 41) (v 53) (v 135) := by
  have src := forall_at B.names store h (start := 53) (dom := 44) (body := 32)
    (by decide) (by decide) (by decide) (by decide)
  have firstSort := sort_at B.names store h (start := 99) (by decide) (by decide)
  have lastSort := sort_at B.names store h (start := 108) (by decide) (by decide)
  have resultSort := sort_at B.names store h (start := 135) (by decide) (by decide)
  have imax := LevelMax.record store.batch checks.levels
    (h.request (bus := 4) (message := (List.range' 80 7).map c) (by decide))
  have imaxShape := (imax.shape.isIMax (h.column (col := 81) (rhs := k 4) (by decide))).2.2
  have fresh := Tele.fvar_at B.names store h (start := 158) (index := c 41) (type := 44)
    (by decide) (by decide) (by decide) (by decide)
  have code := (bundle_at h (b := 22) (ps := 96) (low := 167) (high := 168) (lo := 169)
    (by decide) (by intro z hz; exact List.mem_append_right _ hz)
    (by intro s hs; exact List.mem_append_right _ hs)).1
  have dom := below (h := v 68) (below_at h (lo := 175) (parent := 65) (by decide) (by decide) (by decide))
    (h.request (bus := 253) (message := [c 25, c 62, c 22, c 68, c 41, c 44, c 117]) (by decide))
  have dnorm := head_at reads code
    (h.request (bus := 257)
      (message := [c 25, c 62, .add (c 22) (.mul (c 96) (k (-1))), c 96, c 71, c 117, c 99]) (by decide))
  have inst := instOne (B := B) store checks
    (h.request (bus := 165) (message := [c 32, c 158, k 0, c 87]) (by decide))
  have range := below (h := v 74) (below_at h (lo := 179) (parent := 65) (by decide) (by decide) (by decide))
    (h.request (bus := 253) (message := [c 25, c 62, c 22, c 74, .add (k 1) (c 41), c 87, c 126]) (by decide))
  have rnorm := head_at reads code
    (h.request (bus := 257)
      (message := [c 25, c 62, .add (c 22) (.mul (c 96) (k (-1))), c 96, c 77, c 126, c 108]) (by decide))
  simp only [InferMeaning, valAddOne (h.natBound (col := 41) (by decide)), total] at range
  simp only [total] at inst fresh dnorm rnorm imaxShape
  change readE B d traces (v 158) = _ at fresh
  change readE B d traces (v 99) = _ at firstSort
  change readE B d traces (v 108) = _ at lastSort
  change readE B d traces (v 135) = _ at resultSort
  change readE B d traces (v 53) = _ at src
  rw [inst, fresh] at range
  rw [firstSort] at dnorm
  rw [lastSort] at rnorm
  unfold InferMeaning
  rw [src, resultSort,
    show v 137 = v 80 from h.column (col := 137) (rhs := c 80) (by decide), imaxShape,
    show v 82 = v 144 from h.column (col := 82) (rhs := c 144) (by decide), show v 83 = v 151 from h.column (col := 83) (rhs := c 151) (by decide)]
  rw [show v 101 = v 144 from h.column (col := 101) (rhs := c 144) (by decide)] at dnorm
  rw [show v 110 = v 151 from h.column (col := 110) (rhs := c 151) (by decide)] at rnorm
  exact .pi _ _ _ _ _ _ _ dom dnorm range rnorm

theorem lam_of_live (store : Store key params pvs heights traces events (Arrays.withLevels d traces))
    (checks : HelperChecks key) (h : Active params events lam r)
    (reads : Reads events d traces (v 59) (v 105) (v 56) B)
    (below : InferBelow events B d traces (v 59) (v 105) (v 56) (v 108)) :
    InferMeaning B d traces (v 84) (v 96) (v 159) := by
  have src := lam_at B.names store h (start := 96) (dom := 87) (body := 66)
    (by decide) (by decide) (by decide) (by decide)
  have ty := forall_at B.names store h (start := 159) (dom := 87) (body := 75)
    (by decide) (by decide) (by decide) (by decide)
  have sortShape := sort_at B.names store h (start := 132) (by decide) (by decide)
  have fresh := Tele.fvar_at B.names store h (start := 168) (index := c 84) (type := 87)
    (by decide) (by decide) (by decide) (by decide)
  have code := (bundle_at h (b := 56) (ps := 129) (low := 177) (high := 178) (lo := 179)
    (by decide) (by intro z hz; exact List.mem_append_right _ hz)
    (by intro s hs; exact List.mem_append_right _ hs)).1
  have dom := below (h := v 111) (below_at h (lo := 185) (parent := 108) (by decide) (by decide) (by decide))
    (h.request (bus := 253) (message := [c 59, c 105, c 56, c 111, c 84, c 87, c 150]) (by decide))
  have norm := head_at reads code
    (h.request (bus := 257)
      (message := [c 59, c 105, .add (c 56) (.mul (c 129) (k (-1))), c 129, c 114, c 150, c 132]) (by decide))
  have inst := instOne (B := B) store checks
    (h.request (bus := 165) (message := [c 66, c 168, k 0, c 120]) (by decide))
  have range := below (h := v 117) (below_at h (lo := 189) (parent := 108) (by decide) (by decide) (by decide))
    (h.request (bus := 253) (message := [c 59, c 105, c 56, c 117, .add (k 1) (c 84), c 120, c 141]) (by decide))
  have abs := reads.abs (h.request (bus := 170) (message := [c 141, c 84, k 0, c 75]) (by decide))
  simp only [InferMeaning, valAddOne (h.natBound (col := 84) (by decide)), total] at range
  simp only [total] at norm inst fresh abs
  change readE B d traces (v 168) = _ at fresh
  change readE B d traces (v 132) = _ at sortShape
  change readE B d traces (v 96) = _ at src
  change readE B d traces (v 159) = _ at ty
  rw [inst, fresh] at range
  rw [sortShape] at norm
  unfold InferMeaning
  rw [src, ty, abs]
  exact .lam _ _ _ _ _ _ dom norm range

theorem let_of_live (store : Store key params pvs heights traces events (Arrays.withLevels d traces))
    (checks : HelperChecks key) (h : Active params events letE r)
    (reads : Reads events d traces (v 59) (v 87) (v 56) B)
    (below : InferBelow events B d traces (v 59) (v 87) (v 56) (v 90)) :
    InferMeaning B d traces (v 75) (v 78) (v 153) := by
  obtain ⟨row, src, tag, fst, snd, third⟩ := Apps.expr_at store h (start := 78) (by decide)
  have shape : readE B d traces (v 78) =
      .letE (readE B d traces (v 126)) (readE B d traces (v 162)) (readE B d traces (v 66)) := by
    simp only [readE, Shift.readTerm, src, construct, tag, fst, snd, third,
      h.column (col := 79) (rhs := k 7) (by decide), h.column (col := 80) (rhs := c 126) (by decide),
      h.column (col := 81) (rhs := c 162) (by decide), h.column (col := 82) (rhs := c 66) (by decide), total]
    rfl
  have sortShape := sort_at B.names store h (start := 117) (by decide) (by decide)
  have code := (bundle_at h (b := 56) (ps := 114) (low := 171) (high := 172) (lo := 173)
    (by decide) (by intro z hz; exact List.mem_append_right _ hz)
    (by intro s hs; exact List.mem_append_right _ hs)).1
  have annot := below (h := v 96) (below_at h (lo := 179) (parent := 90) (by decide) (by decide) (by decide))
    (h.request (bus := 253) (message := [c 59, c 87, c 56, c 96, c 75, c 126, c 135]) (by decide))
  have norm := head_at reads code
    (h.request (bus := 257)
      (message := [c 59, c 87, .add (c 56) (.mul (c 114) (k (-1))), c 114, c 99, c 135, c 117]) (by decide))
  have value := below (h := v 102) (below_at h (lo := 183) (parent := 90) (by decide) (by decide) (by decide))
    (h.request (bus := 253) (message := [c 59, c 87, c 56, c 102, c 75, c 162, c 144]) (by decide))
  have agree := reads.compare
    (h.request (bus := 267) (message := [c 59, c 87, c 56, c 75, c 144, c 126]) (by decide))
  have inst := instOne (B := B) store checks
    (h.request (bus := 165) (message := [c 66, c 162, k 0, c 105]) (by decide))
  have body := below (h := v 93) (below_at h (lo := 185) (parent := 90) (by decide) (by decide) (by decide))
    (h.request (bus := 253) (message := [c 59, c 87, c 56, c 93, c 75, c 105, c 153]) (by decide))
  simp only [total] at norm inst
  change readE B d traces (v 117) = _ at sortShape
  simp only [InferMeaning, total] at body
  rw [sortShape] at norm
  rw [inst] at body
  unfold InferMeaning
  rw [shape]
  exact .letE _ _ _ _ _ _ _ _ annot norm value agree body

end VLean.K.Nested.Infer
