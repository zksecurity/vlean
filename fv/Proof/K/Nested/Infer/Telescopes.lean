import Proof.K.Nested.Infer.Premises

set_option autoImplicit false
namespace VLean.K.Nested.Infer
open Swirl Expressions
open Core.Families.Nested.PublicCheck
open Judgment.Application (Store)
open Judgment.Normal (Active)

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders} {B : Bundle} {r : Frame}

local notation "v" => cell r.cur

private theorem readA_length {xs : F} :
    (readA B d traces xs).length = (Arrays.Kind.expr.read traces xs).length := by
  simp [readA, Shift.readTerms, Arrays.readArray]

theorem lams_nil_of_live (store : Store key params pvs heights traces events (Arrays.withLevels d traces))
    (checks : HelperChecks key) (h : Active params events lamsNil r)
    (below : InferBelow events B d traces (v 59) (v 85) (v 56) (v 88)) :
    LamsMeaning B d traces (v 66) (v 115) (v 76) (v 69) (v 94) (v 106) := by
  have arr := arrayView store h (start := 69) (by decide)
  have past := le_at h (left := c 73) (right := c 94) (lo := 124) arr.bound (by decide)
  have empty : (readA B d traces (v 69)).drop (v 94).val = [] :=
    List.drop_eq_nil_of_le (by rw [readA_length, arr.length]; exact past)
  have inst := instList (B := B) store checks
    (h.request (bus := 166) (message := [c 76, c 115, k 0, c 97]) (by decide))
  have leaf := below (h := v 91) (below_at h (lo := 122) (parent := 88) (by decide) (by decide) (by decide))
    (h.request (bus := 253) (message := [c 59, c 85, c 56, c 91, c 66, c 97, c 106]) (by decide))
  simp only [total] at inst
  simp only [InferMeaning, total] at leaf
  rw [inst] at leaf
  unfold LamsMeaning
  rw [empty]
  exact .nil _ _ _ _ leaf

theorem lams_cons_of_live (store : Store key params pvs heights traces events (Arrays.withLevels d traces))
    (checks : HelperChecks key) (h : Active params events lamsCons r)
    (reads : Reads events d traces (v 20) (v 64) (v 17) B)
    (infer : InferBelow events B d traces (v 20) (v 64) (v 17) (v 67))
    (below : LamsBelow events B d traces (v 20) (v 64) (v 17) (v 67)) :
    LamsMeaning B d traces (v 36) (v 142) (v 55) (v 48) (v 79) (v 133) := by
  have src := lam_at B.names store h (start := 55) (dom := 99) (body := 27)
    (by decide) (by decide) (by decide) (by decide)
  have sortShape := sort_at B.names store h (start := 115) (by decide) (by decide)
  have fresh := Tele.fvar_at B.names store h (start := 149) (index := c 36) (type := 39)
    (by decide) (by decide) (by decide) (by decide)
  have next := Tele.cons_terms_at B.names store (Judgment.Stuck.readsConcat store checks.concat) h
    (nil := 89) (single := 108) (head := 149) (tail := 142) (out := 82)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have code := (bundle_at h (b := 17) (ps := 96) (low := 160) (high := 161) (lo := 162)
    (by decide) (by intro z hz; exact List.mem_append_right _ hz)
    (by intro s hs; exact List.mem_append_right _ hs)).1
  have inst := instList (B := B) store checks
    (h.request (bus := 166) (message := [c 99, c 142, k 0, c 39]) (by decide))
  have domains := drop_cons store checks.get B.names
    (h.request (bus := 8) (message := [c 48, c 79, c 39]) (by decide))
  have dom := infer (h := v 70) (below_at h (lo := 168) (parent := 67) (by decide) (by decide) (by decide))
    (h.request (bus := 253) (message := [c 20, c 64, c 17, c 70, c 36, c 39, c 124]) (by decide))
  have norm := head_at reads code
    (h.request (bus := 257)
      (message := [c 20, c 64, .add (c 17) (.mul (c 96) (k (-1))), c 96, c 73, c 124, c 115]) (by decide))
  have rest := below (h := v 76) (below_at h (lo := 158) (parent := 67) (by decide) (by decide) (by decide))
    (h.request (bus := 419) (message :=
      [c 20, c 64, c 17, c 76, .add (k 1) (c 36), c 82, c 27, c 48, .add (k 1) (c 79), c 133]) (by decide))
  simp only [total] at norm next fresh domains inst
  simp only [LamsMeaning, total, valAddOne (h.natBound (col := 36) (by decide)),
    valAddOne (h.natBound (col := 79) (by decide))] at rest
  change readA B d traces (v 82) = _ at next
  change readE B d traces (v 115) = _ at sortShape
  change readE B d traces (v 55) = _ at src
  change (readA B d traces (v 48)).drop (v 79).val = _ at domains
  rw [next, fresh] at rest
  rw [sortShape] at norm
  unfold LamsMeaning
  rw [src, domains]
  exact .cons _ _ _ _ _ _ _ _ _ inst.symm dom norm rest

theorem lams_of_live (store : Store key params pvs heights traces events (Arrays.withLevels d traces))
    (h : Active params events lams r) (reads : Reads events d traces (v 59) (v 85) (v 56) B)
    (below : LamsBelow events B d traces (v 59) (v 85) (v 56) (v 88)) :
    InferMeaning B d traces (v 66) (v 76) (v 103) := by
  have empty := Judgment.Stuck.array_nil h store (start := 112) (by decide)
    (h.poly (e := c 113) (by decide))
  have emptyTerms : readA B d traces (v 112) = [] :=
    congrArg (List.map (CoreSoundness.term B.names id)) empty
  have openLams := below (h := v 91) (below_at h (lo := 119) (parent := 88) (by decide) (by decide) (by decide))
    (h.request (bus := 419) (message := [c 59, c 85, c 56, c 91, c 66, c 112, c 76, c 69, k 0, c 94]) (by decide))
  have closed := reads.close
    (h.request (bus := 172) (message := [c 69, k 0, c 66, c 94, c 103]) (by decide))
  simp only [LamsMeaning, total, show (0 : F).val = 0 by rfl, List.drop_zero, emptyTerms] at openLams
  simp only [total, show (0 : F).val = 0 by rfl, List.drop_zero, closeAt_tele] at closed
  unfold InferMeaning
  change readE B d traces (v 103) = _ at closed
  rw [closed]
  exact inferLams openLams

theorem spine_nil_of_live (store : Store key params pvs heights traces events (Arrays.withLevels d traces))
    (h : Active params events spineNil r) :
    SpineMeaning B d traces (v 73) (v 85) (v 56) (v 82) := by
  have arr := arrayView store h (start := 56) (by decide)
  have past := le_at h (left := c 60) (right := c 82) (lo := 94) arr.bound (by decide)
  have empty : (readA B d traces (v 56)).drop (v 82).val = [] :=
    List.drop_eq_nil_of_le (by rw [readA_length, arr.length]; exact past)
  unfold SpineMeaning
  rw [empty]
  exact .nil _

theorem spine_cons_of_live (store : Store key params pvs heights traces events (Arrays.withLevels d traces))
    (checks : HelperChecks key) (h : Active params events spineCons r)
    (reads : Reads events d traces (v 75) (v 103) (v 72) B)
    (infer : InferBelow events B d traces (v 75) (v 103) (v 72) (v 106))
    (below : SpineBelow events B d traces (v 75) (v 103) (v 72) (v 106)) :
    SpineMeaning B d traces (v 91) (v 136) (v 65) (v 115) := by
  have src := forall_at B.names store h (start := 136) (dom := 94) (body := 82)
    (by decide) (by decide) (by decide) (by decide)
  have args := drop_cons store checks.get B.names
    (h.request (bus := 8) (message := [c 65, c 115, c 56]) (by decide))
  have arg := infer (h := v 109) (below_at h (lo := 145) (parent := 106) (by decide) (by decide) (by decide))
    (h.request (bus := 253) (message := [c 75, c 103, c 72, c 109, c 91, c 56, c 127]) (by decide))
  have agree := reads.compare
    (h.request (bus := 267) (message := [c 75, c 103, c 72, c 91, c 127, c 94]) (by decide))
  have inst := instOne (B := B) store checks
    (h.request (bus := 165) (message := [c 82, c 56, k 0, c 118]) (by decide))
  have rest := below (h := v 112) (below_at h (lo := 147) (parent := 106) (by decide) (by decide) (by decide))
    (h.request (bus := 254) (message := [c 75, c 103, c 72, c 112, c 91, c 118, c 65, .add (k 1) (c 115)])
      (by decide))
  simp only [total] at inst args
  simp only [SpineMeaning, total, valAddOne (h.natBound (col := 115) (by decide))] at rest
  rw [inst] at rest
  unfold SpineMeaning
  change readE B d traces (v 136) = _ at src
  change (readA B d traces (v 65)).drop (v 115).val = _ at args
  rw [src, args]
  exact .cons _ _ _ _ _ arg agree rest

end VLean.K.Nested.Infer
