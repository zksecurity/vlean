import Proof.K.Nested.Compare.Derivation

/-! `NpLamTele` and `NpStream`. The innermost bodies of a `λ` telescope are
typed by an `NpInfer` request of the `infer` family. Its meaning is a
premise, used only at heights below the row that makes the request. The
inference rules read `NpCmpAt` but neither relation of this file. -/

set_option autoImplicit false
namespace VLean.K.Nested.Compare
open Swirl Expressions CoreSoundness
open Core.Families.Nested.PublicCheck
open Judgment.Normal (Active provider_of_request)
open Shift (readTerm readTerms)

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders} {B : Bundle} {r : Frame}

local notation "v" => cell r.cur

/-- The unit `NpInfer` lookups of height below `height` have their meaning. -/
def InferBelow (events : List Event) (B : Bundle) (d : Decoders) (traces : List (Option Trace))
    (block first b : F) (height : Nat) : Prop :=
  ∀ {h depth e ty : F}, h.val < height → UnitRequest events 253 [block, first, b, h, depth, e, ty] →
    InferAt B.source B.stage B.params B.view depth.val (readTerm B.names d traces e)
      (readTerm B.names d traces ty)

theorem InferBelow.mono {block first b : F} {low high : Nat} (le : low ≤ high)
    (infer : InferBelow events B d traces block first b high) :
    InferBelow events B d traces block first b low :=
  fun small => infer (small.trans_le le)

/-- The meaning of `NpLamTele(K, b, h, n, depth, fvs, t₁, x, t₂, y)`. -/
abbrev LamMeaning (B : Bundle) (d : Decoders) (traces : List (Option Trace))
    (n depth fvs t₁ x t₂ y : F) : Prop :=
  LambdaTeleAt B.source B.stage B.params B.view n.val depth.val (readTerms B.names d traces fvs)
    (readTerm B.names d traces t₁) (readTerm B.names d traces x) (readTerm B.names d traces t₂)
    (readTerm B.names d traces y)

/-- The meaning of `NpStream(K, b, h, depth, x, y)`. -/
abbrev StreamMeaning (B : Bundle) (d : Decoders) (traces : List (Option Trace)) (depth x y : F) :
    Prop :=
  StreamCompareAt B.source B.stage B.params B.view depth.val (readTerm B.names d traces x)
    (readTerm B.names d traces y)

/-- The terminal guard of `LambdaTeleAt.stop`. -/
private theorem terminal_lam {x y : ConLeche.Expr} :
    ((∀ a b, x ≠ .lam a b) ∨ ∀ a b, y ≠ .lam a b) →
    (match x, y with | .lam _ _, .lam _ _ => false | _, _ => true) = true := by
  intro one
  split
  · rcases one with one | one <;> exact absurd rfl (one _ _)
  · rfl

section Members

variable (set : Setting key params pvs heights traces events d) (checked : checkInventory key = true)
include set checked

private theorem lamPeel_of_live (live : Active params events lamPeel r)
    (reads : Reads events d traces (v 77) (v 105) (v 74) B)
    (rest : LamMeaning B d traces (-1 + v 146) (1 + v 102) (v 124) (v 56) (v 84) (v 65) (v 93)) :
    LamMeaning B d traces (v 146) (v 102) (v 117) (v 172) (v 190) (v 181) (v 199) := by
  have domain := npCmpAt_of_request set checked reads
    (live.request (bus := 267) (message := [c 77, c 105, c 74, c 102, c 137, c 163]) (by decide))
  have left := instList set B.names (live.request (bus := 166) (message := [c 172, c 117, k 0, c 137]) (by decide))
  have opened := instList set B.names (live.request (bus := 166) (message := [c 181, c 117, k 0, c 163]) (by decide))
  have fvs := opened_at set B.names live (nil := 149) (single := 156) (fv := 108) (depth := 102)
    (opened := 163) (fvs := 117) (out := 124) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have lhs := lam_at set live (start := 190) (x := 56) (y := 84) (by decide) (by decide)
  have rhs := lam_at set live (start := 199) (x := 65) (y := 93) (by decide) (by decide)
  have depth := valAddOne (live.natBound (col := 102) (by decide))
  have count := pred_at live (n := 146) (lo := 208) (by decide)
  simp only [AtMeaning, total] at domain left opened
  rw [left, opened] at domain
  rw [LamMeaning, fvs, opened, depth] at rest
  rw [LamMeaning, count]
  simp only [readTerm, lhs, rhs, term] at domain rest ⊢
  exact .peel domain rest

private theorem lamStop_of_live (live : Active params events lamStop r)
    (reads : Reads events d traces (v 59) (v 78) (v 56) B)
    (infer : InferBelow events B d traces (v 59) (v 78) (v 56) (v 104).val) :
    LamMeaning B d traces 0 (v 75) (v 90) (v 142) (v 169) (v 151) (v 178) := by
  have domain := npCmpAt_of_request set checked reads
    (live.request (bus := 267) (message := [c 59, c 78, c 56, c 75, c 110, c 133]) (by decide))
  have typed := infer
    (below_at live (parent := 104) (child := 107) (lo := 187) (by decide) (by decide) (by decide))
    (live.request (bus := 253) (message := [c 59, c 78, c 56, c 107, .add (k 1) (c 75), c 66, c 160]) (by decide))
  have left := instList set B.names (live.request (bus := 166) (message := [c 142, c 90, k 0, c 110]) (by decide))
  have opened := instList set B.names (live.request (bus := 166) (message := [c 151, c 90, k 0, c 133]) (by decide))
  have bx := instList set B.names (live.request (bus := 166) (message := [c 169, c 97, k 0, c 66]) (by decide))
  have byy := instList set B.names (live.request (bus := 166) (message := [c 178, c 97, k 0, c 66]) (by decide))
  have fvs := opened_at set B.names live (nil := 119) (single := 126) (fv := 81) (depth := 75)
    (opened := 133) (fvs := 90) (out := 97) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have depth := valAddOne (live.natBound (col := 75) (by decide))
  have terminal := terminal_lam ((notBoth_at live (tag := 5) (x := 170) (y := 179) (lo := 189)
      (by decide)).imp (not_lam set B.names live (start := 169) (by decide))
    (not_lam set B.names live (start := 178) (by decide)))
  simp only [AtMeaning, total] at domain typed left opened bx byy
  rw [left, opened] at domain
  rw [fvs, opened] at bx byy
  rw [bx, depth] at typed
  exact .stop domain terminal (bx.symm.trans byy) ⟨_, typed⟩

/-- A unit `NpLamTele(K, b, h, n, depth, fvs, t₁, x, t₂, y)` lookup. -/
theorem npLamTele_of_request {block first b h n depth fvs t₁ x t₂ y : F}
    (reads : Reads events d traces block first b B)
    (infer : InferBelow events B d traces block first b h.val)
    (sent : UnitRequest events 269 [block, first, b, h, n, depth, fvs, t₁, x, t₂, y]) :
    LamMeaning B d traces n depth fvs t₁ x t₂ y := by
  have routing := checked
  simp only [checkInventory, buses, List.all_cons, List.all_nil, Bool.and_eq_true] at routing
  obtain ⟨_, _, _, _, _, _, lam, _⟩ := routing
  induction rank : h.val using Nat.strong_induction_on generalizing h n depth fvs t₁ x t₂ y with
  | ind _ ih =>
    obtain ⟨m, among, r, live, message⟩ :=
      provider_of_request set.store.batch lam (by decide : 269 ≠ 2) sent
    simp only [lamMembers, List.mem_cons, List.not_mem_nil, or_false] at among
    rcases among with rfl | rfl
    all_goals
      change [_, _, _, _, _, _, _, _, _, _, _] =
        [block, first, b, h, n, depth, fvs, t₁, x, t₂, y] at message
      simp only [total, List.cons.injEq, and_true] at message
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := message
    · have smaller := below_at live (parent := 131) (child := 134) (lo := 210)
        (by decide) (by decide) (by decide)
      exact lamPeel_of_live set checked live reads (ih _ (rank ▸ smaller) (infer.mono smaller.le)
        (live.request (bus := 269) (message := [c 77, c 105, c 74, c 134, .add (k (-1)) (c 146),
          .add (k 1) (c 102), c 124, c 56, c 84, c 65, c 93]) (by decide)) rfl)
    · exact lamStop_of_live set checked live reads infer

/-- A unit `NpStream(K, b, h, depth, x, y)` lookup. -/
theorem npStream_of_request {block first b h depth x y : F}
    (reads : Reads events d traces block first b B)
    (infer : InferBelow events B d traces block first b h.val)
    (sent : UnitRequest events 268 [block, first, b, h, depth, x, y]) : StreamMeaning B d traces depth x y := by
  have routing := checked
  simp only [checkInventory, buses, List.all_cons, List.all_nil, Bool.and_eq_true] at routing
  obtain ⟨_, _, _, _, _, stream, _⟩ := routing
  obtain ⟨m, among, r, live, message⟩ :=
    provider_of_request set.store.batch stream (by decide : 268 ≠ 2) sent
  simp only [streamMembers, List.mem_cons, List.not_mem_nil, or_false] at among
  rcases among with rfl | rfl
  all_goals
    change [_, _, _, _, _, _, _] = [block, first, b, h, depth, x, y] at message
    simp only [total, List.cons.injEq, and_true] at message
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := message
  · exact .inl (npCmpAt_of_request set checked reads
      (live.request (bus := 267) (message := [c 59, c 69, c 56, c 66, c 75, c 84]) (by decide)))
  · have smaller := below_at live (parent := 72) (child := 75) (lo := 142)
      (by decide) (by decide) (by decide)
    have tele := npLamTele_of_request set checked reads (infer.mono smaller.le)
      (live.request (bus := 269) (message := [c 59, c 69, c 56, c 75, c 78, c 66, c 81, c 88, c 115,
        c 97, c 133]) (by decide))
    have nil := Judgment.Stuck.array_nil live set.store (start := 81) (by decide)
      (live.poly (e := c 82) (by decide))
    have left := lam_at set live (start := 106) (x := 88) (y := 115) (by decide) (by decide)
    have right := lam_at set live (start := 124) (x := 97) (y := 133) (by decide) (by decide)
    simp only [LamMeaning, readTerms, total, nil, List.map_nil] at tele
    refine .inr ⟨_, _, _, _, _, limited_at live (n := 78) (lo := 144) (by decide) (by decide),
      ?_, ?_, tele⟩
    · simp only [readTerm, left, term]
    · simp only [readTerm, right, term]

end Members

end VLean.K.Nested.Compare
