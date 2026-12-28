import Proof.K.Nested.Compare.Scalar

/-! `NpCmp`, `NpTele` and `NpCmpAt`. The two mutual relations descend on the
height field of their requests, which each recursive request range-checks
below the row's own. -/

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

/-- The meaning of `NpCmp(K, b, h, fuel, depth, x, y)`. -/
abbrev CmpMeaning (B : Bundle) (d : Decoders) (traces : List (Option Trace))
    (fuel depth x y : F) : Prop :=
  CompareDerivation B.stage B.params B.view fuel.val depth.val (readTerm B.names d traces x)
    (readTerm B.names d traces y)

/-- The meaning of `NpTele(K, b, h, fuel, depth, fvs, a, x, a', y)`. -/
abbrev TeleMeaning (B : Bundle) (d : Decoders) (traces : List (Option Trace))
    (fuel depth fvs a x a' y : F) : Prop :=
  TelescopeComparison B.stage B.params B.view fuel.val depth.val (readTerms B.names d traces fvs)
    (readTerm B.names d traces a) (readTerm B.names d traces x) (readTerm B.names d traces a')
    (readTerm B.names d traces y)

/-- The meaning of `NpCmpAt(K, b, depth, x, y)`. -/
abbrev AtMeaning (B : Bundle) (d : Decoders) (traces : List (Option Trace)) (depth x y : F) : Prop :=
  CompareAt B.stage B.params B.view depth.val (readTerm B.names d traces x)
    (readTerm B.names d traces y)

/-- Both recursive relations at every request of height below `height`. -/
structure Below (events : List Event) (B : Bundle) (d : Decoders) (traces : List (Option Trace))
    (block first b : F) (height : Nat) : Prop where
  cmp : ∀ {h fuel depth x y}, h.val < height →
    UnitRequest events 263 [block, first, b, h, fuel, depth, x, y] → CmpMeaning B d traces fuel depth x y
  tele : ∀ {h fuel depth fvs a x a' y}, h.val < height →
    UnitRequest events 264 [block, first, b, h, fuel, depth, fvs, a, x, a', y] →
    TeleMeaning B d traces fuel depth fvs a x a' y

/-- The terminal guard of `TelescopeComparison.last`. -/
private theorem terminal_pi {x y : ConLeche.Expr} :
    ((∀ a b, x ≠ .forallE a b) ∨ ∀ a b, y ≠ .forallE a b) →
    (match x, y with | .forallE _ _, .forallE _ _ => false | _, _ => true) = true := by
  intro one
  split
  · rcases one with one | one <;> exact absurd rfl (one _ _)
  · rfl

section Members

variable (set : Setting key params pvs heights traces events d)
include set

private theorem cmpPi_of_live (live : Active params events cmpPi r)
    (below : Below events B d traces (v 77) (v 105) (v 74) (v 111).val) :
    CmpMeaning B d traces (v 108) (v 102) (v 124) (v 133) := by
  have smaller := below_at live (parent := 111) (child := 114) (lo := 144) (by decide) (by decide) (by decide)
  have rest := below.tele smaller (live.request (bus := 264) (message := [c 77, c 105, c 74, c 114,
    .add (k (-1)) (c 108), c 102, c 117, c 56, c 84, c 65, c 93]) (by decide))
  have left := pi_at set live (start := 124) (x := 56) (y := 84) (by decide) (by decide)
  have right := pi_at set live (start := 133) (x := 65) (y := 93) (by decide) (by decide)
  have nil := Judgment.Stuck.array_nil live set.store (start := 117) (by decide)
    (live.poly (e := c 118) (by decide))
  simp only [TeleMeaning, total, readTerms, nil, List.map_nil] at rest
  rw [CmpMeaning, pred_at live (n := 108) (lo := 142) (by decide)]
  simp only [readTerm, left, right, term]
  exact .pi rest

private theorem teleNext_of_live (live : Active params events teleNext r)
    (below : Below events B d traces (v 77) (v 105) (v 74) (v 134).val) :
    TeleMeaning B d traces (v 108) (v 102) (v 120) (v 56) (v 193) (v 65) (v 202) := by
  have domain := below.cmp
    (below_at live (parent := 134) (child := 137) (lo := 215) (by decide) (by decide) (by decide))
    (live.request (bus := 263) (message := [c 77, c 105, c 74, c 137, c 108, c 102, c 143, c 166]) (by decide))
  have rest := below.tele
    (below_at live (parent := 134) (child := 140) (lo := 213) (by decide) (by decide) (by decide))
    (live.request (bus := 264) (message := [c 77, c 105, c 74, c 140, .add (k (-1)) (c 108),
      .add (k 1) (c 102), c 127, c 175, c 84, c 184, c 93]) (by decide))
  have left := instList set B.names (live.request (bus := 166) (message := [c 56, c 120, k 0, c 143]) (by decide))
  have opened := instList set B.names (live.request (bus := 166) (message := [c 65, c 120, k 0, c 166]) (by decide))
  have fvs := opened_at set B.names live (nil := 152) (single := 159) (fv := 111) (depth := 102)
    (opened := 166) (fvs := 120) (out := 127) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have lhs := pi_at set live (start := 193) (x := 175) (y := 84) (by decide) (by decide)
  have rhs := pi_at set live (start := 202) (x := 184) (y := 93) (by decide) (by decide)
  have depth := valAddOne (live.natBound (col := 102) (by decide))
  have fuel := pred_at live (n := 108) (lo := 211) (by decide)
  simp only [CmpMeaning, TeleMeaning, total] at domain rest left opened
  rw [left, opened, fuel] at domain
  rw [fvs, opened, depth] at rest
  rw [TeleMeaning, fuel]
  simp only [readTerm, lhs, rhs, term] at domain rest ⊢
  exact .next domain rest

private theorem teleLast_of_live (live : Active params events teleLast r)
    (below : Below events B d traces (v 77) (v 87) (v 74) (v 116).val) :
    TeleMeaning B d traces (v 90) (v 84) (v 102) (v 56) (v 175) (v 65) (v 184) := by
  have domain := below.cmp
    (below_at live (parent := 116) (child := 122) (lo := 195) (by decide) (by decide) (by decide))
    (live.request (bus := 263) (message := [c 77, c 87, c 74, c 122, c 90, c 84, c 125, c 148]) (by decide))
  have body := below.cmp
    (below_at live (parent := 116) (child := 119) (lo := 193) (by decide) (by decide) (by decide))
    (live.request (bus := 263) (message := [c 77, c 87, c 74, c 119, c 90, .add (k 1) (c 84), c 157, c 166]) (by decide))
  have left := instList set B.names (live.request (bus := 166) (message := [c 56, c 102, k 0, c 125]) (by decide))
  have opened := instList set B.names (live.request (bus := 166) (message := [c 65, c 102, k 0, c 148]) (by decide))
  have ox := instList set B.names (live.request (bus := 166) (message := [c 175, c 109, k 0, c 157]) (by decide))
  have oy := instList set B.names (live.request (bus := 166) (message := [c 184, c 109, k 0, c 166]) (by decide))
  have fvs := opened_at set B.names live (nil := 134) (single := 141) (fv := 93) (depth := 84)
    (opened := 148) (fvs := 102) (out := 109) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have depth := valAddOne (live.natBound (col := 84) (by decide))
  have terminal := terminal_pi ((notBoth_at live (tag := 6) (x := 176) (y := 185) (lo := 197)
      (by decide)).imp (not_forall set B.names live (start := 175) (by decide))
    (not_forall set B.names live (start := 184) (by decide)))
  simp only [CmpMeaning, total] at domain body left opened ox oy
  rw [left, opened] at domain
  rw [ox, oy, fvs, opened, depth] at body
  exact .last domain terminal body

end Members

/-- Unit `NpCmp` and `NpTele` lookups, by strong induction on their heights. -/
theorem npCmp_npTele_of_request (set : Setting key params pvs heights traces events d)
    (checked : checkInventory key = true) {block first b : F}
    (reads : Reads events d traces block first b B) (height : Nat) :
    Below events B d traces block first b height := by
  have routing := checked
  simp only [checkInventory, buses, List.all_cons, List.all_nil, Bool.and_eq_true] at routing
  obtain ⟨cmp, tele, _⟩ := routing
  induction height using Nat.strong_induction_on with
  | ind height ih =>
    constructor
    · intro h fuel depth x y small sent
      obtain ⟨m, among, r, live, message⟩ :=
        provider_of_request set.store.batch cmp (by decide : 263 ≠ 2) sent
      simp only [cmpMembers, List.mem_cons, List.not_mem_nil, or_false] at among
      rcases among with rfl | rfl
      all_goals
        change [_, _, _, _, _, _, _, _] = [block, first, b, h, fuel, depth, x, y] at message
        simp only [total, List.cons.injEq, and_true] at message
        obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := message
      · exact .scalar _ _ (npScalar_of_request set checked reads
          (live.request (bus := 265) (message := [c 25, c 35, c 22, c 44, c 47, c 56]) (by decide)))
      · exact cmpPi_of_live set live (ih _ small)
    · intro h fuel depth fvs a x a' y small sent
      obtain ⟨m, among, r, live, message⟩ :=
        provider_of_request set.store.batch tele (by decide : 264 ≠ 2) sent
      simp only [teleMembers, List.mem_cons, List.not_mem_nil, or_false] at among
      rcases among with rfl | rfl
      all_goals
        change [_, _, _, _, _, _, _, _, _, _, _] =
          [block, first, b, h, fuel, depth, fvs, a, x, a', y] at message
        simp only [total, List.cons.injEq, and_true] at message
        obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := message
      · exact teleNext_of_live set live (ih _ small)
      · exact teleLast_of_live set live (ih _ small)

theorem npCmp_of_request (set : Setting key params pvs heights traces events d)
    (checked : checkInventory key = true) {block first b h fuel depth x y : F}
    (reads : Reads events d traces block first b B)
    (sent : UnitRequest events 263 [block, first, b, h, fuel, depth, x, y]) :
    CmpMeaning B d traces fuel depth x y :=
  (npCmp_npTele_of_request set checked reads (h.val + 1)).cmp (Nat.lt_succ_self _) sent

theorem npTele_of_request (set : Setting key params pvs heights traces events d)
    (checked : checkInventory key = true) {block first b h fuel depth fvs a x a' y : F}
    (reads : Reads events d traces block first b B)
    (sent : UnitRequest events 264 [block, first, b, h, fuel, depth, fvs, a, x, a', y]) :
    TeleMeaning B d traces fuel depth fvs a x a' y :=
  (npCmp_npTele_of_request set checked reads (h.val + 1)).tele (Nat.lt_succ_self _) sent

/-- A unit `NpCmpAt(K, b, depth, x, y)` lookup. -/
theorem npCmpAt_of_request (set : Setting key params pvs heights traces events d)
    (checked : checkInventory key = true) {block first b depth x y : F}
    (reads : Reads events d traces block first b B)
    (sent : UnitRequest events 267 [block, first, b, depth, x, y]) : AtMeaning B d traces depth x y := by
  have routing := checked
  simp only [checkInventory, buses, List.all_cons, List.all_nil, Bool.and_eq_true] at routing
  obtain ⟨_, _, _, _, atBus, _⟩ := routing
  obtain ⟨m, among, r, live, message⟩ :=
    provider_of_request set.store.batch atBus (by decide : 267 ≠ 2) sent
  obtain rfl := List.mem_singleton.mp among
  change [_, _, _, _, _, _] = [block, first, b, depth, x, y] at message
  simp only [total, List.cons.injEq, and_true] at message
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := message
  exact ⟨_, limited_at live (n := 33) (lo := 57) (by decide) (by decide),
    npCmp_of_request set checked reads (live.request (bus := 263)
      (message := [c 20, c 30, c 17, c 36, c 33, c 27, c 39, c 48]) (by decide))⟩

end VLean.K.Nested.Compare
