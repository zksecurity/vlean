import Proof.K.Nested.Apart.Premises

/-! NpDirect (bus 332) and NpApartInert (bus 333). -/

set_option autoImplicit false
namespace VLean.K.Nested.Apart
open Swirl Expressions CoreSoundness
open Core.Families.Nested.PublicCheck
open Judgment.Application (Store)
open Judgment.Normal (Active provider_of_request)
open LevelNorm (Member Split on eq need natural)
open Infer (Bundle Unit readE readA)
open Shift (readTerm)

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders} {B : Bundle} {H : Header} {digest : ConLeche.Literal → List F}
  {block first : F} {m : Member} {r : Frame}

local notation "v" => cell r.cur

theorem fvar_at (store : Store key params pvs heights traces events (Arrays.withLevels d traces))
    (live : Active params events m r) {start : Nat} (mem : Apps.exprRecord m.selector start ∈ m.reads)
    (tag : eq m.selector (start+1) (k 1) ∈ m.zeros) :
    readE B d traces (v start) =
      .fvar (v (start+2)).val (readE B d traces (v (start+3))) := by
  obtain ⟨row, value, ht, hx, hy, _⟩ := Apps.expr_at store live mem
  simp [readE, readTerm, value, construct, ht, hx, hy, live.column tag, total, term]

theorem const_at (store : Store key params pvs heights traces events (Arrays.withLevels d traces))
    (live : Active params events m r) {start : Nat} (mem : Apps.exprRecord m.selector start ∈ m.reads)
    (tag : eq m.selector (start+1) (k 3) ∈ m.zeros) :
    ∃ us, readE B d traces (v start) = .const (indexNames.constant (d.slot (v (start+2)))) us :=
  ⟨_, Replace.const_at store live mem tag⟩

theorem app_at (store : Store key params pvs heights traces events (Arrays.withLevels d traces))
    (live : Active params events m r) {start : Nat} (mem : Apps.exprRecord m.selector start ∈ m.reads)
    (tag : eq m.selector (start+1) (k 4) ∈ m.zeros) :
    readE B d traces (v start) =
      .app (readE B d traces (v (start+2))) (readE B d traces (v (start+3))) := by
  obtain ⟨row, value, ht, hx, hy, _⟩ := Apps.expr_at store live mem
  simp [readE, readTerm, value, construct, ht, hx, hy, live.column tag, total, term]

theorem differ {x y : F} (h : x + y * (-1) ≠ 0) : x ≠ y := by
  rintro rfl
  apply h
  grind

/-- Every NpDirect request denotes syntactic separation. -/
theorem npDirect_of_request
    (store : Store key params pvs heights traces events (Arrays.withLevels d traces))
    (checks : HelperChecks key) (inventory : checkDirect key = true)
    (slots : Function.Injective d.slot) {x y : F} (sent : Unit events 332 [x, y]) :
    DirectApart (readE B d traces x) (readE B d traces y) := by
  obtain ⟨m, among, r, live, payload⟩ :=
    provider_of_request store.batch inventory (by decide : 332 ≠ 2) sent
  simp only [directMembers, List.mem_cons, List.not_mem_nil, or_false] at among
  rcases among with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    change [_, _] = _ at payload
    simp only [total, List.cons.injEq, and_true] at payload
    obtain ⟨rfl, rfl⟩ := payload
  · have ne := differ (Replace.reject_of_live live (bit := 136)
      (value := .add (c 120) (.mul (c 129) (k (-1)))) (by decide))
    rw [fvar_at store live (start := 118) (by decide) (by decide),
      fvar_at store live (start := 127) (by decide) (by decide)]
    exact .fvars fun same => ne (Fin.ext same)
  · have ne := differ (Replace.reject_of_live live (bit := 136)
      (value := .add (c 120) (.mul (c 129) (k (-1)))) (by decide))
    obtain ⟨us, left⟩ := const_at (B := B) store live (start := 118) (by decide) (by decide)
    obtain ⟨vs, right⟩ := const_at (B := B) store live (start := 127) (by decide) (by decide)
    rw [left, right]
    exact .consts fun same => ne (slots (bundle_constants B same))
  · obtain ⟨vs, right⟩ := const_at (B := B) store live (start := 127) (by decide) (by decide)
    rw [fvar_at store live (start := 118) (by decide) (by decide), right]
    exact .fvarConst
  · obtain ⟨us, left⟩ := const_at (B := B) store live (start := 118) (by decide) (by decide)
    rw [left, fvar_at store live (start := 127) (by decide) (by decide)]
    exact .constFvar
  · rw [fvar_at store live (start := 118) (by decide) (by decide),
      app_at store live (start := 127) (by decide) (by decide)]
    exact .fvarApp
  · rw [app_at store live (start := 118) (by decide) (by decide),
      fvar_at store live (start := 127) (by decide) (by decide)]
    exact .appFvar
  · obtain ⟨us, left⟩ := const_at (B := B) store live (start := 118) (by decide) (by decide)
    rw [left, app_at store live (start := 127) (by decide) (by decide)]
    exact .constApp
  · obtain ⟨vs, right⟩ := const_at (B := B) store live (start := 127) (by decide) (by decide)
    rw [app_at store live (start := 118) (by decide) (by decide), right]
    exact .appConst
  · have ne := differ (Replace.reject_of_live live (bit := 168)
      (value := .add (c 149) (.mul (c 165) (k (-1)))) (by decide))
    have left := (spine_of_request (B := B) store checks
      (live.request (bus := 15) (message := [c 136, c 118, c 145]) (by decide))).2
    have right := (spine_of_request (B := B) store checks
      (live.request (bus := 15) (message := [c 152, c 127, c 161]) (by decide))).2
    have llen := (array_length (B := B) store live (start := 145) (by decide)).1
    have rlen := (array_length (B := B) store live (start := 161) (by decide)).1
    have lengths := fun same => ne (Fin.ext
      (llen.symm.trans ((congrArg List.length left).symm.trans
        (Eq.trans same ((congrArg List.length right).trans rlen)))))
    simp only [total] at lengths
    have x := app_at (B := B) store live (start := 136) (by decide) (by decide)
    have y := app_at (B := B) store live (start := 152) (by decide) (by decide)
    rw [x, y] at lengths ⊢
    exact .lengths lengths

/-- Every NpApartInert request denotes a rigid spine at the constructor stage. -/
theorem npApartInert_of_request
    (store : Store key params pvs heights traces events (Arrays.withLevels d traces))
    (inventory : checkInert key = true) (reads : Reads events d traces block first B H) {x : F}
    (sent : Unit events 333 [block, first, x]) : ApartInert B.stage (readE B d traces x) := by
  induction rank : sizeOf (readE B d traces x) using Nat.strong_induction_on generalizing x with
  | ind _ ih =>
    obtain ⟨m, among, r, live, payload⟩ :=
      provider_of_request store.batch inventory (by decide : 333 ≠ 2) sent
    simp only [inertMembers, List.mem_cons, List.not_mem_nil, or_false] at among
    rcases among with rfl | rfl | rfl
    all_goals
      change [_, _, _] = _ at payload
      simp only [total, List.cons.injEq, and_true] at payload
      obtain ⟨rfl, rfl, rfl⟩ := payload
    · rw [fvar_at store live (start := 128) (by decide) (by decide)]
      exact .fvar _ _
    · obtain ⟨us, read⟩ := const_at (B := B) store live (start := 128) (by decide) (by decide)
      obtain ⟨arity, template, provider, typed, ind⟩ := reads.stage
        (live.request (bus := 246) (message := [c 118, c 125, k 2, c 130, k 1]) (by decide))
      rw [read]
      exact .family _ arity provider template us typed ind
    · have read := app_at (B := B) store live (start := 128) (by decide) (by decide)
      rw [read]
      exact .app _ (ih _ (by rw [← rank, read]; simp only [ConLeche.Expr.app.sizeOf_spec]; omega)
        (live.request (bus := 333) (message := [c 118, c 125, c 130]) (by decide)) rfl)

end VLean.K.Nested.Apart
