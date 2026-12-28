import Proof.K.Family.Tele.Binders
import Proof.K.Judgment.Requests
import Proof.K.Judgment.Stuck.Concat

/-! Facts of one selected row of the telescope rule: its guarded requests,
the ranks of the judgments that it asks for, and the relations of docs/rules.md
§9.3 that these judgments give. A judgment is interpreted only after the row's
range checks have put its rank below the row's own rank. -/

set_option autoImplicit false
namespace VLean.K.Family.Tele
open Swirl Core Core.Families
open Expressions hiding childDifference
open Judgment.Application (Store ReadsInst)
open Judgment.Normal (Active provider_of_request childDifference tagTests)
open LevelNorm (on eq need natural Split)
open JudgmentRouting (HasProvider)
open Nested.Occur (SlotTests)

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit
local infixl:65 " +ₑ " => Swirl.Expr.add
local infixl:65 " -ₑ " => Swirl.Expr.sub
local infixl:70 " *ₑ " => Swirl.Expr.mul

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders} {Γ : Context} {r : Frame} {m : LevelNorm.Member}

/-- The interpretation of the stores and of the structural helper buses. -/
structure Support (key : OracleCircuit) (params : Array F) (pvs : List (Array F))
    (heights : List (Option Nat)) (traces : List (Option Trace)) (events : List Event)
    (d : Decoders) : Prop where
  store : Store key params pvs heights traces events d
  routing : Judgment.Routing key params pvs traces events
  inst : ReadsInst d traces events
  strips : ∀ {annotations : Nat → Option Nat} {e out : F},
    CoreSoundness.Locality.Kept (Known params traces events d annotations) (readExpr d traces e) →
    ((79, [e, out]), (1 : F)) ∈ events →
    Strips annotations (readExpr d traces e) (readExpr d traces out)
  absent : ∀ {e xs : F}, ((47, [e, xs, 0]), (1 : F)) ∈ events →
    Occurs (readExpr d traces e) (Arrays.readArray d traces xs) false
  gets : Arrays.checkGet key = true

/-! ### Guarded requests -/

theorem gated_request (live : Active params events m r) {gate bus : Nat} {message : List Swirl.Expr}
    (mem : gated m.selector gate bus message ∈ m.reads) (enabled : cell r.cur gate = 1) :
    ((bus, message.map (total params r)), (1 : F)) ∈ events := by
  simpa only [gated, emit, total, live.live, enabled, Fin.one_mul] using live.send mem

theorem gated_bound (live : Active params events m r) {gate value : Swirl.Expr} {lo : Nat}
    (mem : gatedSplit m.selector gate value lo ∈ m.splits) (enabled : total params r gate = 1) :
    (total params r value).val < 2 ^ 28 :=
  live.bound mem (by simp only [gatedSplit, total, live.live, enabled, Fin.one_mul])

theorem gated_eq (live : Active params events m r) {gate left right : Swirl.Expr}
    (mem : gatedEq m.selector gate left right ∈ m.zeros) (enabled : total params r gate = 1) :
    total params r left = total params r right := by
  have h := live.zero mem
  simp only [gatedEq, total, live.live, enabled, Fin.one_mul] at h
  grind

theorem optional_of_live (live : Active params events m r) {difference : Swirl.Expr} {bit gate : Nat}
    (mem : ∀ e ∈ optional m.selector difference bit gate, e ∈ m.zeros) :
    (total params r difference = 0 ∧ cell r.cur gate = 0) ∨
      (total params r difference ≠ 0 ∧ cell r.cur gate = 1) := by
  have test := live.test (value := difference) (bit := bit) (inverse := bit + 1)
    (fun e h => mem e (List.mem_append_left _ h))
  have out := live.poly (e := no bit -ₑ c gate) (mem _ (by simp [optional]))
  simp only [no, total] at out
  by_cases h : total params r difference = 0
  · rw [ite_eq_left h] at test
    exact .inl ⟨h, by grind⟩
  · rw [ite_eq_right h] at test
    exact .inr ⟨h, by grind⟩

theorem bit_of_live (live : Active params events m r) {bit : Nat}
    (mem : bitPoly m.selector bit ∈ m.zeros) : cell r.cur bit = 0 ∨ cell r.cur bit = 1 := by
  have h := live.poly (e := c bit *ₑ (k (-1) +ₑ c bit)) mem
  simp only [total] at h
  rcases (babyBear_mul_eq_zero _ _).mp h with zero | one
  · exact .inl zero
  · exact .inr (by grind)

theorem no_eq_one {bit : Nat} (h : cell r.cur bit = 0) : total params r (no bit) = 1 := by
  simp only [no, total, h]
  decide

/-! ### Ranked judgments -/

/-- The rank of a guarded judgment is below the row's rank. -/
theorem child_rank (sup : Support key params pvs heights traces events d)
    (live : Active params events m r) {parent child lo bus : Nat} {gate : Swirl.Expr} {pre : List F}
    (onBus : JudgmentRouting.IsJudgmentBus bus) (own : natural m.selector parent ∈ m.splits)
    (diff : gatedSplit m.selector gate (childDifference parent child) lo ∈ m.splits)
    (enabled : total params r gate = 1)
    (sent : ((bus, pre ++ [cell r.cur child]), (1 : F)) ∈ events) :
    (cell r.cur child).val < (cell r.cur parent).val ∧
      HasProvider key params pvs traces events bus (pre ++ [cell r.cur child]) := by
  obtain ⟨bound, provider⟩ := sup.routing.ranked onBus sent
  exact ⟨(Range.lt28 bound (live.natBound own) (gated_bound live diff enabled)
    (Range.strictDifferenceMatches_sound (diff := childDifference parent child) (left := c child)
      (right := c parent)
      (by simp [Range.strictDifferenceMatches, childDifference, Judgment.Normal.previous]))).1,
    provider⟩

/-- A reduction that is skipped when its two sides are the same record. -/
theorem reduces_of_live (sup : Support key params pvs heights traces events d)
    (live : Active params events m r) {parent source target child lo bit gate : Nat}
    {difference : Swirl.Expr} (own : natural m.selector parent ∈ m.splits)
    (mem : ∀ e ∈ optional m.selector difference bit gate, e ∈ m.zeros)
    (same : total params r difference = 0 → cell r.cur source = cell r.cur target)
    (request : gated m.selector gate 20 [c source, c target, c child] ∈ m.reads)
    (diff : gatedSplit m.selector (c gate) (childDifference parent child) lo ∈ m.splits)
    (below : Point.Below key params pvs traces events (d.reading traces) Γ (cell r.cur parent).val) :
    Reduces Γ (readExpr d traces (cell r.cur source)) (readExpr d traces (cell r.cur target)) := by
  rcases optional_of_live live mem with ⟨zero, _⟩ | ⟨_, enabled⟩
  · exact .inl (congrArg _ (same zero))
  · obtain ⟨lt, provider⟩ := child_rank sup live (bus := 20)
      (pre := [cell r.cur source, cell r.cur target]) (by decide) own diff enabled
      (gated_request live request enabled)
    exact .inr (below.red lt provider)

theorem sort_of_request (store : Store key params pvs heights traces events d)
    {i x y z l f p a : F} (sent : ((3, [i, 2, x, y, z, l, f, p, a]), (1 : F)) ∈ events) :
    readExpr d traces i = .sort (d.readLevel x) := by
  obtain ⟨row, src, ht, hx, _⟩ := store.read_ctor sent
  rw [src]
  simp [construct, ht, hx]

/-! ### The snoc row -/

/-- A term whose type reduces to a sort, through the row's guarded check. -/
theorem sort_of_live (sup : Support key params pvs heights traces events d)
    (live : Active params events telescopeSnoc r)
    {term type sort check red gate skip on' loC loR bit : Nat}
    (reads : ∀ it ∈ sortStep term type sort check red gate skip on', it ∈ telescopeSnoc.reads)
    (kind : gatedEq 1 (c gate) (c skip) (k 2) ∈ telescopeSnoc.zeros)
    (mem : ∀ e ∈ optional 1 (c sort *ₑ k (-1) +ₑ c type) bit on', e ∈ telescopeSnoc.zeros)
    (checkDiff : gatedSplit 1 (c gate) (childDifference 190 check) loC ∈ telescopeSnoc.splits)
    (redDiff : gatedSplit 1 (c on') (childDifference 190 red) loR ∈ telescopeSnoc.splits)
    (below : Point.Below key params pvs traces events (d.reading traces) Γ (cell r.cur 190).val)
    (enabled : cell r.cur gate = 1) :
    ∃ u, HasSort Γ (readExpr d traces (cell r.cur term)) u := by
  have own : natural telescopeSnoc.selector 190 ∈ telescopeSnoc.splits := by decide
  obtain ⟨lt, provider⟩ := child_rank sup live (bus := 18) (pre := [cell r.cur term, cell r.cur type])
    (by decide) own checkDiff enabled
    (gated_request live (message := [c term, c type, c check]) (reads _ (.head _)) enabled)
  have reduces := reduces_of_live sup live (source := type) (target := sort) own mem
    (fun h => by simp only [total] at h; grind) (reads _ (.tail _ (.head _))) redDiff below
  have record := gated_request live (bus := 3) (message := c sort :: (List.range' skip 8).map c)
    (reads _ (.tail _ (.tail _ (.head _)))) enabled
  have tag := gated_eq live kind enabled
  simp only [List.map_cons, List.range', List.map_nil, total] at record tag
  rw [tag] at record
  rw [sort_of_request sup.store record] at reduces
  exact ⟨_, _, below.check lt provider, reduces⟩

end VLean.K.Family.Tele
