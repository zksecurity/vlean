import Proof.K.Nested.Infer.Inventory
import Proof.K.Nested.Substitution.Translation
import Proof.Families.NestedTelescope
import Proof.Families.NestedSourceView
import Proof.K.Judgment.LiteralTyping.Reads

set_option autoImplicit false
namespace VLean.K.Nested.Infer
open Swirl Expressions CoreSoundness
open Core.Families.Nested.PublicCheck
open Judgment.Application (Store)
open Judgment.Normal (Active)
open LevelNorm (Member Split on eq need natural)
open Shift (readTerm readTerms)

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit

/-- The parameter-list code of an inference bundle. -/
def psCode (b : F) : F := if b.val ≤ 2 then 0 else 1

/-- The stage and view index of an inference bundle. -/
def stageCode (b : F) : F := b - psCode b

/-- The semantic arguments selected by the key and bundle. Universe indices
use the certificate's common level representation, including the motive
offset in large elimination. -/
structure Bundle where
  source : Core.Environment
  stage : Core.Families.Context
  params : List ConLeche.Name
  view : ConLeche.Env
  large : Bool

def Bundle.names (B : Bundle) : Names :=
  { indexNames with
    levelParam := fun i =>
      if B.large && i == 0 then motiveName else indexNames.levelParam (i - B.large.toNat) }

abbrev Unit (events : List Event) (bus : Nat) (args : List F) : Prop :=
  ((bus, args), (1 : F)) ∈ events

/-- Exact reads used by the inference family from other families. A view
entry exposes its raw declaration type, together with the declaration's
universe parameter list and the well-scopedness needed for positional
instantiation. The meanings of abstraction and closing are their shift
contract equations. -/
structure Reads (events : List Event) (decoder : Decoders) (traces : List (Option Trace))
    (block first b : F) (B : Bundle) : Prop where
  head : ∀ {h e nf}, Unit events 257 [block, first, stageCode b, psCode b, h, e, nf] →
    HeadNormalAt B.stage B.params (readTerm B.names (Arrays.withLevels decoder traces) traces e)
      (readTerm B.names (Arrays.withLevels decoder traces) traces nf)
  compare : ∀ {d x y}, Unit events 267 [block, first, b, d, x, y] →
    CompareAt B.stage B.params B.view d.val
      (readTerm B.names (Arrays.withLevels decoder traces) traces x)
      (readTerm B.names (Arrays.withLevels decoder traces) traces y)
  viewAny : ∀ {lvl slot arity ty},
    Unit events 240 [block, first, lvl, slot, arity, ty] → lvl.val ≤ (stageCode b).val →
    ∃ ci, B.view.find? (indexNames.constant (decoder.slot slot)) = some ci ∧
      ci.toConstantVal.levelParams.length = arity.val ∧ ci.toConstantVal.levelParams.Nodup ∧
      ci.toConstantVal.type =
        encode ci.toConstantVal.levelParams (Substitution.readTerm decoder traces ty) ∧
      Core.exprLpb (Substitution.readTerm decoder traces ty) ≤ arity.val
  natSlot : ∀ {slot}, Unit events 248 [block, first, 0, slot] →
    ∃ ty rank, B.source.natAddress (decoder.slot slot) = true ∧
      B.source.constType (decoder.slot slot) 0 ty rank ∧ Core.NatSlots B.source
  stringSlot : ∀ {slot}, Unit events 248 [block, first, 1, slot] →
    ∃ ty rank, B.source.stringAddress (decoder.slot slot) = some .stringType ∧
      B.source.constType (decoder.slot slot) 0 ty rank ∧ Core.StringSlots B.source
  natBound : Judgment.LiteralTyping.ReadsNatBounded (Arrays.withLevels decoder traces) traces events
  abs : ∀ {e i depth out}, Unit events 170 [e, i, depth, out] →
    readTerm B.names (Arrays.withLevels decoder traces) traces out =
      (readTerm B.names (Arrays.withLevels decoder traces) traces e).abstract1 i.val depth.val
  close : ∀ {ds j i body out}, Unit events 172 [ds, j, i, body, out] →
    readTerm B.names (Arrays.withLevels decoder traces) traces out =
      closeAt false i.val j.val
        ((readTerms B.names (Arrays.withLevels decoder traces) traces ds).drop j.val)
        (readTerm B.names (Arrays.withLevels decoder traces) traces body)

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders} {m : Member} {r : Frame}

local notation "v" => cell r.cur

theorem le_at (h : Active params events m r) {left right : Swirl.Expr} {lo : Nat}
    (small : (total params r left).val < 2 ^ 28)
    (split : ⟨c m.selector, .add (.mul left (k (-1))) right, lo, lo + 1⟩ ∈ m.splits) :
    (total params r left).val ≤ (total params r right).val :=
  le28 small (h.bound split h.live) (by simp only [total]; grind)

theorem below_at (h : Active params events m r) {child parent lo : Nat}
    (p : natural m.selector parent ∈ m.splits)
    (q : natural m.selector child ∈ m.splits)
    (split : ⟨c m.selector, Judgment.Normal.childDifference parent child, lo, lo + 1⟩ ∈ m.splits) :
    (v child).val < (v parent).val :=
  h.child_lt p split (h.natBound q)

theorem bundle_at (h : Active params events m r) {b ps low high lo : Nat}
    (small : natural m.selector b ∈ m.splits)
    (zeros : ∀ z ∈ bundleZeros m.selector ps low high, z ∈ m.zeros)
    (splits : ∀ s ∈ bundleSplits m.selector b low high lo, s ∈ m.splits) :
    v ps = psCode (v b) ∧ (v b).val ≤ 4 := by
  have bit := h.poly (e := .mul (c ps) (.add (k (-1)) (c ps))) (zeros _ (by simp [bundleZeros]))
  have lowEq := h.poly (e := .sub (.add (k 1) (.mul (c ps) (k (-1)))) (c low))
    (zeros _ (by simp [bundleZeros]))
  have highEq := h.poly (e := .sub (c ps) (c high)) (zeros _ (by simp [bundleZeros]))
  simp only [total] at bit lowEq highEq
  have bsmall := h.natBound small
  rcases (babyBear_mul_eq_zero _ _).mp bit with off | yes
  · have active : v low = 1 := by rw [off] at lowEq; grind
    have split := h.bound
      (s := ⟨.mul (c m.selector) (c low), .add (k 2) (.mul (c b) (k (-1))), lo, lo + 1⟩)
      (splits _ (by simp [bundleSplits])) (by simp [total, h.live, active])
    have le := le28 (right := 2) bsmall split (by simp only [total]; grind)
    change (v b).val ≤ 2 at le
    exact ⟨by simp [psCode, le, off], by omega⟩
  · have on : v ps = 1 := by grind
    have active : v high = 1 := by rw [on] at highEq; grind
    have lower := h.bound
      (s := ⟨.mul (c m.selector) (c high), .add (k (-3)) (c b), lo + 2, lo + 3⟩)
      (splits _ (by simp [bundleSplits])) (by simp [total, h.live, active])
    have upper := h.bound
      (s := ⟨.mul (c m.selector) (c high), .add (k 4) (.mul (c b) (k (-1))), lo + 4, lo + 5⟩)
      (splits _ (by simp [bundleSplits])) (by simp [total, h.live, active])
    have lo := le28 (left := 3) (right := v b) (by decide) lower (by simp only [total]; grind)
    have hi := le28 (right := 4) bsmall upper (by simp only [total]; grind)
    change 3 ≤ (v b).val at lo
    exact ⟨by simp [psCode, show ¬ (v b).val ≤ 2 by omega, on], hi⟩

theorem sort_at (names : Names)
    (store : Store key params pvs heights traces events (Arrays.withLevels d traces))
    (live : Active params events m r) {start : Nat}
    (record : Apps.exprRecord m.selector start ∈ m.reads)
    (tag : eq m.selector (start+1) (k 2) ∈ m.zeros) :
    readTerm names (Arrays.withLevels d traces) traces (v start) =
      .sort (level names (Levels.read traces (v (start+2)))) := by
  obtain ⟨row, decoded, ht, hx, _, _⟩ := Apps.expr_at store live record
  simp only [readTerm, decoded, construct, ht, hx, live.column tag, total]
  rfl

theorem forall_at (names : Names) (store : Store key params pvs heights traces events d)
    (live : Active params events m r) {start dom body : Nat}
    (record : Apps.exprRecord m.selector start ∈ m.reads)
    (tag : eq m.selector (start+1) (k 6) ∈ m.zeros)
    (lhs : eq m.selector (start+2) (c dom) ∈ m.zeros)
    (rhs : eq m.selector (start+3) (c body) ∈ m.zeros) :
    readTerm names d traces (v start) = .forallE (readTerm names d traces (v dom))
      (readTerm names d traces (v body)) := by
  have read := Tele.binder_at names store live (.inr rfl) record tag rhs
  simpa only [show (6 : F) ≠ 5 by decide, ite_false, live.column lhs, total] using read

theorem lam_at (names : Names) (store : Store key params pvs heights traces events d)
    (live : Active params events m r) {start dom body : Nat}
    (record : Apps.exprRecord m.selector start ∈ m.reads)
    (tag : eq m.selector (start+1) (k 5) ∈ m.zeros)
    (lhs : eq m.selector (start+2) (c dom) ∈ m.zeros)
    (rhs : eq m.selector (start+3) (c body) ∈ m.zeros) :
    readTerm names d traces (v start) = .lam (readTerm names d traces (v dom))
      (readTerm names d traces (v body)) := by
  have read := Tele.binder_at names store live (.inl rfl) record tag rhs
  simpa only [ite_eq_left rfl, ite_true, live.column lhs, total] using read

theorem arrayView (store : Store key params pvs heights traces events d)
    (live : Active params events m r) {start : Nat}
    (record : Apps.arrayRecord m.selector start ∈ m.reads) :
    Arrays.View .expr traces (v start) (v (start+1)) (v (start+2)) (v (start+3)) (v (start+4)) :=
  Arrays.view store.batch store.arrays (tail := [v (start+5), v (start+6)]) (live.request record)

theorem levelView (store : Store key params pvs heights traces events d)
    (live : Active params events m r) {start : Nat}
    (record : LevelNorm.array m.selector start ∈ m.reads) :
    Arrays.View .level traces (v start) (v (start+1)) (v (start+2)) (v (start+3)) (v (start+4)) :=
  Arrays.view store.batch store.arrays (tail := [v (start+5)]) (live.request record)

theorem drop_cons (store : Store key params pvs heights traces events d)
    (get : Arrays.checkGet key = true) (names : Names) {xs j x : F}
    (request : Unit events 8 [xs, j, x]) :
    (readTerms names d traces xs).drop j.val =
      readTerm names d traces x :: (readTerms names d traces xs).drop (j.val + 1) := by
  have found := lookupExpr (Arrays.get store.batch store.arrays get request (readExpr d traces))
  change (Arrays.readArray d traces xs)[j.val]? = some (readExpr d traces x) at found
  have hit : (readTerms names d traces xs)[j.val]? = some (readTerm names d traces x) := by
    simp [readTerms, List.getElem?_map, found]
  exact List.drop_eq_getElem_cons (List.getElem?_eq_some_iff.mp hit).1 |>.trans
    (congrArg (fun y => y :: _) (List.getElem?_eq_some_iff.mp hit).2)

end VLean.K.Nested.Infer
