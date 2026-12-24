import Proof.K.Nested.View.Inventory
import Proof.K.Nested.Apps.Rows
import Proof.K.Judgment.Constants
import Proof.K.Judgment.Stuck.Premises
import Proof.K.Judgment.LiteralTyping.Reads
import Spec.Rules.Families.NestedLiteral

set_option autoImplicit false
namespace VLean.K.Nested.View
open Swirl Expressions Core Core.Families Core.Families.Nested.PublicCheck
open Judgment.Application (Store)
open Judgment.Normal (Active record)
open LevelNorm (natural on eq need)

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit
local infixl:65 " +ₑ " => Swirl.Expr.add
local infixl:70 " *ₑ " => Swirl.Expr.mul

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders} {r : Frame} {m : LevelNorm.Member}

theorem viewProvider (batch : Batch key params pvs heights traces events)
    (checked : checkInventory key = true) {bus : Nat} {rows : List LevelNorm.Member} {msg : List F}
    (listed : (bus, rows) ∈ buses) (internal : bus ≠ 2) (sent : ((bus, msg), (1 : F)) ∈ events) :
    ∃ row ∈ rows, ∃ r, Active params events row r ∧ row.message.map (total params r) = msg :=
  Judgment.Normal.provider_of_request batch (checkedBus checked listed) internal sent

theorem earlier (live : Active params events m r) {first : Nat} {q : Swirl.Expr} {lo : Nat}
    (gap : splitAt m.selector ((k (-1) +ₑ c first) +ₑ (q *ₑ k (-1))) lo ∈ m.splits)
    (bounded : (total params r q).val < 2 ^ 28) :
    (total params r q).val < (cell r.cur first).val := by
  have diff := live.bound gap live.live
  have noWrap : (cell r.cur first).val = (total params r q).val +
      (total params r ((k (-1) +ₑ c first) +ₑ (q *ₑ k (-1)))).val + 1 := by
    have same : total params r q +
        total params r ((k (-1) +ₑ c first) +ₑ (q *ₑ k (-1))) + 1 = cell r.cur first := by
      simp only [total]
      grind
    have small : (total params r q).val +
        (total params r ((k (-1) +ₑ c first) +ₑ (q *ₑ k (-1)))).val + 1 < 2013265921 := by
      change (total params r ((k (-1) +ₑ c first) +ₑ (q *ₑ k (-1)))).val < 2 ^ 28 at diff
      omega
    have vals := congrArg Fin.val same
    rw [Fin.val_add, Fin.val_add] at vals
    change (((total params r q).val + _ ) % 2013265921 + 1) % 2013265921 = _ at vals
    symm
    rwa [Nat.mod_eq_of_lt (by omega : (total params r q).val +
      (total params r ((k (-1) +ₑ c first) +ₑ (q *ₑ k (-1)))).val < 2013265921),
      Nat.mod_eq_of_lt small] at vals
  omega

/-- The caller supplies the declaration history at the block's cut. Its
ConstType interpretation consumes the matched provider and all lower-ranked
judgments, exactly as in the main judgment induction. -/
structure Prefix (key : OracleCircuit) (params : Array F) (pvs : List (Array F))
    (traces : List (Option Trace)) (events : List Event) (d : Decoders)
    (before : Context) (first : Nat) : Prop where
  ranks : Judgment.Constants.checkDeclarationRanks key = true
  types : Judgment.Constants.ReadsConstType key params pvs traces events d before first
  below : Point.Below key params pvs traces events (d.reading traces) before first

theorem constType_of_live (store : Store key params pvs heights traces events d)
    (live : Active params events m r) {before : Context} {first : Nat}
    (history : Prefix key params pvs traces events d before (cell r.cur first).val)
    {slot ty rank lo : Nat} {arity : Swirl.Expr}
    (slotRead : record m.selector 7 slot 24 ∈ m.reads)
    (typeRead : need m.selector 24 [c slot, arity, c ty, c rank] ∈ m.reads)
    (gap : splitAt m.selector ((k (-1) +ₑ c first) +ₑ (c rank *ₑ k (-1))) lo ∈ m.splits) :
    (cell r.cur rank).val < (cell r.cur first).val ∧
      before.1.constType (d.slot (cell r.cur slot)) (total params r arity).val
        (readExpr d traces (cell r.cur ty)) (cell r.cur rank).val := by
  have sent := live.request typeRead
  simp only [List.map_cons, List.map_nil, total] at sent
  obtain ⟨bound, matched⟩ := Judgment.Constants.declaration_rank store.batch history.ranks sent
  have smaller := earlier live gap bound
  obtain ⟨_, _, found⟩ := Judgment.LiteralTyping.slotRow store.batch (live.record slotRead)
  exact ⟨smaller, history.types sent found matched smaller (⟨fun h => history.below.check (h.trans smaller), fun h => history.below.infer (h.trans smaller),
      fun h => history.below.red (h.trans smaller), fun h => history.below.defeq (h.trans smaller)⟩)⟩

theorem syntax_of_live (store : Store key params pvs heights traces events d)
    (live : Active params events m r) {start lo : Nat} {arity diff : Swirl.Expr}
    (read : record m.selector 3 start 9 ∈ m.reads)
    (bound : splitAt m.selector diff lo ∈ m.splits)
    (lbr : on m.selector (c (start+5)) ∈ m.zeros)
    (fvb : on m.selector (c (start+6)) ∈ m.zeros)
    (difference : total params r diff = total params r arity - cell r.cur (start+7)) :
    Syntax (total params r arity).val (readExpr d traces (cell r.cur start)) := by
  obtain ⟨hl, hf, hp, small⟩ := store.batch.unit_attributes store.expressions store.agrees
    (live.expr read).fields
  have zl := live.poly lbr
  have zf := live.poly fvb
  simp only [total] at zl zf
  exact ⟨by rw [hl, zl]; rfl, by rw [hf, zf]; rfl,
    hp ▸ Expressions.le28 small (live.bound bound live.live) difference⟩

theorem array_nil (store : Store key params pvs heights traces events d)
    (live : Active params events m r) {start : Nat}
    (read : record m.selector 5 start 7 ∈ m.reads)
    (tag : on m.selector (c (start+1)) ∈ m.zeros) :
    Arrays.readArray d traces (cell r.cur start) = [] :=
  Judgment.Stuck.array_nil live store read (live.poly tag)

theorem array_snoc (store : Store key params pvs heights traces events d)
    (live : Active params events m r) {start prior entry : Nat}
    (read : record m.selector 5 start 7 ∈ m.reads)
    (tag : eq m.selector (start+1) (k 1) ∈ m.zeros)
    (pre : eq m.selector (start+2) (c prior) ∈ m.zeros)
    (last : eq m.selector (start+3) (c entry) ∈ m.zeros) :
    Arrays.readArray d traces (cell r.cur start) =
      Arrays.readArray d traces (cell r.cur prior) ++ [readExpr d traces (cell r.cur entry)] :=
  Judgment.Stuck.array_snoc live store read (live.column tag) (live.column pre) (live.column last)

theorem const_nil (store : Store key params pvs heights traces events d)
    (live : Active params events m r) {start slot levels : Nat}
    (read : record m.selector 3 start 9 ∈ m.reads)
    (levelRead : record m.selector 6 levels 6 ∈ m.reads)
    (tag : eq m.selector (start+1) (k 3) ∈ m.zeros)
    (target : eq m.selector (start+2) (c slot) ∈ m.zeros)
    (args : eq m.selector (start+3) (c levels) ∈ m.zeros)
    (nil : on m.selector (c (levels+1)) ∈ m.zeros)
    (reader : d.readLevels = Arrays.readLevels traces) :
    readExpr d traces (cell r.cur start) = .const (d.slot (cell r.cur slot)) [] := by
  have levelTag : cell r.cur (levels+1) = 0 := live.poly nil
  have levelSent := live.record levelRead
  change ((6, [cell r.cur levels, cell r.cur (levels+1), cell r.cur (levels+2),
    cell r.cur (levels+3), cell r.cur (levels+4), cell r.cur (levels+5)]), (1 : F)) ∈ events at levelSent
  rw [levelTag] at levelSent
  have empty := Judgment.Stuck.readLevelNil store reader levelSent
  obtain ⟨row, decoded, ht, hx, hy⟩ := store.read_ctor (live.expr read).fields
  simpa [construct, ht, hx, hy, live.column tag, live.column target, live.column args, total, empty]
    using decoded

end VLean.K.Nested.View
