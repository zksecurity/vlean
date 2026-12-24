import Proof.K.Instantiation.Routing
import Proof.K.Expressions.Constructor
import Proof.K.OpenExpr.Descent

/-! Facts of a live Inst provider row, and the two expression-store facts
that its rule uses: the loose bound of a record and the strict descent of
the children of a recursive constructor. -/

set_option autoImplicit false
namespace VLean.K.Instantiation
open Swirl Expressions
open private store_descent from Proof.K.OpenExpr.Descent
local notation "c" => Swirl.Expr.cur

def Need.Holds (params : Array F) (r : Frame) (events : List Event) : Need → Prop
  | .zero poly => total params r poly = 0
  | .split value _ => (total params r value).val < 2 ^ 28
  | .request bus message => ((bus, message.map (total params r)), (1 : F)) ∈ events

theorem Need.sound {a : Air} {params : Array F} {r : Frame} {rowOut events : List Event}
    {need : Need} (bounds : Range.LookupBounds events) (accepted : row a params r = some rowOut)
    (included : ∀ event ∈ rowOut, event ∈ events) (live : cell r.cur 0 = 1)
    (matched : need.matches a = true) : need.Holds params r events := by
  cases need with
  | zero poly =>
    have z := (row_total accepted).1 _ (List.contains_iff_mem.mp matched)
    simpa only [Need.Holds, total, live, Fin.one_mul] using z
  | split value limbs =>
    exact (Range.split_of_row bounds accepted included matched live).2
  | request bus message =>
    have sent := included _ (L.row_emit accepted (List.contains_iff_mem.mp matched))
    simpa only [Need.Holds, emit, total, live] using sent

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}

/-- Each listed check of the rule holds on its live provider row. -/
theorem ProviderRow.need {rule : Rule} {a : Air} {trace : Trace} {pv : Array F} {j : Nat}
    {rowOut : List Event} {e s k out : F}
    (provider : ProviderRow key params pvs traces events rule a trace pv j rowOut e s k out)
    (checked : checkInventory key = true) (bounds : Range.LookupBounds events)
    {need : Need} (mem : need ∈ rule.needs) :
    need.Holds params (frameAt trace pv j) events :=
  Need.sound bounds provider.accepted provider.included provider.live
    ((row_inventory checked provider.listed provider.airAt).2.2 need mem)

/-- `Spec::lt` ranges `right - left - 1`. A bounded left operand and that
range give the strict order without a bound on the right operand. -/
theorem lt_of_split {left right diff : F} (leftBound : left.val < 2 ^ 28)
    (diffBound : diff.val < 2 ^ 28) (eq : diff = right - left - 1) : left.val < right.val := by
  have sum : left + 1 + diff = right := by grind
  have vals := congrArg Fin.val sum
  rw [Fin.val_add, Fin.val_add] at vals
  change ((left.val + 1) % 2013265921 + diff.val) % 2013265921 = right.val at vals
  rw [Nat.mod_eq_of_lt (by omega : left.val + 1 < 2013265921),
    Nat.mod_eq_of_lt (by omega : left.val + 1 + diff.val < 2013265921)] at vals
  omega

/-- `Spec::le(lbr, k)` on the record of an actual unit Expr read bounds the
loose bound variable range of the decoded term by the cutoff. -/
theorem lbr_le (batch : Batch key params pvs heights traces events)
    (exprChecked : Expressions.checkInventory key = true)
    {d : Decoders} (agrees : d.Agrees traces events)
    {id tag x y z lbr fvb lpb ax k : F}
    (sent : ((3, [id, tag, x, y, z, lbr, fvb, lpb, ax]), (1 : F)) ∈ events)
    (diff : (k - lbr).val < 2 ^ 28) : (readExpr d traces id).lbr ≤ k.val := by
  obtain ⟨_, _, _, found⟩ := batch.lookupExpr sent
  have bound := (batch.checkedRow exprChecked found).attributesBound.1
  have fields := fields_eq found
  simp only [List.cons.injEq, and_true] at fields
  obtain ⟨_, _, _, _, hlbr, _⟩ := fields
  rw [← hlbr] at bound
  rw [(batch.unit_attributes exprChecked agrees sent).1]
  exact le28 bound diff rfl

/-- The store orders the first two fields of app, lam, pi and let, and the
third field of let and proj, strictly below the expression itself. -/
theorem record_descent (batch : Batch key params pvs heights traces events)
    (exprChecked : Expressions.checkInventory key = true)
    {id tag x y z lbr fvb lpb ax : F} {t : Nat}
    (sent : ((3, [id, tag, x, y, z, lbr, fvb, lpb, ax]), (1 : F)) ∈ events)
    (tagEq : tag = ofNat t) :
    (t ∈ [4, 5, 6, 7] → x.val < id.val ∧ y.val < id.val) ∧ (t ∈ [7, 8] → z.val < id.val) := by
  obtain ⟨_, trace, pos, found⟩ := batch.lookupExpr sent
  have fields := fields_eq found
  simp only [List.cons.injEq, and_true] at fields
  obtain ⟨ht, hx, hy, hz, _⟩ := fields
  have descent (kind : OpenExpr.Kind) {col : Nat} (same : t = kind.val)
      (child : col ∈ kind.children.map OpenExpr.ChildSite.idCol) :
      (cell (frameAt trace #[] pos).cur (col + 7)).val < id.val :=
    store_descent batch exprChecked found (ht.symm.trans (tagEq.trans (congrArg ofNat same))) child
  constructor
  · intro mem
    rw [hx, hy]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl
    · exact ⟨descent 4 rfl (col := 3) (by decide), descent 4 rfl (col := 4) (by decide)⟩
    · exact ⟨descent 5 rfl (col := 3) (by decide), descent 5 rfl (col := 4) (by decide)⟩
    · exact ⟨descent 6 rfl (col := 3) (by decide), descent 6 rfl (col := 4) (by decide)⟩
    · exact ⟨descent 7 rfl (col := 3) (by decide), descent 7 rfl (col := 4) (by decide)⟩
  · intro mem
    rw [hz]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl
    · exact descent 7 rfl (col := 5) (by decide)
    · exact descent 8 rfl (col := 5) (by decide)

end VLean.K.Instantiation
