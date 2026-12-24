import Proof.K.Judgment.Delta.Rows
import Proof.K.Judgment.Delta.Value
import Proof.K.Judgment.LiteralTyping.Reads
import Proof.K.Shape

/-! The AIR 165 Red case of simultaneous judgment induction.
The slot, universe arity, primitive guard and both declaration messages
come from the active provider row. Value interpretation is local to the
matched import or positive-rank definition. -/

set_option autoImplicit false
namespace VLean.K.Judgment.Delta

open Swirl Core Core.Families Expressions
open JudgmentRouting (ProviderRow Route)
local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit

def checkInventory (key : OracleCircuit) : Bool :=
  checkRow key && checkValueProviders key && Constants.checkDeclarationRanks key

/-- Use smaller judgments only, up to the actual local definition rank. -/
structure LocalValues (key : OracleCircuit) (params : Array F) (pvs : List (Array F))
    (traces : List (Option Trace)) (events : List Event) (d : Decoders) (Γ : Context) (limit : Nat) : Prop where
  localDef : ∀ {slot value rank : F} {trace : Trace} {j : Nat} {fields : List F}
      {a : Air} {r : Frame} {out : List Event},
    ((25, [slot, value, rank]), (1 : F)) ∈ events →
    Stores.ReadAt traces .slot trace j slot fields →
    LocalValue key params events slot value rank a r out →
    rank.val < limit → Point.Below key params pvs traces events (d.reading traces) Γ rank.val →
    Γ.1.constValue (d.slot slot) (readExpr d traces value) rank.val

/-- Rank-zero values are read from imported definitions. -/
structure ReadsConstValue (key : OracleCircuit) (params : Array F) (pvs : List (Array F))
    (traces : List (Option Trace)) (events : List Event) (d : Decoders) (Γ : Context) (limit : Nat) : Prop
    extends LocalValues key params pvs traces events d Γ limit where
  imported : ∀ {slot value : F} {trace : Trace} {j : Nat} {fields : List F}
      {a : Air} {r : Frame} {out : List Event},
    ((25, [slot, value, 0]), (1 : F)) ∈ events →
    Stores.ReadAt traces .slot trace j slot fields →
    ImportedValue key params events slot value a r out →
    Γ.1.constValue (d.slot slot) (readExpr d traces value) 0

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders} {Γ : Context}
  {route : Route} {a : Air} {trace : Trace} {pv : Array F} {j : Nat} {out : List Event}
  {x y rank : F}

theorem ReadsConstValue.mono {small large : Nat}
    (h : ReadsConstValue key params pvs traces events d Γ large) (le : small ≤ large) :
    ReadsConstValue key params pvs traces events d Γ small where
  localDef req read provider lt := h.localDef req read provider (lt.trans_le le)
  imported := h.imported

/-- Unfold the ordinary definition at the common rank of its type and value.
This rank is strictly below the Red conclusion in Nat. -/
theorem red_delta_row (inventory : checkInventory key = true)
    (routing : Routing key params pvs traces events)
    (store : Application.Store key params pvs heights traces events d)
    (levels : ∀ i, d.readLevels i = (Arrays.Kind.level.read traces i).map d.readLevel)
    (natOp : Shape.ReadsNatOp d Γ.1 events)
    (inst : Constants.ReadsLInstS d traces events)
    (decl : Constants.ReadsConstType key params pvs traces events d Γ rank.val)
    (values : ReadsConstValue key params pvs traces events d Γ rank.val)
    (provider : ProviderRow key route a params pvs traces trace pv j out events 20 [x,y,rank])
    (selected : route.air = 165)
    (ih : Point.Below key params pvs traces events (d.reading traces) Γ rank.val) :
    Red Γ.1 Γ.2 ((d.reading traces).expr x) ((d.reading traces).expr y) := by
  have ⟨rowsAndValues, typeInventory⟩ := Bool.and_eq_true_iff.mp inventory
  have ⟨rowInventory, valueInventory⟩ := Bool.and_eq_true_iff.mp rowsAndValues
  obtain ⟨h, rfl, rfl, rfl⟩ := of_provider rowInventory routing provider selected
  let r := frameAt trace pv j
  change Rule.Active layout params events r at h
  have tag : cell r.cur 26 = 3 := h.col (v := k 3) (by decide)
  have slot : cell r.cur 27 = cell r.cur 1 := h.col (v := c 1) (by decide)
  have us : cell r.cur 28 = cell r.cur 55 := h.col (v := c 55) (by decide)
  obtain ⟨_, eq, ht, hx, hy⟩ := store.read_ctor (h.expr (i := 25) (by decide)).fields
  have shape : readExpr d traces (cell r.cur 25) =
      .const (d.slot (cell r.cur 1)) (d.readLevels (cell r.cur 55)) := by
    simpa [construct, ht, hx, hy, tag, slot, us] using eq
  have levelsReq := h.checked.requestAt (bus := 6) (cols := List.range' 55 6) (gate := c 0)
    (by decide) h.checked.live
  have array := Arrays.view (b := .level) store.batch store.arrays levelsReq
  have count : cell r.cur 59 = cell r.cur 43 := h.col (v := c 43) (by decide)
  have arity : (d.readLevels (cell r.cur 55)).length = (cell r.cur 43).val := by
    simpa [levels, count] using array.length
  have slotReq := h.checked.requestAt (bus := 7) (cols := List.range' 1 24) (gate := c 0)
    (by decide) h.checked.live
  change ((7, cell r.cur 1 :: L.cols r.cur 2 23), (1 : F)) ∈ events at slotReq
  obtain ⟨_, _, found⟩ := LiteralTyping.slotRow store.batch slotReq
  obtain ⟨typeReq, valueReq⟩ := declaration_requests h
  obtain ⟨bound, typeProvider⟩ := Constants.declaration_rank store.batch typeInventory typeReq
  have diff := h.checked.splitAt (gate := c 0) (value := Rule.gap 70 78)
    (lo := 79) (hi := 80) (by decide) h.checked.live
  have parentBound : (cell r.cur 70).val < 2 ^ 28 := h.rank
  have lt : (cell r.cur 78).val < (cell r.cur 70).val :=
    (Range.lt28 bound parentBound diff (Range.strictDifferenceMatches_sound
      (diff := Rule.gap 70 78) (left := c 78) (right := c 70) (by decide))).1
  have below : Point.Below key params pvs traces events (d.reading traces) Γ (cell r.cur 78).val :=
    ⟨fun smaller => ih.check (smaller.trans lt), fun smaller => ih.infer (smaller.trans lt),
      fun smaller => ih.red (smaller.trans lt), fun smaller => ih.defeq (smaller.trans lt)⟩
  have availableType := decl typeReq found typeProvider lt below
  have availableValue : Γ.1.constValue (d.slot (cell r.cur 1))
      (readExpr d traces (cell r.cur 61)) (cell r.cur 78).val := by
    rcases value_provider store.batch valueInventory valueReq with ⟨zero, a, frame, out, src⟩ |
      ⟨a, frame, out, src⟩
    · rw [zero]
      exact values.imported (zero ▸ valueReq) found src
    · exact values.localDef valueReq found src lt below
  have noOp : Γ.1.natOpClass (d.slot (cell r.cur 1)) = 0 := by
    by_contra op
    exact op (natOp.natOpClass (natOp_request h) op).symm
  have noElim : Γ.1.eliminator (d.slot (cell r.cur 1)) = false := by
    cases flag : Γ.1.eliminator (d.slot (cell r.cur 1))
    · rfl
    · exact (natOp.eliminator (natOp_request h) flag rfl).elim
  have instantiate := inst (h.checked.requestAt (bus := 109) (cols := [61, 55, 34])
    (gate := c 0) (by decide) h.checked.live)
  have closed := h.closed store
  change closedPair (readExpr d traces (cell r.cur 25)) (readExpr d traces (cell r.cur 34)) at closed
  change Red Γ.1 Γ.2 (readExpr d traces (cell r.cur 25)) (readExpr d traces (cell r.cur 34))
  rw [shape] at closed ⊢
  exact Recursive.baseFull
    (.red_delta _ _ _ _ _ _ _ arity noOp noElim availableValue availableType instantiate closed)

end VLean.K.Judgment.Delta
