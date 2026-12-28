import Proof.K.Judgment.Constants.Rows
import Proof.K.Arrays.Levels

/-! The constant cases of the simultaneous K judgment induction.
The two cases share the level array interpretation used by constant conversion. -/

set_option autoImplicit false
namespace VLean.K.Judgment.Constants
open Swirl Core Core.Families Expressions JudgmentRouting
open Application (Store)

/-- Interpret a unit LInstS request using the batch's expression and level
array readers. This is the interface for the proof of AIRs 92–97 and their
strict level and level-array instantiation requests. -/
def ReadsLInstS (d : Decoders) (traces : List (Option Trace)) (events : List Event) : Prop :=
  ∀ {ty levels result : F}, ((109, [ty, levels, result]), (1 : F)) ∈ events →
    LInstS (readExpr d traces ty) (d.readLevels levels) (readExpr d traces result)

/-- Interpret the ConstType fact at the exact rank in its request. For an
import this can come from the earlier declaration history. For a local
provider it requires interpreting its admission or declaration-family row,
using the judgments below that provider's rank. The slot-store read supplies
the slot record for identifying the declaration. -/
def ReadsConstType (key : OracleCircuit) (params : Array F) (pvs : List (Array F))
    (traces : List (Option Trace)) (events : List Event) (d : Decoders) (Γ : Context) (limit : Nat) : Prop :=
  ∀ {slot arity ty rank : F} {trace : Trace} {j : Nat} {fields : List F},
    ((24, [slot, arity, ty, rank]), (1 : F)) ∈ events →
    Stores.ReadAt traces .slot trace j slot fields →
    Ranks.MatchedProvider key params events 24 [slot, arity, ty, rank] →
    rank.val < limit → Point.Below key params pvs traces events (d.reading traces) Γ rank.val →
    Γ.1.constType (d.slot slot) arity.val (readExpr d traces ty) rank.val

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders} {Γ : Context} {r : Frame}
  {route : Route} {a : Air} {trace : Trace} {pv : Array F} {j : Nat} {out : List Event}
  {x y rank : F}

theorem ReadsConstType.mono {small large : Nat}
    (h : ReadsConstType key params pvs traces events d Γ large) (le : small ≤ large) :
    ReadsConstType key params pvs traces events d Γ small :=
  fun req read matched lt => h req read matched (lt.trans_le le)

theorem Active.declarationDescent (h : Active events r)
    (batch : Batch key params pvs heights traces events) (inventory : checkInventory key = true) :
    (cell r.cur 66).val < (cell r.cur 61).val ∧
    Ranks.MatchedProvider key params events 24
      [cell r.cur 10, cell r.cur 43, cell r.cur 46, cell r.cur 66] := by
  obtain ⟨bound, provider⟩ :=
    declaration_rank batch (Bool.and_eq_true_iff.mp inventory).2 h.declaration
  exact ⟨(Range.lt28 bound h.parentBound h.gapBound rfl).1, provider⟩

private theorem slotRow (h : Active events r) (batch : Batch key params pvs heights traces events) :
    ∃ trace j fields, Stores.ReadAt traces .slot trace j (cell r.cur 10) fields := by
  obtain ⟨_, balance, boundary⟩ := batch.balance
  have sent : ((7, cell r.cur 10 :: L.cols r.cur 11 23), (1 : F)) ∈ events := h.slot
  obtain ⟨s, trace, j, bus, found⟩ :=
    Stores.lookup_of_evaluate batch.decoded batch.stores batch.evaluation balance boundary
      (by decide) sent
  have same : s = .slot := by cases s <;> simp [Stores.Store.bus] at bus ⊢
  subst s
  exact ⟨trace, j, _, found⟩

private theorem typing (h : Active events r) (inventory : checkInventory key = true)
    (store : Store key params pvs heights traces events d)
    (levels : ∀ i, d.readLevels i = (Arrays.Kind.level.read traces i).map d.readLevel)
    (inst : ReadsLInstS d traces events)
    (decl : ReadsConstType key params pvs traces events d Γ (cell r.cur 61).val)
    (ih : Point.Below key params pvs traces events (d.reading traces) Γ (cell r.cur 61).val) :
    Check Γ.1 Γ.2 (readExpr d traces (cell r.cur 34)) (readExpr d traces (cell r.cur 1)) ∧
    Infer Γ.1 Γ.2 (readExpr d traces (cell r.cur 34)) (readExpr d traces (cell r.cur 1)) := by
  obtain ⟨row, eq, tag, slot, us⟩ := store.read_ctor h.subject.fields
  have shape : readExpr d traces (cell r.cur 34) =
      .const (d.slot (cell r.cur 10)) (d.readLevels (cell r.cur 55)) := by
    simpa [construct, tag, slot, us, h.tag, h.subjectSlot, h.subjectLevels] using eq
  have array := Arrays.view (b := .level) store.batch store.arrays h.levels
  have arity : (d.readLevels (cell r.cur 55)).length = (cell r.cur 43).val := by
    simpa [levels, h.arity] using array.length
  obtain ⟨lt, provider⟩ := h.declarationDescent store.batch inventory
  have below : Point.Below key params pvs traces events (d.reading traces) Γ (cell r.cur 66).val :=
    ⟨fun k => ih.check (k.trans lt), fun k => ih.infer (k.trans lt),
      fun k => ih.red (k.trans lt), fun k => ih.defeq (k.trans lt)⟩
  obtain ⟨_, _, _, found⟩ := slotRow h store.batch
  have available := decl h.declaration found provider lt below
  have instantiate := inst h.instantiate
  have left := store.lbr h.subject
  have right := store.lbr h.result
  rw [h.subjectClosed, shape] at left
  rw [h.resultClosed] at right
  rw [shape]
  exact ⟨Recursive.baseFull (.check_const _ _ _ _ _ _ arity available instantiate ⟨left, right⟩),
    Recursive.baseFull (.infer_const _ _ _ _ _ _ arity available instantiate ⟨left, right⟩)⟩

/-- AIR 137 checks the constant at the instantiated declaration type. -/
theorem check_const_row (inventory : checkInventory key = true)
    (routing : Routing key params pvs traces events)
    (store : Store key params pvs heights traces events d)
    (levels : ∀ i, d.readLevels i = (Arrays.Kind.level.read traces i).map d.readLevel)
    (inst : ReadsLInstS d traces events)
    (decl : ReadsConstType key params pvs traces events d Γ rank.val)
    (provider : ProviderRow key route a params pvs traces trace pv j out events 18 [x,y,rank])
    (selected : route.air = 137)
    (ih : Point.Below key params pvs traces events (d.reading traces) Γ rank.val) :
    Check Γ.1 Γ.2 ((d.reading traces).expr x) ((d.reading traces).expr y) := by
  obtain ⟨h, rfl, rfl, rfl⟩ := of_provider inventory routing provider (.inl selected) (by decide)
  exact (typing h inventory store levels inst decl ih).1

/-- AIR 147 infers the instantiated type of the constant. -/
theorem infer_const_row (inventory : checkInventory key = true)
    (routing : Routing key params pvs traces events)
    (store : Store key params pvs heights traces events d)
    (levels : ∀ i, d.readLevels i = (Arrays.Kind.level.read traces i).map d.readLevel)
    (inst : ReadsLInstS d traces events)
    (decl : ReadsConstType key params pvs traces events d Γ rank.val)
    (provider : ProviderRow key route a params pvs traces trace pv j out events 19 [x,y,rank])
    (selected : route.air = 147)
    (ih : Point.Below key params pvs traces events (d.reading traces) Γ rank.val) :
    Infer Γ.1 Γ.2 ((d.reading traces).expr x) ((d.reading traces).expr y) := by
  obtain ⟨h, rfl, rfl, rfl⟩ := of_provider inventory routing provider (.inr selected) (by decide)
  exact (typing h inventory store levels inst decl ih).2

end VLean.K.Judgment.Constants
