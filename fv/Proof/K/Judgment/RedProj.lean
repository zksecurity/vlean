import Proof.K.Judgment.Stuck.Ranked
import Proof.K.Judgment.RedProj.Rows
import Proof.K.Judgment.Stuck.Premises
import Proof.K.Arrays.Get

/-! Interpretation of the AIR 162 projection reduction provider.
The declaration premises use the unit reads from Stuck. The recursive
major reduction uses the matched Red provider and its checked rank. -/

set_option autoImplicit false
namespace VLean.K.Judgment.RedProj
open Swirl Core Core.Families Expressions JudgmentRouting
local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit
local infixl:65 " +ₑ " => Swirl.Expr.add
local infixl:70 " *ₑ " => Swirl.Expr.mul

/-- Check arity only at a family with an actual IndData lookup. An
unrelated slot can belong to a declaration that has yet to be admitted. -/
def ReadsUniverseCount (ds : ProjectionRows.Declarations) (d : Decoders)
    (events : List Event) : Prop :=
  ∀ {i kind u : F} {tail fields : List F},
    ((7, i :: kind :: u :: tail), (1 : F)) ∈ events →
    ((84, i :: fields), (1 : F)) ∈ events →
    ds.universeCount (d.slot i) = u.val

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders} {Γ : Context} {r : Frame}

private theorem request (h : Rule.Active layout params events r) {bus : Nat} {cols : List Nat}
    (mem : Requirement.request bus cols (c 0) ∈ layout.reqs) :
    ((bus, cols.map (cell r.cur)), (1 : F)) ∈ events :=
  h.checked.requestAt mem h.checked.live

private theorem reduces_major (h : Rule.Active layout params events r)
    (routing : Routing key params pvs traces events)
    (ih : Point.Below key params pvs traces events (d.reading traces) Γ (cell r.cur 116).val) :
    Reduces Γ (readExpr d traces (cell r.cur 107)) (readExpr d traces (cell r.cur 89)) := by
  by_cases same : cell r.cur 107 = cell r.cur 89
  · exact .inl (congrArg (readExpr d traces) same)
  · have nz : total #[] r majorRed.difference ≠ 0 := by
      simp only [majorRed, Stuck.OptionalRed.difference, ite_true, total]
      grind
    have test := h.checked.zeroTestAt (gate := c 0) (value := majorRed.difference)
      (bit := majorRed.bit) (inverse := majorRed.bit+1)
      (by
        intro req mem
        exact List.mem_append_right _ (List.mem_append_right _ mem)) h.checked.live
    have bit : cell r.cur 129 = 0 := test.2 nz
    have enabled : cell r.cur 131 = 1 := by
      have gate := h.checked.zeroAt (poly := majorGate) (by decide)
      simp only [majorGate, majorRed, Stuck.complement, Stuck.OptionalRed.gate, total,
        h.checked.live, bit, Fin.one_mul, Fin.zero_mul, Fin.add_zero] at gate
      change (1 : F) - cell r.cur 131 = 0 at gate
      grind
    have sent := h.checked.requestAt (bus := 20) (cols := [107,89,132]) (gate := c 131)
      (by decide) enabled
    obtain ⟨bound, provider⟩ := routing.ranked (bus := 20)
      (pre := [cell r.cur 107, cell r.cur 89]) (by decide) sent
    have gap := h.checked.splitAt (gate := c 131) (value := Rule.gap 116 132)
      (lo := 133) (hi := 134) (by decide) enabled
    have parent : (cell r.cur 116).val < 2 ^ 28 := h.rank
    have lt := (Range.lt28 bound parent gap (by simp only [Rule.gap, total]; grind)).1
    exact .inr (ih.red lt provider)

private theorem field_row (h : Rule.Active layout params events r)
    (store : Application.Store key params pvs heights traces events d)
    (spines : Spine.ReadsSpine d traces events) (gets : Arrays.checkGet key = true)
    (levels : ∀ i, d.readLevels i = (Arrays.Kind.level.read traces i).map d.readLevel)
    (reads : Stuck.RankedDeclarations Γ d events (cell r.cur 116).val)
    (universes : ReadsUniverseCount Γ.2.toDeclarations d events) :
    ProjectionRows.FieldRow Γ.2.toDeclarations (d.slot (cell r.cur 8)) (cell r.cur 59).val
      (readExpr d traces (cell r.cur 89)) (readExpr d traces (cell r.cur 41)) := by
  let a := cell r.cur
  have earlier : ∀ {i}, (a i).val < 2 ^ 28 → Rule.smaller 116 i ∈ layout.reqs →
      (a i).val < (a 116).val := by
    intro i bound mem
    have diff := h.checked.splitAt (gate := c 0) (value := Rule.gap 116 i)
      (lo := i+1) (hi := i+2) mem h.checked.live
    have parent : (a 116).val < 2 ^ 28 := h.rank
    exact (Range.lt28 bound parent diff (by simp only [Rule.gap, total]; grind)).1
  have sentCtor := request h (bus := 85) (cols := [65,101,98,135]) (by decide)
  obtain ⟨ctorBound, ctorRead⟩ := reads.ctorData sentCtor
  have ctorLt := earlier ctorBound (by decide)
  have ctor := ctorRead ctorLt
  have ordinal := request h (bus := 86) (cols := [65,8,62]) (by decide)
  have first : a 62 = 0 := h.col (v := k 0) (by decide)
  change ((86, [a 65, a 8, a 62]), (1 : F)) ∈ events at ordinal
  rw [first] at ordinal
  have ind : ((84, [a 8, a 101, 0, 1, a 104, a 126]), (1 : F)) ∈ events := by
    simpa only [indDataRequest, emit, List.map_cons, List.map_nil, total, h.checked.live]
      using h.extra indDataRequest (by decide)
  obtain ⟨familyBound, familyRead⟩ := reads.indData ind
  have family := familyRead (earlier familyBound (by decide))
  have head : readExpr d traces (a 50) = .const (d.slot (a 52)) (d.readLevels (a 53)) :=
    Normal.const_read store (h.expr (i := 50) (by decide))
      (h.col (i := 51) (v := k 3) (by decide))
  have slot : a 52 = a 65 := h.col (v := c 65) (by decide)
  have spine := spines (request h (cols := [89,50,1]) (by decide))
  rw [head, slot] at spine
  have np : (a 101).val < 2 ^ 28 := h.checked.splitAt (gate := c 0) (value := c 101)
    (lo := 102) (hi := 103) (by decide) h.checked.live
  have nf : (a 98).val < 2 ^ 28 := h.checked.splitAt (gate := c 0) (value := c 98)
    (lo := 99) (hi := 100) (by decide) h.checked.live
  have idx : (a 59).val < 2 ^ 28 := h.checked.splitAt (gate := c 0) (value := c 59)
    (lo := 60) (hi := 61) (by decide) h.checked.live
  have diff := h.checked.splitAt (gate := c 0) (value := indexGap)
    (lo := 138) (hi := 139) (by decide) h.checked.live
  have fieldLt := (Range.lt28 idx nf diff (by simp only [indexGap, Rule.gap, total]; grind)).1
  have sent := h.extra getField (by decide)
  have entry := Arrays.get store.batch store.arrays gets
    (by simpa only [getField, emit, List.map_cons, List.map_nil, total, h.checked.live] using sent :
      ((8, [a 1, a 101 + a 59, a 41]), (1 : F)) ∈ events)
    (readExpr d traces)
  rw [Normal.add_val np idx] at entry
  obtain ⟨length, _, _⟩ := Arrays.expression_array store.batch store.expressions store.arrays
    store.agrees (request h (cols := List.range' 1 7) (by decide))
  have count : a 5 = a 101 + a 98 := h.col (v := c 101 +ₑ c 98) (by decide)
  change (Arrays.readArray d traces (a 1)).length = (a 5).val at length
  rw [count, Normal.add_val np nf] at length
  have ls := Arrays.view (b := .level) store.batch store.arrays
    (request h (cols := 53 :: List.range' 121 5) (by decide))
  have size : a 124 = a 10 := h.col (v := c 10) (by decide)
  have levelLength : (Arrays.Kind.level.read traces (a 53)).length = (a 124).val := ls.length
  have arity : (d.readLevels (a 53)).length = (a 10).val := by
    rwa [levels, List.length_map, ← size]
  have declared := universes (request h (cols := List.range' 8 24) (by decide)) ind
  exact ⟨d.slot (a 65), (a 101).val, (a 98).val, 0, (a 135).val, d.readLevels (a 53),
    Arrays.readArray d traces (a 1), ctor, fieldLt, reads.ctorOf ordinal ⟨_, _, _, sentCtor, ctorLt⟩,
    spine, entry,
    rfl, ⟨(a 104).val, family⟩, length, arity.trans declared.symm⟩

/-- The AIR 162 case of `Remaining.red`. Its row sends no Stuck request. -/
theorem red_proj_row {route : Route} {a : Air} {trace : Trace} {pv : Array F}
    {j : Nat} {out : List Event} {x y rank : F}
    (inventory : checkInventory key = true)
    (routing : Routing key params pvs traces events)
    (store : Application.Store key params pvs heights traces events d)
    (spines : Spine.checkInventory key = true) (gets : Arrays.checkGet key = true)
    (levels : ∀ i, d.readLevels i = (Arrays.Kind.level.read traces i).map d.readLevel)
    (reads : Stuck.RankedDeclarations Γ d events rank.val)
    (universes : ReadsUniverseCount Γ.2.toDeclarations d events)
    (ih : Point.Below key params pvs traces events (d.reading traces) Γ rank.val)
    (provider : ProviderRow key route a params pvs traces trace pv j out events 20 [x,y,rank])
    (selected : route.air = 162) :
    Red Γ.1 Γ.2 ((d.reading traces).expr x) ((d.reading traces).expr y) := by
  obtain ⟨h, rfl, rfl, rfl⟩ := Rule.of_provider (l := layout) inventory routing provider selected
    (by decide) (by
      intro t listed air
      have mem : t ∈ routes.filter (fun u => u.air == 162) :=
        List.mem_filter.mpr ⟨listed, beq_iff_eq.mpr air⟩
      change t ∈ [_] at mem
      obtain rfl := List.mem_singleton.mp mem
      exact ⟨rfl, rfl⟩)
  let v := cell (frameAt trace pv j).cur
  have proj : readExpr d traces (v 32) = .proj (d.slot (v 34)) (v 35).val (readExpr d traces (v 36)) :=
    Normal.proj_read store (h.expr (i := 32) (by decide)) (h.col (i := 33) (v := k 8) (by decide))
  rw [show v 34 = v 8 from h.col (v := c 8) (by decide),
    show v 35 = v 59 from h.col (v := c 59) (by decide),
    show v 36 = v 107 from h.col (v := c 107) (by decide)] at proj
  have closed := h.closed store
  change closedPair (readExpr d traces (v 32)) _ at closed
  change Red Γ.1 Γ.2 (readExpr d traces (v 32)) _
  rw [proj] at closed ⊢
  exact .step _ (.core (.reduce (.red_proj _ _ _ _ _
    (reduces_major h routing ih)
    (field_row h store (Spine.readsSpine store spines) gets levels reads universes) closed)))
    (fun _ premise => premise)

end VLean.K.Judgment.RedProj
